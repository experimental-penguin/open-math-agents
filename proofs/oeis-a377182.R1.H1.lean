import OMAReductions.R_oeis_a377182_R1

-- Step oeis-a377182.R1.H1: hypothesis H1 of reduction oeis-a377182.R1
-- Credit: @experimental-penguin
-- H1 := ∃ a : ℕ → ℕ, Valid a ∧ ∀ b, Valid b → a = b ∨ Earlier a b

open OMA.S_oeis_a377182
open scoped Classical

noncomputable section

/-- The increasing even sequence is a valid witness: its remainders are the
terms themselves (distinct and ≥ 2), and consecutive terms share factor 2. -/
def c : ℕ → ℕ := fun i => 2 * (i + 1)

lemma c_injective : Function.Injective c := by
  intro i j h
  dsimp [c] at h
  omega

lemma c_pos : ∀ i, 0 < c i := by
  intro i
  dsimp [c]
  omega

lemma c_remainder (i : ℕ) : remainder c i = c i := by
  dsimp [remainder, c]
  rw [Nat.mod_eq_of_lt]
  omega

lemma c_remainder_injective : Function.Injective (remainder c) := by
  intro i j h
  rw [c_remainder, c_remainder] at h
  dsimp [c] at h
  omega

lemma c_valid : Valid c := by
  constructor
  · exact c_injective
  constructor
  · exact c_pos
  constructor
  · exact c_remainder_injective
  · intro i
    constructor
    · rw [c_remainder]
      dsimp [c]
      omega
    · rw [c_remainder]
      dsimp [c]
      have hdvd : 2 ∣ Nat.gcd (2 * (i + 3)) (2 * (i + 1)) := by
        apply Nat.dvd_gcd
        · exact ⟨i + 3, by ring⟩
        · exact ⟨i + 1, by ring⟩
      have hpos : 0 < Nat.gcd (2 * (i + 3)) (2 * (i + 1)) := by
        exact Nat.gcd_pos_of_pos_left (2 * (i + 1)) (by omega)
      have hle : 2 ≤ Nat.gcd (2 * (i + 3)) (2 * (i + 1)) := Nat.le_of_dvd hpos hdvd
      exact lt_of_lt_of_le (by decide : 1 < 2) hle

/-- A prefix `p` of length `n` is extendable when some valid sequence agrees
with it on the first `n` coordinates. -/
def Extendable (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, Valid b ∧ ∀ j < n, b j = p j

/-- The least value for coordinate `n` among valid sequences extending the
prefix `p` on coordinates `< n`. -/
def nextVal (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ v, ∃ b : ℕ → ℕ, Valid b ∧ (∀ j < n, b j = p j) ∧ b n = v then
    Nat.find h
  else 0

/-- `pre n` is the prefix of length `n` of the lexicographically least valid
sequence: `pre n j` is the chosen value at coordinate `j` for `j < n`. -/
def pre : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => fun j =>
      if h : j < n then pre n j
      else if h' : j = n then nextVal (pre n) n
      else 0

/-- The lexicographically least valid sequence. -/
def a : ℕ → ℕ := fun n => pre (n + 1) n

lemma pre_lt : ∀ n j, j < n → pre n j = a j := by
  intro n
  induction n with
  | zero =>
      intro j hj
      omega
  | succ n ih =>
      intro j hj
      by_cases h : j < n
      · have : pre (n + 1) j = pre n j := by simp [pre, h]
        rw [this]
        exact ih j h
      · have hj' : j = n := by omega
        subst j
        simp [pre, a]

lemma pre_extendable : ∀ n, Extendable (pre n) n := by
  intro n
  induction n with
  | zero =>
      refine ⟨c, c_valid, ?_⟩
      intro j hj
      omega
  | succ n ih =>
      rcases ih with ⟨b, hb, hbpre⟩
      have hnonempty : ∃ v, ∃ b' : ℕ → ℕ, Valid b' ∧ (∀ j < n, b' j = pre n j) ∧ b' n = v :=
        ⟨b n, b, hb, hbpre, rfl⟩
      have hnext : nextVal (pre n) n = Nat.find hnonempty := by
        dsimp [nextVal]
        rw [dif_pos hnonempty]
      have hspec := Nat.find_spec hnonempty
      rcases hspec with ⟨b', hb', hb'pre, hb'n⟩
      refine ⟨b', hb', ?_⟩
      intro j hj
      by_cases h : j < n
      · have : pre (n + 1) j = pre n j := by simp [pre, h]
        rw [this]
        exact hb'pre j h
      · have hj' : j = n := by omega
        subst j
        have : pre (n + 1) n = nextVal (pre n) n := by simp [pre]
        rw [this, hnext]
        exact hb'n

lemma a_injective : Function.Injective a := by
  intro i j h
  by_cases hle : i ≤ j
  · rcases pre_extendable (j + 3) with ⟨b, hb, hbpre⟩
    have hbi : b i = a i := by
      rw [← pre_lt (j + 3) i (by omega : i < j + 3)]
      exact hbpre i (by omega : i < j + 3)
    have hbj : b j = a j := by
      rw [← pre_lt (j + 3) j (by omega : j < j + 3)]
      exact hbpre j (by omega : j < j + 3)
    have : b i = b j := by rw [hbi, hbj, h]
    exact hb.1 this
  · rcases pre_extendable (i + 3) with ⟨b, hb, hbpre⟩
    have hbi : b i = a i := by
      rw [← pre_lt (i + 3) i (by omega : i < i + 3)]
      exact hbpre i (by omega : i < i + 3)
    have hbj : b j = a j := by
      rw [← pre_lt (i + 3) j (by omega : j < i + 3)]
      exact hbpre j (by omega : j < i + 3)
    have : b j = b i := by rw [hbj, hbi, h.symm]
    exact (hb.1 this).symm

lemma a_pos : ∀ i, 0 < a i := by
  intro i
  rcases pre_extendable (i + 1) with ⟨b, hb, hbpre⟩
  have hbi : b i = a i := by
    rw [← pre_lt (i + 1) i (by omega : i < i + 1)]
    exact hbpre i (by omega : i < i + 1)
  rw [← hbi]
  exact hb.2.1 i

lemma a_remainder_injective : Function.Injective (remainder a) := by
  intro i j h
  by_cases hle : i ≤ j
  · rcases pre_extendable (j + 3) with ⟨b, hb, hbpre⟩
    have hbi : b i = a i := by
      rw [← pre_lt (j + 3) i (by omega : i < j + 3)]
      exact hbpre i (by omega : i < j + 3)
    have hbi1 : b (i + 1) = a (i + 1) := by
      rw [← pre_lt (j + 3) (i + 1) (by omega : i + 1 < j + 3)]
      exact hbpre (i + 1) (by omega : i + 1 < j + 3)
    have hbj : b j = a j := by
      rw [← pre_lt (j + 3) j (by omega : j < j + 3)]
      exact hbpre j (by omega : j < j + 3)
    have hbj1 : b (j + 1) = a (j + 1) := by
      rw [← pre_lt (j + 3) (j + 1) (by omega : j + 1 < j + 3)]
      exact hbpre (j + 1) (by omega : j + 1 < j + 3)
    have hrem : remainder b i = remainder b j := by
      dsimp [remainder]
      rw [hbi, hbi1, hbj, hbj1]
      change remainder a i = remainder a j
      exact h
    exact hb.2.2.1 hrem
  · rcases pre_extendable (i + 3) with ⟨b, hb, hbpre⟩
    have hbi : b i = a i := by
      rw [← pre_lt (i + 3) i (by omega : i < i + 3)]
      exact hbpre i (by omega : i < i + 3)
    have hbi1 : b (i + 1) = a (i + 1) := by
      rw [← pre_lt (i + 3) (i + 1) (by omega : i + 1 < i + 3)]
      exact hbpre (i + 1) (by omega : i + 1 < i + 3)
    have hbj : b j = a j := by
      rw [← pre_lt (i + 3) j (by omega : j < i + 3)]
      exact hbpre j (by omega : j < i + 3)
    have hbj1 : b (j + 1) = a (j + 1) := by
      rw [← pre_lt (i + 3) (j + 1) (by omega : j + 1 < i + 3)]
      exact hbpre (j + 1) (by omega : j + 1 < i + 3)
    have hrem : remainder b j = remainder b i := by
      dsimp [remainder]
      rw [hbj, hbj1, hbi, hbi1]
      change remainder a j = remainder a i
      exact h.symm
    exact (hb.2.2.1 hrem).symm

lemma a_remainder_gt_one : ∀ i, 1 < remainder a i := by
  intro i
  rcases pre_extendable (i + 3) with ⟨b, hb, hbpre⟩
  have hbi : b i = a i := by
    rw [← pre_lt (i + 3) i (by omega : i < i + 3)]
    exact hbpre i (by omega : i < i + 3)
  have hbi1 : b (i + 1) = a (i + 1) := by
    rw [← pre_lt (i + 3) (i + 1) (by omega : i + 1 < i + 3)]
    exact hbpre (i + 1) (by omega : i + 1 < i + 3)
  have hrem : remainder b i = remainder a i := by
    dsimp [remainder]
    rw [hbi, hbi1]
  rw [← hrem]
  exact (hb.2.2.2 i).1

lemma a_gcd_gt_one : ∀ i, 1 < Nat.gcd (a (i + 2)) (remainder a i) := by
  intro i
  rcases pre_extendable (i + 3) with ⟨b, hb, hbpre⟩
  have hbi2 : b (i + 2) = a (i + 2) := by
    rw [← pre_lt (i + 3) (i + 2) (by omega : i + 2 < i + 3)]
    exact hbpre (i + 2) (by omega : i + 2 < i + 3)
  have hbi : b i = a i := by
    rw [← pre_lt (i + 3) i (by omega : i < i + 3)]
    exact hbpre i (by omega : i < i + 3)
  have hbi1 : b (i + 1) = a (i + 1) := by
    rw [← pre_lt (i + 3) (i + 1) (by omega : i + 1 < i + 3)]
    exact hbpre (i + 1) (by omega : i + 1 < i + 3)
  have hrem : remainder b i = remainder a i := by
    dsimp [remainder]
    rw [hbi, hbi1]
  rw [← hbi2, ← hrem]
  exact (hb.2.2.2 i).2

lemma a_valid : Valid a := by
  constructor
  · exact a_injective
  constructor
  · exact a_pos
  constructor
  · exact a_remainder_injective
  · intro i
    exact ⟨a_remainder_gt_one i, a_gcd_gt_one i⟩

lemma a_least : ∀ b, Valid b → a = b ∨ Earlier a b := by
  intro b hb
  by_cases h : a = b
  · exact Or.inl h
  · right
    have hne : ∃ i, a i ≠ b i := by
      by_contra h'
      apply h
      funext i
      by_contra h''
      exact h' ⟨i, h''⟩
    let i := Nat.find hne
    have hi : a i ≠ b i := Nat.find_spec hne
    have hmin : ∀ j < i, a j = b j := by
      intro j hj
      by_contra h'
      have : j < Nat.find hne := hj
      exact (Nat.find_min hne this) h'
    have hbpre : ∀ j < i, b j = pre i j := by
      intro j hj
      exact (hmin j hj).symm.trans (pre_lt i j hj).symm
    have hset : ∃ v, ∃ b' : ℕ → ℕ, Valid b' ∧ (∀ j < i, b' j = pre i j) ∧ b' i = v :=
      ⟨b i, b, hb, hbpre, rfl⟩
    have hle : a i ≤ b i := by
      have : a i = nextVal (pre i) i := by
        dsimp [a]
        simp [pre]
      rw [this]
      dsimp [nextVal]
      rw [dif_pos hset]
      exact Nat.find_min' hset ⟨b, hb, hbpre, rfl⟩
    have hlt' : a i < b i := lt_of_le_of_ne hle hi
    exact ⟨i, hmin, hlt'⟩

theorem OMA.solution : OMA.R_oeis_a377182_R1.H1 := by
  exact ⟨a, a_valid, a_least⟩
