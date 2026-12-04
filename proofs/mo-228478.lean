import OMAStatements.S_mo_228478
import Mathlib

open OMA.S_mo_228478

namespace OMA.S_mo_228478

private noncomputable def b₁ : ℝ × ℝ := (1, 0)
private noncomputable def b₂ : ℝ × ℝ := (1 / 2, Real.sqrt (1 / 2))
private noncomputable def c₁ : ℝ := 9 / 20
private noncomputable def c₂ : ℝ := 9 / 20
private noncomputable def z : ℝ × ℝ := c₁ • b₁ + c₂ • b₂

private theorem inv_sqrt2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← pow_two]
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem nrm_b1 : nrm b₁ = 1 := by
  unfold nrm b₁ dot
  simp

private theorem nrm_b2 : nrm b₂ = Real.sqrt (3 / 4) := by
  unfold nrm b₂ dot
  simp
  rw [inv_sqrt2_sq]
  norm_num

private theorem sqrt_three_quarters_le_one : Real.sqrt (3 / 4) ≤ 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) / 4 ≤ 1)

private theorem max_nrm : max (nrm b₁) (nrm b₂) = 1 := by
  rw [nrm_b1, nrm_b2]
  exact max_eq_left sqrt_three_quarters_le_one

private theorem lll_reduced : LLLReduced b₁ b₂ := by
  constructor
  · unfold b₁ b₂
    norm_num [Real.sqrt_ne_zero'.mpr (by norm_num : 0 < 1 / 2)]
  · constructor
    · unfold b₁ b₂ dot
      simp
    · unfold b₁ b₂ dot
      simp
      rw [inv_sqrt2_sq]
      norm_num

private theorem z_eq : z = c₁ • b₁ + c₂ • b₂ := by
  rfl

private theorem inv_sqrt2_pow2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem dot_z : dot z z = 891 / 1600 := by
  unfold z c₁ c₂ b₁ b₂ dot
  simp
  ring_nf
  rw [inv_sqrt2_pow2]
  norm_num

private theorem nrm_z_sq : (nrm z) ^ 2 = 891 / 1600 := by
  unfold nrm
  have hnonneg : 0 ≤ dot z z := by
    unfold dot
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  rw [Real.sq_sqrt hnonneg]
  exact dot_z

private theorem bound_lt_nrm_z : 1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) < nrm z := by
  rw [max_nrm]
  have hsq : (Real.sqrt 2 / 2) ^ 2 < (nrm z) ^ 2 := by
    rw [nrm_z_sq]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hzpos : 0 ≤ nrm z := by
    unfold nrm
    positivity
  have hbpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hlt : Real.sqrt 2 / 2 < nrm z := (sq_lt_sq₀ hbpos hzpos).mp hsq
  -- 1/2 * sqrt 2 * 1 = sqrt 2 / 2
  nlinarith

private theorem floor_zero : (⌊c₁⌋ : ℝ) = 0 := by
  norm_num [c₁]

private theorem round_zero : (round c₁ : ℝ) = 0 := by
  norm_num [c₁]

private theorem nrm_neg_z : nrm (-z) = nrm z := by
  unfold nrm dot
  congr 1
  simp

end OMA.S_mo_228478

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  refine ⟨b₁, b₂, z, c₁, c₂, lll_reduced, z_eq, ?_, ?_⟩
  · -- floor rule fails
    have hf1 : (⌊c₁⌋ : ℝ) = 0 := floor_zero
    have hf2 : (⌊c₂⌋ : ℝ) = 0 := by norm_num [c₂]
    have hv : (⌊c₁⌋ : ℝ) • b₁ + (⌊c₂⌋ : ℝ) • b₂ - z = -z := by
      rw [hf1, hf2]
      simp [z]
    rw [hv, nrm_neg_z]
    exact bound_lt_nrm_z
  · -- round rule fails
    have hr1 : (round c₁ : ℝ) = 0 := round_zero
    have hr2 : (round c₂ : ℝ) = 0 := by norm_num [c₂]
    have hv : (round c₁ : ℝ) • b₁ + (round c₂ : ℝ) • b₂ - z = -z := by
      rw [hr1, hr2]
      simp [z]
    rw [hv, nrm_neg_z]
    exact bound_lt_nrm_z
