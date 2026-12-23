/-
The attracting and repelling endpoints of the elements of a cocompact Fuchsian group.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Hyperbolic

/-!
# The two endpoints of an element

The attracting point `γ⁺` of `ρ₀ γ` is the line of an eigenvalue of absolute value above `1`; that
of `γ⁻¹` is the other fixed point.  Elements with a fixed point in common commute, so they have
both in common.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsAttracting.unique`, `.conj`, `.ne`: uniqueness, transport.
* `GarsideBaxter.HigherTeichmuller.commute_of_smul_eq`: a common fixed point gives commutation.
-/

open Matrix FockGoncharov Projectivization Filter Topology Pointwise
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}

/-- An eigenvalue of a matrix of determinant `1` is a root of `μ² - tr μ + 1`. -/
theorem eigenvalue_sq_add_one {M : SL(2, ℝ)} {v : Fin 2 → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = μ • v) :
    μ ^ 2 + 1 = (M : Matrix (Fin 2) (Fin 2) ℝ).trace * μ := by
  have hd : ((M : Matrix (Fin 2) (Fin 2) ℝ) - μ • 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1
      ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]⟩
  have hM : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  simp [Matrix.det_fin_two, Matrix.trace_fin_two] at hd ⊢
  linear_combination hd - hM

/-- A matrix with an eigenvalue of absolute value above `1` has a trace of absolute value above
`2`. -/
theorem two_lt_abs_trace_of_eigenvalue {M : SL(2, ℝ)} {v : Fin 2 → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = μ • v) (hμ : 1 < |μ|) :
    2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  have e := congrArg abs (eigenvalue_sq_add_one hv h)
  rw [abs_mul, abs_of_pos (by positivity : 0 < μ ^ 2 + 1), ← sq_abs μ] at e
  nlinarith [sq_pos_of_pos (sub_pos.2 hμ)]

/-- The frame of an attracting point: every lift is diagonal there. -/
theorem IsAttracting.exists_frame {γ : Γ} {x : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ γ) :
    ∃ (P : SL(2, ℝ)) (l : ℝ), 1 < |l| ∧ x = frameInfty P ∧
      ((P⁻¹ * N * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l] := by
  obtain ⟨M, μ, v, hv, hM, hμ, hMv, rfl⟩ := hx
  obtain ⟨σ, hσ, hNv⟩ : ∃ σ : ℝ, 1 < |σ| ∧ (N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = σ • v := by
    rcases eq_or_eq_neg_of_coe_eq (hM.trans hN.symm) with rfl | rfl
    · exact ⟨μ, hμ, hMv⟩
    · refine ⟨-μ, by rwa [abs_neg], ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mulVec, hMv, neg_smul]
  obtain ⟨P, l, hl, hD⟩ := exists_frame_diagonal N (two_lt_abs_trace_of_eigenvalue hv hNv hσ)
  refine ⟨P, l, hl, ?_, hD⟩
  rcases eq_fixed_of_mulVec hl hD hv hNv with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · rw [h, abs_div, abs_one, one_lt_div (by linarith)] at hσ
    linarith

/-- The attracting point is unique. -/
theorem IsAttracting.unique {γ : Γ} {x y : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    (hy : IsAttracting ρ₀ γ y) : x = y := by
  obtain ⟨M, μ, v, hv, hM, hμ, hMv, rfl⟩ := hy
  obtain ⟨P, l, hl, rfl, hD⟩ := hx.exists_frame hM
  rcases eq_fixed_of_mulVec hl hD hv hMv with ⟨h, -⟩ | ⟨-, h⟩
  · exact h.symm
  · rw [h, abs_div, abs_one, one_lt_div (by linarith)] at hμ
    linarith

/-- An attracting point is fixed by every lift. -/
theorem IsAttracting.smul_eq {γ : Γ} {x : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ γ) : N • x = x := by
  obtain ⟨M, μ, v, hv, hM, hμ, hMv, rfl⟩ := hx
  rw [smul_mk_eq, mk_eq_mk_iff']
  rcases eq_or_eq_neg_of_coe_eq (hM.trans hN.symm) with rfl | rfl
  · exact ⟨μ, hMv.symm⟩
  · exact ⟨-μ, by rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mulVec, hMv, neg_smul]⟩

/-- A conjugate attracts to the translate. -/
theorem IsAttracting.conj {γ δ : Γ} {x : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ δ) : IsAttracting ρ₀ (δ * γ * δ⁻¹) (N • x) := by
  obtain ⟨M, μ, v, hv, hM, hμ, hMv, rfl⟩ := hx
  refine ⟨N * M * N⁻¹, μ, _, mulVec_ne_zero N hv, ?_, hμ, ?_, (smul_mk_eq N v hv).symm⟩
  · rw [map_mul, map_mul, map_inv, ← hN, ← hM]
    rfl
  · rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]

/-- An element with an attracting point is not `1`. -/
theorem IsAttracting.ne_one {γ : Γ} {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsAttracting ρ₀ γ x) : γ ≠ 1 := by
  rintro rfl
  obtain ⟨P, l, hl, -, hD⟩ := hx.exists_frame (N := 1) (by rw [map_one]; rfl)
  have h : (1 : ℝ) = l := by simpa using congrFun (congrFun hD 0) 0
  rw [← h, abs_one] at hl
  exact lt_irrefl 1 hl

/-- A fixed point of a lift is one of the two attracting points. -/
theorem eq_or_eq_of_smul_eq {γ : Γ} {x x' y : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    (hx' : IsAttracting ρ₀ γ⁻¹ x') {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ γ)
    (hy : N • y = y) : y = x ∨ y = x' := by
  induction y using Projectivization.ind with
  | h w hw =>
    rw [smul_mk_eq, mk_eq_mk_iff'] at hy
    obtain ⟨μ, hμ⟩ := hy
    obtain ⟨P, l, hl, rfl, hD⟩ := hx.exists_frame hN
    rcases eq_fixed_of_mulVec hl hD hw hμ.symm with ⟨h, -⟩ | ⟨h, hμl⟩
    · exact .inl h
    refine .inr (IsAttracting.unique ?_ hx')
    have hl0 : l ≠ 0 := fun h0 => by norm_num [h0] at hl
    refine ⟨N⁻¹, l, w, hw, by rw [map_inv, ← hN]; rfl, hl, ?_, rfl⟩
    have e : ((N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (μ • w) = w := by
      rw [hμ, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul, hμl] at e
    calc _ = l • ((1 / l) • (((N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) := by
          rw [smul_smul, mul_one_div_cancel hl0, one_smul]
      _ = l • w := by rw [e]

/-- The attracting points of an element and of its inverse differ. -/
theorem IsAttracting.ne {γ : Γ} {x x' : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    (hx' : IsAttracting ρ₀ γ⁻¹ x') : x ≠ x' := by
  obtain ⟨M, μ, v, hv, hM, hμ, hMv, rfl⟩ := hx'
  have hN : ((M⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ γ := by
    rw [← inv_inv γ, map_inv, ← hM]; rfl
  obtain ⟨P, l, hl, rfl, hD⟩ := hx.exists_frame hN
  intro h
  have hμ0 : μ ≠ 0 := fun h0 => by norm_num [h0] at hμ
  have hv' : ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = (1 / μ) • v := by
    conv_lhs => rw [show v = (1 / μ) • ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) by
      rw [hMv, smul_smul, one_div_mul_cancel hμ0, one_smul]]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rcases eq_fixed_of_mulVec hl hD hv hv' with ⟨-, e⟩ | ⟨e, -⟩
  · rw [← e, abs_div, abs_one, one_lt_div (by linarith)] at hl
    linarith
  · exact frameInfty_ne_frameZero P (h.trans e)

/-- **A common fixed point gives commutation.** -/
theorem commute_of_smul_eq (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {γ δ : Γ} {M N : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ₀ γ) (hN : (N : PSL(2, ℝ)) = ρ₀ δ)
    {x : ℙ ℝ (Fin 2 → ℝ)} (hMx : M • x = x) (hNx : N • x = x) : Commute γ δ := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [smul_mk_eq, mk_eq_mk_iff'] at hMx hNx
    obtain ⟨a, ha⟩ := hMx
    obtain ⟨b, hb⟩ := hNx
    have ha0 : a ≠ 0 := fun h => mulVec_ne_zero M hv (by rw [← ha, h, zero_smul])
    have hb0 : b ≠ 0 := fun h => mulVec_ne_zero N hv (by rw [← hb, h, zero_smul])
    have hinv : ∀ (A : SL(2, ℝ)) (c : ℝ), c ≠ 0 →
        (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = c • v →
        ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = c⁻¹ • v := fun A c hc h => by
      conv_lhs => rw [show v = c⁻¹ • ((A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) by
        rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have hfix : ((M * N * M⁻¹ * N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = (1 : ℝ) • v := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hinv N b hb0 hb.symm,
        Matrix.mulVec_smul, hinv M a ha0 ha.symm, ← hb, ← ha, smul_smul]
      field_simp
    have ht : ((M * N * M⁻¹ * N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
      linarith [eigenvalue_sq_add_one hv hfix]
    have hK : ((M * N * M⁻¹ * N⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ (γ * δ * γ⁻¹ * δ⁻¹) := by
      simp only [map_mul, map_inv, ← hM, ← hN]
      rfl
    have h1 := eq_one_of_trace_sq_eq_four h₀ hC hcov hK (by rw [ht]; norm_num)
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)

/-- An element that fixes an attracting point commutes and fixes the other one. -/
theorem IsAttracting.smul_eq_of_smul_eq (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {γ δ : Γ} {x x' : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x)
    (hx' : IsAttracting ρ₀ γ⁻¹ x') {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ δ)
    (h : N • x = x) : N • x' = x' := by
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  have hc : Commute γ δ := commute_of_smul_eq h₀ hC hcov hM hN (hx.smul_eq hM) h
  have h' := hx'.conj hN
  rw [(hc.symm.inv_right).eq, mul_inv_cancel_right] at h'
  exact h'.unique hx'

end GarsideBaxter.HigherTeichmuller
