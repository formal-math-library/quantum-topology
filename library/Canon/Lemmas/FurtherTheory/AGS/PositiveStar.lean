import Canon.Lemmas.TensorCat.Unitary.NormSq
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Positive `*`-operations of complex matrices

## Main result

* `FurtherTheory.exists_algEquiv_conjTranspose`: a complex matrix algebra with a `*` for which
  `x^* x = 0` only for `x = 0` is that of the matrices with conjugate transposition.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace FurtherTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A Hermitian matrix whose form vanishes at no vector but `0` is positive or negative definite. -/
theorem posDef_or_neg_posDef {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : ∀ v, star v ⬝ᵥ H *ᵥ v = 0 → v = 0) : H.PosDef ∨ (-H).PosDef := by
  let b (v w : n → ℂ) : ℂ := star v ⬝ᵥ H *ᵥ w
  have hstar : ∀ v w, starRingEnd ℂ (b v w) = b w v := fun v w => by
    show star (star v ⬝ᵥ H *ᵥ w) = _
    rw [star_dotProduct, star_star, star_mulVec, hH.eq, ← dotProduct_mulVec]
  have hq : ∀ v, b v v = ((b v v).re : ℂ) := fun v => (Complex.conj_eq_iff_re.1 (hstar v v)).symm
  by_contra! hn
  obtain ⟨v, hv, hv'⟩ : ∃ v, v ≠ 0 ∧ (b v v).re ≤ 0 := by
    by_contra! h'
    refine hn.1 (.of_dotProduct_mulVec_pos hH fun v hv => ?_)
    show 0 < b v v
    rw [hq]
    exact_mod_cast h' v hv
  obtain ⟨w, hw, hw'⟩ : ∃ w, w ≠ 0 ∧ 0 ≤ (b w w).re := by
    by_contra! h'
    refine hn.2 (.of_dotProduct_mulVec_pos hH.neg fun v hv => ?_)
    rw [neg_mulVec, dotProduct_neg]
    show 0 < - b v v
    rw [hq]
    exact_mod_cast neg_pos.2 (h' v hv)
  have h0 : ∀ {v}, v ≠ 0 → (b v v).re ≠ 0 := fun {v} hv h' => hv (h v (by
    show b v v = 0
    rw [hq, h', Complex.ofReal_zero]))
  replace hv' := hv'.lt_of_ne (h0 hv)
  obtain ⟨t, ht⟩ := TensorCat.exists_real_root_of_mul_neg (b v w).re
    (mul_neg_of_neg_of_pos hv' (hw'.lt_of_ne' (h0 hw)))
  have hs : ∀ x : n → ℂ, b ((t : ℂ) • w + x) ((t : ℂ) • w + x) =
      t ^ 2 * b w w + t * (b w x + b x w) + b x x := fun x => by
    simp only [b, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
    ring
  have e : (t : ℂ) • w + v = 0 := h _ ((hs v).trans (by
    rw [← hstar v w, add_comm (starRingEnd ℂ _), Complex.add_conj, hq v, hq w]
    exact_mod_cast (by linear_combination ht :
      t ^ 2 * (b w w).re + t * (2 * (b v w).re) + (b v v).re = 0)))
  have hv2 : b v v = (t ^ 2 * (b w w).re : ℝ) := by
    rw [Complex.ofReal_mul, ← hq, eq_neg_of_add_eq_zero_right e]
    simp [b, mulVec_neg, mulVec_smul]
    ring
  rw [hv2, Complex.ofReal_re] at hv'
  exact hv'.not_ge (by positivity)

/-- **A positive `*` of a complex matrix algebra is conjugate transposition**, up to an isomorphism
of algebras. -/
theorem exists_algEquiv_conjTranspose {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (e : A ≃ₐ[ℂ] Matrix n n ℂ) (hpos : ∀ x : A, star x * x = 0 → x = 0) :
    ∃ φ : A ≃ₐ[ℂ] Matrix n n ℂ, ∀ x, φ (star x) = (φ x)ᴴ := by
  let f : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ := AlgEquiv.ofBijective
    { toFun x := (e (star (e.symm x)))ᴴ
      map_one' := by simp
      map_mul' x y := by simp
      map_zero' := by simp
      map_add' x y := by simp
      commutes' r := by simp [Algebra.algebraMap_eq_smul_one] }
    ⟨fun x y h => by simpa using h, fun x => ⟨e (star (e.symm xᴴ)), by simp⟩⟩
  obtain ⟨T, hT⟩ := (toLinAlgEquiv'.symm.trans (f.trans toLinAlgEquiv')).eq_linearEquivConjAlgEquiv
  have hf : ∀ a, f (e a) = (e (star a))ᴴ := fun a => by simp [f, AlgEquiv.ofBijective]
  obtain ⟨P, hP⟩ : ∃ P : (Matrix n n ℂ)ˣ, ∀ a, (e (star a))ᴴ * P = P * e a := by
    refine ⟨Units.map (toLinAlgEquiv' (R := ℂ)).symm.toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv T), fun a => toLinAlgEquiv'.injective
        (LinearMap.ext fun v => ?_)⟩
    simpa [hf] using congrArg (fun g => g (toLinAlgEquiv' (e a)) (T v)) hT
  -- `P` and its adjoint satisfy the same equation, so they are proportional
  have h₁ : ∀ a, P.1 * e (star a) = (e a)ᴴ * P := fun a => by rw [← hP, star_star]
  have h₂ : ∀ a, P.1ᴴ * e (star a) = (e a)ᴴ * P.1ᴴ := fun a => by
    simpa using congrArg conjTranspose (hP a)
  obtain ⟨z, hz⟩ : P⁻¹.1 * P.1ᴴ ∈ Set.range (Matrix.scalar n) := by
    refine mem_range_scalar_iff_commute_single'.2 fun i j => ?_
    have h := h₁ (star (e.symm (single i j 1)))
    have h' := h₂ (star (e.symm (single i j 1)))
    rw [star_star, AlgEquiv.apply_symm_apply] at h h'
    rw [Commute, SemiconjBy, mul_assoc, h', ← mul_assoc, ← mul_assoc, P.inv_mul_eq_iff_eq_mul.2
      (by rw [← mul_assoc, h, P.mul_inv_cancel_right] : _ = P.1 * (single i j 1 * P⁻¹.1))]
  replace hz : P.1ᴴ = z • P.1 := by
    rw [P.inv_mul_eq_iff_eq_mul.1 hz.symm, scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm,
      mul_one]
  obtain ⟨c, hc, hH⟩ : ∃ c : ℂ, c ≠ 0 ∧ (c • P.1).IsHermitian := by
    by_cases h : 1 + z = 0
    · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
      rw [IsHermitian, conjTranspose_smul, hz, eq_neg_of_add_eq_zero_right h]
      simp
    · refine ⟨1 + z, h, ?_⟩
      rw [add_smul, one_smul, ← hz]
      exact isHermitian_add_transpose_self P.1
  obtain ⟨H, hH, hu, hHe⟩ : ∃ H : Matrix n n ℂ, H.IsHermitian ∧ IsUnit H ∧
      ∀ a, H * e (star a) = (e a)ᴴ * H :=
    ⟨c • P.1, hH, P.isUnit.smul (Units.mk0 c hc), fun a => by
      rw [smul_mul_assoc, h₁, mul_smul_comm]⟩
  have hdef : H.PosDef ∨ (-H).PosDef := posDef_or_neg_posDef hH fun v hv => by
    have hx := hpos (e.symm (vecMulVec v (star v))) (e.injective (hu.mul_left_cancel ?_))
    · simpa using hx
    · rw [map_mul, ← mul_assoc, hHe, AlgEquiv.apply_symm_apply, map_zero, mul_zero, mul_assoc,
        mul_vecMulVec, conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, hv, zero_smul,
        vecMulVec_zero]
  wlog hp : H.PosDef generalizing H
  · exact this (-H) hH.neg hu.neg (fun a => by rw [neg_mul, hHe, mul_neg])
      (by rwa [neg_neg, or_comm]) (hdef.resolve_left hp)
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  obtain ⟨S, rfl⟩ := (IsUnit.mul_iff.1 hu).2
  refine ⟨e.trans (MulSemiringAction.toAlgEquiv ℂ _ (ConjAct.toConjAct S)), fun x => ?_⟩
  have h := hHe x
  show S.1 * e (star x) * S⁻¹.1 = (S.1 * e x * S⁻¹.1)ᴴ
  rw [conjTranspose_mul, conjTranspose_mul]
  refine ((star S).inv_mul_eq_iff_eq_mul.2 ?_).symm
  rw [Units.coe_star, ← mul_assoc, ← mul_assoc, h, mul_assoc, mul_assoc, S.mul_inv, mul_one]
  rfl

end FurtherTheory
