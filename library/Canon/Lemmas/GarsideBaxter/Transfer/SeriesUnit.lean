/-
The zeroth series matrix of a positive prefundamental module is invertible.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalTop
import Canon.Lemmas.GarsideBaxter.Transfer.TensorSeries

/-!
# Eigenvalues of the zeroth series matrix do not vanish

The zeroth matrix of `t_{L^+_{i,a}}(z, u)` has constant term the identity, as `Θ_0 = 1` and the
top weight space is a line of weight `0`.  So it is invertible over `ℂ⟦y⟧` and the eigenvalue
series of `t_{L^+_{i,a}}(z, u)` have nonzero constant terms.

## Main statements

* `GarsideBaxter.Transfer.map_constantCoeff_transferSeriesMatrix_zero`.
* `GarsideBaxter.Transfer.eigenvalue_ne_zero`.
-/

open Module Matrix QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)}
  (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) {L : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
  (hL : QuantumAffine.Borel.IsSimpleOfLWeight C q L
    (QuantumAffine.Borel.prefundamentalLWeight i a 1))
  {W : TypeOneModule C q} {D : ℕ} (b : Basis (Fin D) ℂ W)
include hC hind hq hΘ hL

/-- The constant term of the zeroth series matrix of `L^+_{i,a}` is the identity. -/
theorem map_constantCoeff_transferSeriesMatrix_zero :
    (loweringSeries C b (twistedTrace C q Θ h L W 0)).map MvPowerSeries.constantCoeff = 1 := by
  have hLO := Borel.IsSimpleOfLWeight.isCategoryO hC hind hq
    (Baxter.isRationalLWeight_prefundamentalLWeight i a) hL
  have hone : QuantumAffine.Borel.weightCharacter C q (0 : I → ℤ) = 1 := by
    ext j
    simp [QuantumAffine.Borel.weightCharacter]
  have htr : weightTrace C q L 0 1 = 1 := by
    have hcomp : componentProjection (QuantumAffine.Borel.weightSpace C q L)
        (QuantumAffine.Borel.weightCharacter C q 0) ∘ₗ Algebra.lsmul ℂ ℂ L (1 : borel C q) ∘ₗ
        (QuantumAffine.Borel.weightSpace C q L
          (QuantumAffine.Borel.weightCharacter C q 0)).subtype = LinearMap.id :=
      LinearMap.ext fun x => Subtype.ext (by
        simp [componentProjection_apply_of_mem (Borel.iSupIndep_weightSpace C q L) hLO.1 x.2])
    have hfin : finrank ℂ (QuantumAffine.Borel.weightSpace C q L
        (QuantumAffine.Borel.weightCharacter C q 0)) = 1 := by
      rw [hone]
      exact finrank_weightSpace_one hC hind hq hL
    have := Module.finite_of_finrank_eq_succ hfin
    change LinearMap.trace ℂ _ _ = _
    rw [hcomp, LinearMap.trace_id, hfin, Nat.cast_one]
  have hcartan : cartanFactor C q h 0 W = 1 := ext_of_iSup_eq_top W.typeOne.2 fun z w hw => by
    rw [cartanFactor_apply_of_mem hq h 0 W hw]
    simp [weightPairing_def, Matrix.mulVec, dotProduct]
  have h0 : twistedTrace C q Θ h L W 0 0 = 1 := by
    rw [transferCoefficient_def,
      show imaginaryDegree C 0 = 0 by funext o; cases o <;> simp [imaginaryDegree], rMatrix_zero hΘ,
      hcartan, mul_one, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul]
    simp [htr]
  ext r c
  rw [Matrix.map_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [coeff_transferSeriesMatrix]
  rw [show (fun j => -∑ k, C.cartan j k * ((0 : I →₀ ℕ) k : ℤ)) = 0 by funext j; simp, h0]
  simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- **The eigenvalue of the zeroth series matrix is not zero.** -/
theorem eigenvalue_ne_zero {Ω : Type*} [Field Ω] (φ : MvPowerSeries I ℂ →+* Ω) {w : Fin D → Ω}
    (hw : w ≠ 0) {μ : Ω}
    (hμ : ((loweringSeries C b (twistedTrace C q Θ h L W 0)).map φ) *ᵥ w = μ • w) : μ ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at hμ
  have hunit : IsUnit (loweringSeries C b (twistedTrace C q Θ h L W 0)) := by
    rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, map_constantCoeff_transferSeriesMatrix_zero hC hind hq hΘ h hL b,
      det_one]
    exact isUnit_one
  exact hw (Matrix.mulVec_injective_iff_isUnit.2 (hunit.map φ.mapMatrix)
    (hμ.trans (mulVec_zero _).symm))

end GarsideBaxter.Transfer
