/-
Ribbon elements and balanced elements of a topological quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hadic.BalancedRibbon
import Canon.Lemmas.Hadic.RibbonFormula

/-!
# Ribbon elements from balanced elements

Let `A` be a topological quasitriangular Hopf algebra with antipode `S`, universal R-matrix
`R = ∑ R₁ ⊗ R₂` and Drinfeld element `u`.  A balanced element is an invertible group-like element
`g` with `g² S(u) = u` and `g x = S²(x) g` for all `x`.  The ribbon elements of `A` are the sums
`∑ S(R₁) g R₂` for the balanced elements `g`.

## Main results

* `Hadic.IsUniversalRMatrix.isRibbonElement_iff_exists_ribbonFormula_eq`
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {v : A}

/-- The balanced element `u v⁻¹` of a ribbon element `v` is group-like. -/
theorem IsRibbonElement.comul_drinfeldElement_mul_inverse (hA : IsAntipode k Δ ε S)
    (h : IsRibbonElement k Δ ε S R v) :
    Δ (drinfeldElement k S R * Ring.inverse v) =
      tmul k (drinfeldElement k S R * Ring.inverse v) (drinfeldElement k S R * Ring.inverse v) := by
  have hv := h.isUnit_of_isAntipode k hA
  have h1 : completedTensorComm k A A R * R * tmul k (Ring.inverse v) (Ring.inverse v) =
      Δ (Ring.inverse v) := by
    have h2 : Δ (Ring.inverse v) * Δ v = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel _ hv, map_one]
    have h3 := h.comul
    rw [h.toIsUniversalRMatrix.comm_mul_mul_comul k] at h3
    calc _ = Δ (Ring.inverse v) * (Δ v * (completedTensorComm k A A R * R)) *
          tmul k (Ring.inverse v) (Ring.inverse v) := by rw [← mul_assoc, h2, one_mul]
      _ = _ := by
        rw [h3, mul_assoc, tmul_mul_tmul, Ring.mul_inverse_cancel _ hv, tmul_one_one, mul_one]
  rw [← tmul_mul_tmul, ← h.toIsUniversalRMatrix.comul_drinfeldElement_mul k hA, mul_assoc, h1,
    map_mul]

/-- **Ribbon elements come from balanced elements.**  In a topological quasitriangular Hopf algebra
with universal R-matrix `R = ∑ R₁ ⊗ R₂` and Drinfeld element `u`, the ribbon elements are the sums
`∑ S(R₁) g R₂` for the invertible group-like elements `g` with `g² S(u) = u` and `g x = S²(x) g` for
all `x`. -/
theorem IsUniversalRMatrix.isRibbonElement_iff_exists_ribbonFormula_eq (hA : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    IsRibbonElement k Δ ε S R v ↔ ∃ g : A, IsUnit g ∧ Δ g = tmul k g g ∧
      g * g * S (drinfeldElement k S R) = drinfeldElement k S R ∧
        (∀ x, g * x = S (S x) * g) ∧ ribbonFormula k S R g = v := by
  constructor
  · intro h
    have hv := h.isUnit_of_isAntipode k hA
    have hg : drinfeldElement k S R * Ring.inverse v * v = drinfeldElement k S R := by
      rw [mul_assoc, Ring.inverse_mul_cancel _ hv, mul_one]
    refine ⟨drinfeldElement k S R * Ring.inverse v, (hR.isUnit_drinfeldElement k hA).mul
      hv.ringInverse, h.comul_drinfeldElement_mul_inverse k hA, ?_,
      hR.mul_eq_antipode_antipode_mul k hA hv h.central hg, (h.ribbonFormula_eq k hA).1⟩
    have h1 : drinfeldElement k S R * Ring.inverse v * S (drinfeldElement k S R) = v := by
      apply hv.mul_left_injective
      change _ * v = v * v
      rw [mul_assoc, ← h.central, ← mul_assoc, hg, h.sq]
    rw [mul_assoc, h1, hg]
  · rintro ⟨g, hg, hΔ, hgg, hgS, rfl⟩
    have h := hR.isRibbonElement_antipode_drinfeldElement_mul k hA hg hΔ hgS hgg
    rwa [← hA.completionLinearLift_antipode_mul_mul k hgS] at h

end Hadic
