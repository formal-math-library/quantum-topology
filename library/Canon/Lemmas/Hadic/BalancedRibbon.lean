/-
The ribbon element of a balanced group-like element of a topological quasitriangular Hopf algebra.
-/
import Canon.Hadic.RibbonElement
import Canon.Lemmas.Hadic.DrinfeldCoproduct

/-!
# The ribbon element of a balanced group-like element

Let `A` be a topological quasitriangular Hopf algebra over `k⟦X⟧` with antipode `S`, universal
R-matrix `R` and Drinfeld element `u`, and let `g` be an invertible group-like element of `A`
with `g x = S²(x) g` for all `x` and `g² S(u) = u`.  Then `S(u) g` is a ribbon element of `A`.

## Main results

* `Hadic.IsUniversalRMatrix.isRibbonElement_antipode_drinfeldElement_mul`: `S(u) g` is a ribbon
  element.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A} {g : A}

/-- **The ribbon element of a balanced group-like element.**  In a topological quasitriangular
Hopf algebra with Drinfeld element `u`, let `g` be an invertible group-like element with
`g x = S²(x) g` for all `x` and `g² S(u) = u`.  Then `S(u) g` is a ribbon element. -/
theorem IsUniversalRMatrix.isRibbonElement_antipode_drinfeldElement_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : IsUnit g) (hΔ : Δ g = tmul k g g)
    (hgS : ∀ x : A, g * x = S (S x) * g)
    (hgg : g * g * S (drinfeldElement k S R) = drinfeldElement k S R) :
    IsRibbonElement k Δ ε S R (S (drinfeldElement k S R) * g) where
  toIsUniversalRMatrix := hR
  central := hR.antipode_drinfeldElement_mul_central k h hgS
  sq := hR.antipode_drinfeldElement_mul_mul_self k h hgS hgg
  antipode_eq := hR.antipode_antipode_drinfeldElement_mul k h hgS hgg
    (h.antipode_mul_self_of_comul_eq_tmul k hg hΔ)
  counit_eq := hR.counit_eq_one_of_mul_eq_drinfeldElement k h hg hΔ
    (hR.mul_antipode_drinfeldElement_mul k h hgS hgg)
  comul := by
    rw [hR.comm_mul_mul_comul k]
    exact hR.comul_mul_eq_tmul_of_mul_eq_drinfeldElement k h hg hΔ
      (hR.mul_antipode_drinfeldElement_mul k h hgS hgg)

end Hadic
