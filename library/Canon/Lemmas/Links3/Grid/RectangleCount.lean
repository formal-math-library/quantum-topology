/-
Counts of the empty rectangles of a grid diagram on the monomial generators.
-/
import Canon.Lemmas.Grid.CountOp
import Canon.Lemmas.Grid.MonomialModel
import Canon.Published3.Grid.RectangleCount

/-!
# Counts of rectangles on the generators `U^m x`

The grid complex is a free module over the ring of polynomials on the grid states; over the ring of
coefficients it is free on the generators `U^m x`, by `Grid.monomialEquiv`.  An operator on these
generators that counts the empty rectangles with some property is carried to the count of these
rectangles `Published3.Grid.rectangleCount`.
-/

namespace Published3.Grid

open Finset _root_.Grid

variable {n : ℕ} {G : Diagram n} {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ}
  {P : RectB n → Prop} [DecidablePred P]

/-- An operator on the generators `U^m x` that counts the empty rectangles with the property `P` is
the count of these rectangles on the grid complex. -/
theorem monomialEquiv_eq_rectangleCount
    {T : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)}
    (hT : ∀ x m, T (Finsupp.single (x, m) 1) = ∑ r : EmptyRectB n with r.src = x,
      if P r.rect then
        Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain) ((S r : ℤ) : k) else 0)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (T v) = rectangleCount G k S P (monomialEquiv n k v) := by
  suffices h : (monomialEquiv n k).toLinearMap ∘ₗ T =
      ((rectangleCount G k S P).restrictScalars k) ∘ₗ (monomialEquiv n k).toLinearMap from
    LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  obtain ⟨x, m⟩ := g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
    Finsupp.lsingle_apply]
  rw [hT, ← sum_filter, filter_filter, map_sum, monomialEquiv_single, rectangleCount,
    Finsupp.linearCombination_single, smul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h : uMonomial k G r.rect.chain = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (G.chainExponent r.rect.chain)) 1 :=
    prod_X_pow_eq_monomial_fun k (G.chainExponent r.rect.chain)
  have hm : (Finsupp.equivFunOnFinite.symm (m + G.chainExponent r.rect.chain) : Fin n →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm m +
        Finsupp.equivFunOnFinite.symm (G.chainExponent r.rect.chain) := by
    ext i
    simp
  rw [monomialEquiv_single, Finsupp.smul_single, smul_eq_mul, h, ← zsmul_eq_mul,
    MvPolynomial.smul_monomial, MvPolynomial.monomial_mul, hm, one_mul, zsmul_eq_mul, mul_one]

end Published3.Grid
