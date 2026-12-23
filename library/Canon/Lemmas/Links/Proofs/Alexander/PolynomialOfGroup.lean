import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Models.FurtherNotions.NerveClassifyingSpace

/-!
# Alexander polynomials of a space and of its fundamental group

`Alexander.IsAlexanderPolynomial C Δ` is a condition on a space `C`, and
`Alexander.IsAlexanderPolynomialOfGroup G Δ` one on a group `G`. A path-connected space has the
Alexander polynomials of its fundamental group at every base point. Every group is the fundamental
group of a path-connected space, so that each of the two notions determines the other.

## Main results

* `Published.Links.Alexander.isAlexanderPolynomial_iff_of_mulEquiv`: the two notions agree for a
  path-connected space and a group isomorphic to its fundamental group.
* `Published.Links.Alexander.isAlexanderPolynomialOfGroup_iff`: the Alexander polynomials of a group
  are those of its classifying space.
-/

open LaurentPolynomial

universe u

namespace Published.Links.Alexander

/-- **The Alexander polynomials of a space and of a group agree.** If the group `G` is isomorphic to
the fundamental group, at any base point `x`, of a path-connected space `C`, then the Alexander
polynomials `Alexander.IsAlexanderPolynomial` of `C` are the Alexander polynomials
`Alexander.IsAlexanderPolynomialOfGroup` of `G`. -/
theorem isAlexanderPolynomial_iff_of_mulEquiv {C : Type*} [TopologicalSpace C]
    [PathConnectedSpace C] {x : C} {G : Type*} [Group G] (e : FundamentalGroup C x ≃* G)
    (Δ : ℤ[T;T⁻¹]) :
    _root_.Alexander.IsAlexanderPolynomial C Δ ↔
      _root_.Alexander.IsAlexanderPolynomialOfGroup G Δ := by
  rw [_root_.Alexander.isAlexanderPolynomial_iff_exists]
  constructor
  · rintro ⟨_, y, h⟩
    exact h.congr ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).trans e)
  · exact fun h => ⟨inferInstance, x, h.congr e.symm⟩

/-- A space has an Alexander polynomial `Δ` exactly when it is path connected and its fundamental
group, at every base point, has the Alexander polynomial `Δ`. -/
theorem isAlexanderPolynomial_iff_forall (C : Type*) [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) :
    _root_.Alexander.IsAlexanderPolynomial C Δ ↔ PathConnectedSpace C ∧
      ∀ x : C, _root_.Alexander.IsAlexanderPolynomialOfGroup (FundamentalGroup C x) Δ := by
  constructor
  · intro h
    have := h.1
    exact ⟨h.1, fun x => (isAlexanderPolynomial_iff_of_mulEquiv (.refl _) Δ).1 h⟩
  · rintro ⟨_, h⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty C)
    exact (isAlexanderPolynomial_iff_of_mulEquiv (.refl _) Δ).2 (h x)

/-- The Alexander polynomials `Alexander.IsAlexanderPolynomialOfGroup` of a group `G` are the
Alexander polynomials `Alexander.IsAlexanderPolynomial` of its classifying space, the realisation
of the nerve of `G`. -/
theorem isAlexanderPolynomialOfGroup_iff (G : Type u) [Group G] (Δ : ℤ[T;T⁻¹]) :
    _root_.Alexander.IsAlexanderPolynomialOfGroup G Δ ↔
      _root_.Alexander.IsAlexanderPolynomial
        (AlgebraicTopology.nerveClassifyingSpace G).right Δ := by
  obtain ⟨hX, h⟩ := FurtherNotions.NerveClassifyingSpace.isEilenbergMacLaneOneB G
  obtain ⟨e⟩ := (h (AlgebraicTopology.nerveClassifyingSpace G).pt).1
  exact (isAlexanderPolynomial_iff_of_mulEquiv e Δ).symm

end Published.Links.Alexander
