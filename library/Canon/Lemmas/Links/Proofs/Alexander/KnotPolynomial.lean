import Canon.Alexander.NormalizedPolynomial
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.SharedLemmasB.Proofs.AlexanderPolynomials
import Canon.Other.Proofs.KnotPolynomial.Alexander

/-!
# The Alexander polynomials of a knot and of its complement

The Alexander polynomials are defined twice in the library. `Alexander.IsAlexanderPolynomial` is
about a space: it takes a surjection of its fundamental group onto `ℤ` whose kernel is the
commutator subgroup. `Canon.IsAlexanderPolynomial` is about a knot `K` of `ℝ³` with components of
period one: it takes a loop in the complement of the image of `K` in the 3-sphere whose class
generates the first homology. The second are the first for the complement of the knot in the
3-sphere, and the normalised polynomials agree in the same way.

## Main results

* `Published.Links.AlexanderPolynomial.isAlexanderPolynomial_iff`: the Alexander polynomials agree.
* `Published.Links.AlexanderPolynomial.isNormalizedAlexanderPolynomial_iff`: the normalised
  Alexander polynomials agree.
* `Published.Links.AlexanderPolynomial.isAlexanderPolynomial_toPeriodOneKnot_iff` and
  `Published.Links.AlexanderPolynomial.isNormalizedAlexanderPolynomial_toPeriodOneKnot_iff`: the
  same for a knot of period `2π` and its complement `Knot.Link.complement` in the 3-sphere.
-/

open scoped Manifold LaurentPolynomial

namespace Published.Links.AlexanderPolynomial

/-- Every knot of period one is a knot of period `2π` after the change of parameter. -/
theorem exists_toPeriodOneKnot_eq (K : Canon.Knot) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.toPeriodOneKnot = K := by
  obtain ⟨⟨m, c, h₁, h₂, h₃, h₄⟩, hm⟩ := K
  obtain rfl : m = 1 := hm
  exact ⟨Knot.Link.ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩ (Equiv.refl _),
    Subtype.ext (Knot.Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩)⟩

/-- **The Alexander polynomials of a knot are those of its complement.** A Laurent polynomial is an
Alexander polynomial `Canon.IsAlexanderPolynomial` of the knot `K` exactly when it is an Alexander
polynomial `Alexander.IsAlexanderPolynomial` of the complement of `K` in the 3-sphere. -/
theorem isAlexanderPolynomial_iff (K : Canon.Knot) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsAlexanderPolynomial K Δ ↔
      Alexander.IsAlexanderPolynomial ↥(K.1.sphereImage)ᶜ Δ := by
  obtain ⟨L, rfl⟩ := exists_toPeriodOneKnot_eq K
  have h : L.toPeriodOneKnot.1.sphereImage = L.toSphere.carrier := L.sphereImage_toPeriodOne
  rw [h]
  exact SharedLemmasB.isAlexanderPolynomialIn_sphereImage_iff L Δ

/-- **The normalised Alexander polynomial of a knot is that of its complement.** A Laurent
polynomial is the normalised Alexander polynomial `Canon.IsNormalizedAlexanderPolynomial` of the
knot `K` exactly when it is the normalised Alexander polynomial
`Alexander.IsNormalizedAlexanderPolynomial` of the complement of `K` in the 3-sphere. -/
theorem isNormalizedAlexanderPolynomial_iff (K : Canon.Knot) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsNormalizedAlexanderPolynomial K Δ ↔
      Alexander.IsNormalizedAlexanderPolynomial ↥(K.1.sphereImage)ᶜ Δ :=
  and_congr_left' (isAlexanderPolynomial_iff K Δ)

/-- The Alexander polynomials of the complement in the 3-sphere of a knot `K` of period `2π` are
those of the knot of period one with the same image. -/
theorem isAlexanderPolynomial_toPeriodOneKnot_iff
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsAlexanderPolynomial K.toPeriodOneKnot Δ ↔
      Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ :=
  SharedLemmasB.isAlexanderPolynomialIn_sphereImage_iff K Δ

/-- The normalised Alexander polynomial of the complement in the 3-sphere of a knot `K` of period
`2π` is that of the knot of period one with the same image. -/
theorem isNormalizedAlexanderPolynomial_toPeriodOneKnot_iff
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsNormalizedAlexanderPolynomial K.toPeriodOneKnot Δ ↔
      Alexander.IsNormalizedAlexanderPolynomial ↥K.toSphere.complement Δ :=
  and_congr_left' (isAlexanderPolynomial_toPeriodOneKnot_iff K Δ)

end Published.Links.AlexanderPolynomial
