/-
The unnormalized Jones polynomial of a diagram of a link, from the Jones polynomial.
-/
import Canon.LinkPoly.UnnormalizedJones
import Canon.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.ScaledBracket
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The unnormalized Jones polynomial of a diagram of a link

On a code with a crossing or a loop the unnormalized Jones polynomial is `q + q⁻¹` times the
Jones polynomial at `t ^ (1 / 2) = -q`; on the code without crossings and loops it is `1`.  A code
that is a diagram of a link with `n` components has a crossing or a loop exactly when `n` is
positive.  Hence every statement on the invariance of the Jones polynomial of the diagrams of a
link gives the same statement for the unnormalized Jones polynomial, and the relation between the
two polynomials of a link.

* `LinkPoly.unnormalizedJones_eq_mul_eval₂_jones`: the relation on one code.
* `LinkPoly.unnormalizedJones_eq_one`: the value on the empty code.
* `LinkPoly.unnormalizedJones_eq_of_jones_eq`, `LinkPoly.unnormalizedJones_eq_mul_of_jones_eq`:
  the invariance of the unnormalized Jones polynomial and its relation with the Jones polynomial
  for the diagrams of a link, from the invariance of the Jones polynomial.
-/

open scoped Manifold

namespace LinkPoly

open Diagram LaurentPolynomial

/-- On an oriented code with a crossing or a loop, the unnormalized Jones polynomial is `q + q⁻¹`
times the Jones polynomial with `-q` put for `t ^ (1 / 2)`. -/
theorem unnormalizedJones_eq_mul_eval₂_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = -T 1) :
    unnormalizedJones D o =
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D o) := by
  unfold unnormalizedJones unnormalizedJonesAt qBracketAt jones jonesAt
  with_reducible exact scaled_qSum_eval₂ u hu D o h

/-- A code without crossings has no positive and no negative crossing, and one state. -/
theorem unnormalizedJones_eq_pow (D : PD) (o : D.Orientation) (h0 : D.numCrossings = 0) :
    unnormalizedJones D o = (T 1 + T (-1)) ^ D.loops := by
  have hE : IsEmpty D.Crossing := by
    unfold PD.Crossing
    rw [h0]
    infer_instance
  have hc : ∀ s : D.State, D.numCircles s = D.loops := by
    intro s
    rw [PD.numCircles_eq, StateCircles.numCircles]
    have : IsEmpty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      ⟨fun q => Quotient.inductionOn q fun d => hE.false d.1⟩
    simp
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  unfold unnormalizedJones unnormalizedJonesAt qBracketAt
  rw [Fintype.sum_unique, hc, unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec]
  simp

/-- The unnormalized Jones polynomial of a code without crossings and without loops is `1`. -/
theorem unnormalizedJones_eq_one (D : PD) (o : D.Orientation) (h0 : D.numCrossings = 0)
    (hl : D.loops = 0) : unnormalizedJones D o = 1 := by
  rw [unnormalizedJones_eq_pow D o h0, hl, pow_zero]

/-- A code that is a diagram of a link with at least one component has a crossing or a loop. -/
theorem pos_of_isDiagramOf {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D : PD}
    {o : D.Orientation} (h : D.IsDiagramOf o L) (hn : 0 < n) :
    0 < D.numCrossings ∨ 0 < D.loops := by
  have hc := h.numComponents_eq
  by_contra hne
  have h0 : D.numCrossings = 0 ∧ D.loops = 0 := by
    constructor <;> omega
  have := (D.numComponents_eq_zero_iff).2 h0
  omega

/-- A code that is a diagram of the link without components has no crossing and no loop. -/
theorem eq_zero_of_isDiagramOf
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0} {D : PD}
    {o : D.Orientation} (h : D.IsDiagramOf o L) : D.numCrossings = 0 ∧ D.loops = 0 :=
  (D.numComponents_eq_zero_iff).1 h.numComponents_eq

/-- **The relation between the two polynomials of a link, from the invariance of the Jones
polynomial.**  Suppose that the Jones polynomials of two given diagrams of a link with at least
one component agree.  Then the unnormalized Jones polynomial of the first is `q + q⁻¹` times the
Jones polynomial of the second with `-q` put for `t ^ (1 / 2)`. -/
theorem unnormalizedJones_eq_mul_of_jones_eq {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D₁ D₂ : PD}
    {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} (hn : 0 < n) (h₁ : D₁.IsDiagramOf o₁ L)
    (hJ : jones D₁ o₁ = jones D₂ o₂) (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = -T 1) :
    unnormalizedJones D₁ o₁ =
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D₂ o₂) := by
  rw [unnormalizedJones_eq_mul_eval₂_jones D₁ o₁ (pos_of_isDiagramOf h₁ hn) u hu, hJ]

/-- **Invariance of the unnormalized Jones polynomial, from the invariance of the Jones
polynomial.**  Suppose that two diagrams of a link have the same Jones polynomial whenever the
link has a component.  Then they have the same unnormalized Jones polynomial. -/
theorem unnormalizedJones_eq_of_jones_eq {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D₁ D₂ : PD}
    {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} (h₁ : D₁.IsDiagramOf o₁ L)
    (h₂ : D₂.IsDiagramOf o₂ L) (hJ : 0 < n → jones D₁ o₁ = jones D₂ o₂) :
    unnormalizedJones D₁ o₁ = unnormalizedJones D₂ o₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a₁, b₁⟩ := eq_zero_of_isDiagramOf h₁
    obtain ⟨a₂, b₂⟩ := eq_zero_of_isDiagramOf h₂
    rw [unnormalizedJones_eq_one D₁ o₁ a₁ b₁, unnormalizedJones_eq_one D₂ o₂ a₂ b₂]
  · have hu : (((-(isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = -T 1 := by
      rw [Units.val_neg, IsUnit.unit_spec]
    rw [unnormalizedJones_eq_mul_eval₂_jones D₁ o₁ (pos_of_isDiagramOf h₁ hn) _ hu,
      unnormalizedJones_eq_mul_eval₂_jones D₂ o₂ (pos_of_isDiagramOf h₂ hn) _ hu, hJ hn]

end LinkPoly
