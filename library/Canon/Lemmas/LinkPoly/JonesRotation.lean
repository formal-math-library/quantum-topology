/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.RotationDiagram
import Canon.Lemmas.Knot.EquivariantRegular
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesPeriodicDiagram

/-!
# The Jones polynomial of a link invariant under a rotation

A link off the vertical axis which a rotation of prime order `p` about the axis carries to itself,
keeping the directions, is isotopic to one with the same symmetry and a regular vertical
projection, so its Jones polynomial is congruent to its inversion modulo `(p, t ^ p - 1)`.

## Main results

* `Knot.exists_isotopic_symmetric_diagram`: an isotopic link with a symmetric plane diagram.
* `LinkPoly.jones_sub_invert_mem_of_rotation`: the congruence.
-/

open scoped Manifold ContDiff
open LaurentPolynomial

namespace Knot

/-- A link off the axis which a rotation of order dividing `p` carries to itself is isotopic to
one with the same symmetry whose vertical projection is a plane diagram. -/
theorem exists_isotopic_symmetric_diagram {n p : ℕ} (hp : p ≠ 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, horiz (L i t) ≠ 0) {θ : ℝ} (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hsym : ∀ i t, rotZ θ (L i t) = L (π i) (φ i t)) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), L.IsotopicB L' ∧ D.IsProjectionOf L' ∧
      (∀ i t, horiz (L' i t) ≠ 0) ∧ ∀ i t, rotZ θ (L' i t) = L' (π i) (φ i t) := by
  obtain ⟨w, L', ⟨F, hF, hF0, hF1, -⟩, happ, hoff, h1, h2, h3⟩ :=
    exists_isotopic_rootShear_regular hp L hL
  refine ⟨L', Diagram.PlaneDiagram.ofLink L' h1 h2 h3, ⟨F, hF, hF0, hF1⟩,
    Diagram.PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3, hoff, fun i t => ?_⟩
  rw [happ, happ, ← rootShear_rotZ hθ, hsym]

end Knot

namespace LinkPoly

open Diagram

/-- **The congruence for links invariant under a rotation of prime order.**  If a rotation of order
`p` about the vertical axis carries a link off the axis to itself, keeping the directions, the
Jones polynomial `V` of the link satisfies `V (t) - V (t⁻¹) ∈ (p, t ^ p - 1)`. -/
theorem jones_sub_invert_mem_of_rotation {n p : ℕ} [hp : Fact p.Prime]
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, Knot.horiz (L i t) ≠ 0) {θ : ℝ}
    (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (hθ1 : Complex.exp (θ * Complex.I) ≠ 1)
    {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    jones P o - invert (jones P o) ∈ Ideal.span {(p : ℤ[T;T⁻¹]), T (2 * p : ℤ) - 1} := by
  obtain ⟨L', D, hiso, hD, hoff, hsym'⟩ :=
    Knot.exists_isotopic_symmetric_diagram hp.out.ne_zero L hL hθ hsym
  obtain ⟨Q, oQ, hQ⟩ := PD.exists_presents D
  rw [jones_eq_of_isDiagramOf_of_isotopic hiso hP ⟨D, hQ, hD.isDiagramOf⟩]
  exact jones_sub_invert_mem_of_symmetry hQ (hD.map_planeRotation hsym')
    (fun u v => by rw [planeDet_planeRotation])
    (hD.isOver_planeRotation hsym' hφ hpos hper) hφ hpos hper (planeRotation_iterate hθ)
    (hD.planeRotation_ne hoff hθ1)

end LinkPoly
