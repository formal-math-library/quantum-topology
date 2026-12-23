/-
Plane diagrams of unoriented links, with period one and with period `2π`.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Projection
import Canon.Published3.Diagram.UnorientedLinkDiagram

/-!
# Plane diagrams of unoriented links

A plane diagram of period one presents an unoriented link when it presents the link with some of its
components reversed. Officially a plane diagram, with curves of period `2π`, is a diagram of an
unoriented link when it is the projection of an equivalent one. Rescaling the parameters turns one
notion into the other.

## Main results

* `Published3.Links.presentsUnoriented_iff_isUnorientedDiagramOf`: the two notions agree.
-/

open SharedLemmasB.PlaneDiagram
open scoped Manifold

namespace Published3.Links

/-- A link with its components renumbered and run through with other parameters is isotopic to the
link. -/
theorem isIsotopic_rerun {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) (h : Fin n → Canon.CircleReparam) :
    (rerun L σ h).toPeriodOne.IsIsotopic L.toPeriodOne := by
  refine ⟨σ, .refl, h, fun i t => ?_⟩
  change L (σ i) (2 * Real.pi * (h i).toFun (2 * Real.pi * t / (2 * Real.pi))) = _
  rw [mul_div_cancel_left₀ t (by positivity)]
  rfl

/-- **Diagrams of unoriented links.** Read with period one, a plane diagram presents an unoriented
link in the sense of the proofs exactly when it has as many curves as the link has components and is
officially a diagram of the unoriented link. By `SharedLemmasB.PlaneDiagram.equivPeriodOne` and
`Knot.Link.toPeriodOne_ofPeriodOne` these are all diagrams and all links of the proofs. -/
theorem presentsUnoriented_iff_isUnorientedDiagramOf {m n : ℕ} (D : Diagram.PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    (toPeriodOne D).PresentsUnoriented L.toPeriodOne ↔
      ∃ h : m = n, IsUnorientedDiagramOf D (h ▸ L) := by
  constructor
  · rintro ⟨r, L', hL, hD⟩
    obtain ⟨k, L', rfl⟩ : ∃ (k : ℕ) (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) k), K.toPeriodOne = L' :=
      ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne L'⟩
    obtain rfl : m = k := Fin.equiv_iff_eq.1 ⟨hL.choose⟩
    obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨hD.choose⟩
    obtain ⟨σ, h, hD⟩ := isProjectionOf_toPeriodOne_iff.1 hD
    exact ⟨rfl, _, Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.1
      ⟨r, hL.trans (isIsotopic_rerun L' σ h).symm⟩, hD⟩
  · rintro ⟨rfl, L', hL, hD⟩
    obtain ⟨r, hL⟩ := Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2 hL
    refine ⟨r, _, hL, isProjectionOf_toPeriodOne_iff.2 ⟨1, fun _ => .id, ?_⟩⟩
    have h : rerun L' 1 (fun _ => .id) = L' := Knot.Link.ext fun i t => by
      change L' i (2 * Real.pi * (t / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ t (by positivity)]
    rwa [h]

end Published3.Links
