/-
The plane diagrams that the proofs call projections of a link are the official projections of the
link, with its components renumbered and reparametrised.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Diagram.Projection
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Isotopy

/-!
# Plane diagrams as projections of links

The proofs call a plane diagram a projection of a link (`Canon.PlaneDiagram.IsProjectionOf`) when
its curves are the vertical projections of the components in some numbering and after changes of
parameter that keep the directions.  The official notion `Diagram.PlaneDiagram.IsProjectionOf`
keeps the numbering and the parameters.  So the first is the second for the link with its
components renumbered and reparametrised.

## Main results

* `Published2.Links.PlaneDiagram.isProjectionOf_iff`: for any diagram and any link of the proofs.
* `Published2.Links.PlaneDiagram.isProjectionOf_toPeriodOne`: an official projection of a link is
  one in the sense of the proofs.
* `Published2.Links.PlaneDiagram.presents_iff`: a diagram presents a link in the sense of the proofs
  exactly when it is an official diagram of it, for some numbering of the components.
-/

noncomputable section

open scoped ContDiff Real Manifold

namespace Published2.Links.PlaneDiagram

/-- **Projections of the proofs are the official projections up to numbering and parameters**: a
plane diagram of the proofs is a projection of a link of the proofs exactly when, both read with
period `2π`, it is the official projection of the link with its components numbered in some way and
reparametrised by some changes of parameter that keep their directions. -/
theorem isProjectionOf_iff {D : Canon.PlaneDiagram} {M : Canon.Link} :
    D.IsProjectionOf M ↔ ∃ (e : Fin D.numComponents ≃ Fin M.numComponents)
      (φ : Fin D.numComponents → ℝ → ℝ) (hφ : ∀ i, Diagram.IsCircleReparam (φ i)),
      (ofPeriodOne D).IsProjectionOf ((Knot.Link.ofPeriodOne M e).reparam φ (fun i => (hφ i).1)
        (fun i => (hφ i).2.2) fun i => (hφ i).2.1) := by
  have hp : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity)
  have hq : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  constructor
  · rintro ⟨e, h, h₁, h₂⟩
    have hL : ∀ i t, (Knot.Link.ofPeriodOne M e) i (reparamOfPeriodOne (h i) t) =
        M.curve (e i) ((h i).toFun ((2 * π)⁻¹ * t)) := fun i t => by
      rw [Knot.Link.ofPeriodOne_apply, reparamOfPeriodOne, hp]
    refine ⟨e, fun i => reparamOfPeriodOne (h i), fun i => isCircleReparam_reparamOfPeriodOne _,
      fun i t => ?_, fun i j s t hst hne => ?_⟩
    · rw [Knot.Link.reparam_apply, hL]
      change planeCoord.symm (D.curve i ((2 * π)⁻¹ * t)) = _
      rw [← h₁]
      rfl
    · rw [Knot.Link.reparam_apply, Knot.Link.reparam_apply, hL, hL]
      exact h₂ (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) (planeCoord.symm.injective hst)
        fun h' => hne (sameParam_inv_iff.1 h')
  · rintro ⟨e, φ, hφ, h₁, h₂⟩
    have hL : ∀ i t, (Knot.Link.ofPeriodOne M e) i (φ i (2 * π * t)) =
        M.curve (e i) ((reparamToPeriodOne (hφ i)).toFun t) := fun i t => rfl
    have hc : ∀ i t, ofPeriodOne D i (2 * π * t) = planeCoord.symm (D.curve i t) := fun i t => by
      change planeCoord.symm (D.curve i ((2 * π)⁻¹ * (2 * π * t))) = _
      rw [hp]
    refine ⟨e, fun i => reparamToPeriodOne (hφ i), fun i t => ?_, fun p q hpq hne => ?_⟩
    · have h := h₁ i (2 * π * t)
      rw [Knot.Link.reparam_apply, hL, hc] at h
      exact (planeCoord.symm.injective h).symm
    · have h := h₂ p.1 q.1 (2 * π * p.2) (2 * π * q.2) (by rw [hc, hc, hpq])
        fun h' => hne (sameParam_iff.2 h')
      rw [Knot.Link.reparam_apply, Knot.Link.reparam_apply, hL, hL] at h
      change D.IsOver p.1 ((2 * π)⁻¹ * (2 * π * p.2)) ↔ _ at h
      rwa [hp] at h

/-- An official plane diagram that is the official projection of an official link is, read with
period one, a projection of it in the sense of the proofs. -/
theorem isProjectionOf_toPeriodOne {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsProjectionOf L) :
    (toPeriodOne D).IsProjectionOf L.toPeriodOne := by
  refine ⟨Equiv.refl _, fun _ => .id, fun (i : Fin n) t => ?_, fun p q hpq hne => ?_⟩
  · change _ = planeCoord (D i (2 * π * t))
    rw [h.1]
    rfl
  · exact h.2 p.1 q.1 _ _ (planeCoord.injective hpq) fun h' => hne (sameParam_iff.2 h')

/-- A link of period one is isotopic to its form of period `2π`, read back with period one. -/
theorem isIsotopic_toPeriodOne_ofPeriodOne {n : ℕ} (M : Canon.Link)
    (e : Fin n ≃ Fin M.numComponents) : (Knot.Link.ofPeriodOne M e).toPeriodOne.IsIsotopic M := by
  refine ⟨e, .refl, fun _ => .id, fun (i : Fin n) t => ?_⟩
  change M.curve (e i) ((2 * π)⁻¹ * (2 * π * t)) = M.curve (e i) t
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- **Diagrams of links of the proofs are the official ones**: a plane diagram of the proofs
presents a link of the proofs exactly when, both read with period `2π`, it is an official diagram
of the link, for some numbering of its components. -/
theorem presents_iff {D : Canon.PlaneDiagram} {M : Canon.Link} :
    D.Presents M ↔ ∃ e : Fin D.numComponents ≃ Fin M.numComponents,
      (ofPeriodOne D).IsDiagramOf (Knot.Link.ofPeriodOne M e) := by
  constructor
  · rintro ⟨M', hM, hD⟩
    obtain ⟨e, φ, hφ, h⟩ := isProjectionOf_iff.1 hD
    obtain ⟨e', he'⟩ := Knot.Link.exists_isotopicB_ofPeriodOne
      ((isIsotopic_toPeriodOne_ofPeriodOne M' e).trans hM.symm)
    exact ⟨e', _, he'.symm.trans (Knot.Link.isotopic_reparam _ φ (fun i => (hφ i).1)
      (fun i => (hφ i).2.2) fun i => (hφ i).2.1), h⟩
  · rintro ⟨e, L, hL, hD⟩
    refine ⟨L.toPeriodOne, ((isIsotopic_toPeriodOne_ofPeriodOne M e).symm).trans
      (Knot.Link.isIsotopic_toPeriodOne hL), ?_⟩
    have h := isProjectionOf_toPeriodOne hD
    rwa [toPeriodOne_ofPeriodOne] at h

end Published2.Links.PlaneDiagram
