import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.GenericPlane

/-!
# The plane diagram of a link in general position

`Canon.Link.IsGeneric.planeDiagram` is the vertical projection of a link of period one in general
position, the higher branch passing over. The official notion is the relation
`Diagram.PlaneDiagram.IsProjectionOf` between a plane diagram and a link of period `2π`.

## Main results

* `Published3.Links.PlaneDiagram.isProjectionOf_iff_toPeriodOne_eq`: a plane diagram is the official
  projection of a link exactly when, run with period one, it is the plane diagram of the link.
* `Published3.Links.PlaneDiagram.isProjectionOf_ofPeriodOne_planeDiagram`: the plane diagram of a
  link of period one in general position is the official projection of the link, both run with
  period `2π`.
-/

noncomputable section

open scoped Manifold
open Real

namespace Published3.Links.PlaneDiagram

open SharedLemmasB.PlaneDiagram

variable {n : ℕ}

/-- The official projection of a link, run with period one, is the plane diagram of the link. -/
theorem toPeriodOne_eq_planeDiagram {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) : toPeriodOne D = hD.isGeneric_toPeriodOne.planeDiagram := by
  have hg := hD.isGeneric_toPeriodOne
  unfold toPeriodOne Canon.Link.IsGeneric.planeDiagram
  congr 1
  · funext i t
    exact (Diagram.shadow_toPeriodOne hD i t).symm
  · funext i t
    refine propext ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, s, hs, hne⟩ := D.isOver_crossing h
      have hc : 2 * π * (s / (2 * π)) = s := mul_div_cancel₀ s (by positivity)
      refine ⟨(j, s / (2 * π)), (Diagram.shadow_eq_shadow_iff hD).2 (by rw [hc]; exact hs),
        fun h' => hne ?_, ?_⟩
      · have := Canon.CurveFamily.sameParam_iff_two_pi_mul.1 h'
        rwa [hc] at this
      · change L j (2 * π * (s / (2 * π))) 2 < L i (2 * π * t) 2
        rw [hc]
        exact (hD.2 i j _ s hs hne).1 h
    · rintro ⟨q, hq, hne, hlt⟩
      exact (hD.2 i q.1 _ _ ((Diagram.shadow_eq_shadow_iff hD).1 hq)
        fun h' => hne (Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h')).2 hlt

/-- **The projections agree**: a plane diagram is the official projection of a link `L` exactly when
`L`, run with period one, is in general position and the diagram, run with period one, is its plane
diagram. -/
theorem isProjectionOf_iff_toPeriodOne_eq {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    D.IsProjectionOf L ↔ ∃ h : L.toPeriodOne.IsGeneric, toPeriodOne D = h.planeDiagram := by
  refine ⟨fun hD => ⟨hD.isGeneric_toPeriodOne, toPeriodOne_eq_planeDiagram hD⟩, ?_⟩
  rintro ⟨h, hD⟩
  obtain ⟨D', hD'⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne h
  have e : (⟨n, D'⟩ : Σ n, Diagram.PlaneDiagram n) = ⟨n, D⟩ :=
    equivPeriodOne.injective ((toPeriodOne_eq_planeDiagram hD').trans hD.symm)
  obtain rfl : D' = D := eq_of_heq (Sigma.mk.inj e).2
  exact hD'

/-- **The projections agree**: the plane diagram of a link of period one in general position, run
with period `2π`, is the official projection of the link run with period `2π`. -/
theorem isProjectionOf_ofPeriodOne_planeDiagram {M : Canon.Link} (hM : M.IsGeneric) :
    (ofPeriodOne hM.planeDiagram).IsProjectionOf
      (Knot.Link.ofPeriodOne M (Equiv.refl (Fin M.numComponents))) := by
  have h : (Knot.Link.ofPeriodOne M (Equiv.refl (Fin M.numComponents))).toPeriodOne.IsGeneric := by
    rwa [Knot.Link.toPeriodOne_ofPeriodOne]
  refine isProjectionOf_iff_toPeriodOne_eq.2 ⟨h, ?_⟩
  refine (equivPeriodOne.apply_symm_apply hM.planeDiagram).trans ?_
  congr 1
  exact (Knot.Link.toPeriodOne_ofPeriodOne M).symm

end Published3.Links.PlaneDiagram
