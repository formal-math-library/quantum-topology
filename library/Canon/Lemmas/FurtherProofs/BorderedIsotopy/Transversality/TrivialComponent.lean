/-
The components on which the surface projection of a twisted curve is constant.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.TrivialComponent
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving

/-!
# Trivial components of twisted curves

Where the surface projection of a twisted curve is constant near a puncture at `-∞`, so is the
moving map, as the twist does nothing near the crossing there.  So the moving map is constant on
the component, and as the crossing lies off the support of the twist, so is the surface
projection: the component is a strip over the strip.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.trivial_component`: the trivial components.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Isotopy.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- **Trivial components.**  A component on which the surface projection is constant near the
puncture at `-∞` is a strip over the strip. -/
theorem trivial_component
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hev : ∀ᶠ p in 𝓝 q₀, u p = u q₀) :
    EqOn u (fun _ => u q₀) (connectedComponent q₀) ∧ connectedComponent q₀ ∩ Pm = {q₀} ∧
      (∃ q₁, connectedComponent q₀ ∩ Pp = {q₁}) ∧ Disjoint (connectedComponent q₀) E ∧
      BijOn v (connectedComponent q₀ \ (Pm ∪ Pp)) closedStrip := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hm₀ : H.moving Pm Pp u v q₀ = u q₀ := TwistedDiagram.moving_of_mem (.inl hq₀)
  have hinj : InjOn (H.moving Pm Pp u v) Pm := h.asymptotic.1.1.congr fun q hq =>
    (TwistedDiagram.moving_of_mem (.inl hq)).symm
  obtain ⟨hu, hm, hp, hbij⟩ := (h.isInsideCurve hJ).trivial_component hinj hq₀ (by
    filter_upwards [hev, h.moving_eventually_eq (.inl hq₀)] with p hp hp'
    rw [hp', hp, hm₀])
  have hu' : EqOn u (fun _ => u q₀) (connectedComponent q₀) := fun q hq => by
    have h1 : H.moving Pm Pp u v q = u q₀ := (hu hq).trans hm₀
    by_cases hqP : q ∈ Pm ∪ Pp
    · rwa [TwistedDiagram.moving_of_mem hqP] at h1
    rw [TwistedDiagram.moving_of_notMem hqP] at h1
    have h2 := H.twist.toFun_of_notMem (v q) _ (h.notMem_support hq₀)
    exact (H.twist.inv_toFun (v q) (u q)).symm.trans
      ((congrArg _ (h1.trans h2.symm)).trans (H.twist.inv_toFun _ _))
  refine ⟨hu', hm, hp, disjoint_left.2 fun q hqC hqE => ?_, hbij⟩
  exact disjoint_left.1 h.punctures.2.2.2 (Or.inl hq₀)
    ((h.eq_puncture_iff q₀).1 ((hu' hqC).symm.trans ((h.eq_puncture_iff q).2 hqE)))

end BorderedFloer.Isotopy.IsSimpleCurve
