/-
Maps to the surface on deformed sources, tending to that of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Perturbation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Perturbations of the surface projection of a twisted curve

A perturbation of a twisted curve is a sequence of maps with the boundary conditions of the diagram
on sources deformed less and less, tending to that of the curve, such that what the twist makes of
each of them over the deformed projection solves the equation of a curve.  Off the support of the
twist these are the perturbations for the diagram.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.over`: what the twist makes of a map over a projection.
* `BorderedFloer.Isotopy.SolvesAt`: the equation on a deformed source at one point.
* `BorderedFloer.Isotopy.IsPerturbation`: the sequences.

## Main results

* `BorderedFloer.Isotopy.solvesAt_iff`: the equation off the support.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace DiscBranchedCover BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type}

variable (H) in
/-- What the twist makes of the map `f` over the map `w` to the plane. -/
abbrev TwistedDiagram.over (w : X → ℂ) (f : X → H.Surface) (q : X) : H.Surface :=
  H.twist (w q) (f q)

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {ι κ : Type} [Fintype κ]

variable (H) in
/-- What the twist makes of `f` over the projection deformed by `b` solves at `p` the equation of a
curve for `J`. -/
def SolvesAt (D : DeformationData v ι κ) (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (b : D.Parameter)
    (f : X → H.Surface) (p : X) : Prop :=
  Strips.SolvesAt H.toAnalyticBorderedDiagram D J b (H.over (D.deform b) f) p

variable (H) in
/-- A family of which every term solves the equation of a twisted curve on its deformed source. -/
structure IsPerturbation (D : DeformationData v ι κ) (V : Set H.Surface)
    (P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (u : X → H.Surface) (Pm Pp : Set X) (E : ℕ → Set X)
    (P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (b : ℕ → D.Parameter)
    (U : ℕ → X → H.Surface) : Prop extends
    IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp E P b U where
  /-- The equation holds at every point. -/
  solvesAt : ∀ n p, SolvesAt H D (P n) (b n) (U n) p

/-- Whether the equation of a curve holds at a point depends on the map near it only. -/
theorem _root_.BorderedFloer.Strips.SolvesAt.congr_of_eventuallyEq {H : AnalyticBorderedDiagram Z}
    {D : DeformationData v ι κ} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : D.Parameter}
    {f g : X → H.Surface} {p : X} (h : Strips.SolvesAt H D J b f p) (hg : g =ᶠ[𝓝 p] f) :
    Strips.SolvesAt H D J b g p := by
  intro e he z hz ht hpe
  have hev : g ∘ param e =ᶠ[𝓝 z] f ∘ param e := by
    have hc := (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds ht)
    exact (hpe ▸ hc.tendsto).eventually hg
  obtain ⟨h1, h2⟩ := h e he z hz ht hpe
  refine ⟨h1.congr_of_eventuallyEq hev, fun w => ?_⟩
  rw [hev.mfderiv_eq, show g (param e z) = f (param e z) from hev.self_of_nhds]
  exact h2 w

/-- So does that of a twisted curve. -/
theorem SolvesAt.congr_of_eventuallyEq {D : DeformationData v ι κ}
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : D.Parameter} {f g : X → H.Surface} {p : X}
    (h : SolvesAt H D J b f p) (hg : g =ᶠ[𝓝 p] f) : SolvesAt H D J b g p :=
  Strips.SolvesAt.congr_of_eventuallyEq h (hg.mono fun q hq => congrArg (H.twist (D.deform b q)) hq)

/-- Off the support of the twist the equation is that of the diagram. -/
theorem solvesAt_iff {D : DeformationData v ι κ} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    {b : D.Parameter} {f : X → H.Surface} {p : X} (hf : ContinuousAt f p)
    (hp : f p ∉ H.twist.support) :
    SolvesAt H D J b f p ↔ Strips.SolvesAt H.toAnalyticBorderedDiagram D J b f p := by
  have hev : H.over (D.deform b) f =ᶠ[𝓝 p] f := by
    filter_upwards [hf.eventually (H.twist.isClosed_support.isOpen_compl.mem_nhds hp)] with q hq
    exact H.twist.toFun_of_notMem _ _ hq
  exact ⟨fun h => Strips.SolvesAt.congr_of_eventuallyEq h hev.symm,
    fun h => Strips.SolvesAt.congr_of_eventuallyEq h hev⟩

end BorderedFloer.Isotopy
