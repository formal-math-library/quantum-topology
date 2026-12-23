/-
Orbifolds below manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Orbifolds below manifolds

Let `r` be a map from a manifold to an orbifold which near each point lifts to an isometry to the
manifold over the orbifold, and let the bundles and connections correspond.  Then sections over the
orbifold are sections over the manifold, with the same derivatives.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsBelow`, `FurtherProofs.Orbifold.MetricBundle.IsBelow`

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsBelow.isSmoothAt_comp_iff`: smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.IsBelow.deriv_comp`: derivatives.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame J M n}
  {r : M → X} {x : M}

/-- Near each point `r` lifts to an isometry to the manifold over the orbifold. -/
def MetricFrame.IsBelow (T : MetricFrame I X n) (S : InstantonKnot.MetricFrame J M n)
    (r : M → X) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph M (Cover I X), x ∈ e.source ∧ (∀ y ∈ e.source, proj (e y) = r y)
    ∧ S.IsIdentification T.cover e

theorem MetricFrame.IsBelow.continuous (h : T.IsBelow S r) : Continuous r :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, hx, he, -⟩ := h x
    exact (continuous_proj.continuousAt.comp (e.continuousAt hx)).congr
      (eventually_of_mem (e.open_source.mem_nhds hx) he)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricBundle

/-- Near each point `r` lifts to an identification of `G` with the bundle over the manifold. -/
def IsBelow (F : MetricBundle T V) (G : InstantonKnot.MetricBundle S V) (r : M → X) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph M (Cover I X), x ∈ e.source ∧ (∀ y ∈ e.source, proj (e y) = r y)
    ∧ G.IsIdentification F.cover e

variable {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} {f : X → V}

theorem isBelow_cover [FiniteDimensional ℝ V] (F : MetricBundle T V) : F.IsBelow F.cover proj :=
  fun y => ⟨.ofSet univ isOpen_univ, mem_univ y, fun _ _ => rfl, F.cover.isIdentification_ofSet _⟩

namespace IsBelow

variable (h : F.IsBelow G r)
include h

theorem toIsBelow : T.IsBelow S r := fun x =>
  (h x).imp fun _ he => ⟨he.1, he.2.1, he.2.2.toIsIdentification⟩

/-- The product with the line. -/
theorem cylinder : F.cylinder.IsBelow G.cylinder (Prod.map id r) := fun p => by
  obtain ⟨e, hx, he, hF⟩ := h p.2
  exact ⟨(OpenPartialHomeomorph.refl ℝ).prod e, ⟨mem_univ _, hx⟩,
    fun q hq => Prod.ext rfl (he q.2 hq.2), hF.cylinder⟩

variable [FiniteDimensional ℝ V]

theorem forms [CompleteSpace E'] : F.forms.IsBelow G.forms r := fun x =>
  (h x).imp fun _ he => ⟨he.1, he.2.1, he.2.2.forms⟩

variable [I.Boundaryless]

/-- **Smooth sections correspond.** -/
theorem isSmoothAt_comp_iff : G.IsSmoothAt (f ∘ r) x ↔ F.IsSmoothAt f (r x) := by
  obtain ⟨e, hx, he, hF⟩ := h x
  have h1 : f ∘ r =ᶠ[𝓝 x] (f ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy using congrArg f (he y hy).symm
  rw [← he x hx, isSmoothAt_proj, ← hF.isSmoothAt_comp_iff hx]
  exact ⟨fun h => h.congr_of_eventuallyEq h1.symm, fun h => h.congr_of_eventuallyEq h1⟩

theorem isSmooth_comp (hf : F.IsSmooth f) : G.IsSmooth (f ∘ r) :=
  InstantonKnot.MetricBundle.isSmooth_iff.2 fun _ => h.isSmoothAt_comp_iff.2 (hf.isSmoothAt _)

theorem isDiffAt_comp (hf : F.IsDiffAt f (r x)) : G.IsDiffAt (f ∘ r) x := by
  obtain ⟨e, hx, he, hF⟩ := h x
  rw [← he x hx] at hf
  refine MDifferentiableAt.congr_of_eventuallyEq ((hF.isDiffAt_comp_iff hx).2 hf.cover) ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg (fun z => G.turn _ y (f z)) (he y hy).symm

/-- **Covariant derivatives agree.** -/
theorem deriv_comp (hf : F.IsDiffAt f (r x)) (i : Fin n) :
    G.deriv i (f ∘ r) x = F.deriv i f (r x) := by
  obtain ⟨e, hx, he, hF⟩ := h x
  have h1 : f ∘ r =ᶠ[𝓝 x] (f ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy using congrArg f (he y hy).symm
  rw [← he x hx] at hf ⊢
  rw [InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1, hF.deriv_comp hx hf.cover,
    hf.deriv_proj]

theorem gradient_comp (hf : F.IsDiffAt f (r x)) : G.gradient (f ∘ r) x = F.gradient f (r x) :=
  PiLp.ext (h.deriv_comp hf)

/-- **The sizes of sections with their derivatives agree.** -/
theorem orderSize_comp [CompleteSpace E'] (m : ℕ) (hf : F.IsSmoothAt f (r x)) :
    G.orderSize m (f ∘ r) x = F.orderSize m f (r x) := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    rw [InstantonKnot.MetricBundle.orderSize_succ, orderSize_succ, ← ih h.forms hf.gradient]
    refine congrArg _ (InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq m ?_)
    filter_upwards [h.toIsBelow.continuous.continuousAt.eventually hf.eventually_isDiffAt]
      with y hy using h.gradient_comp hy

end IsBelow

end MetricBundle

namespace MetricFrame.IsBelow

variable {f : X → V} (h : T.IsBelow S r)
include h

/-- Functions are sections of the trivial bundle. -/
theorem trivial : (MetricBundle.trivial T V).IsBelow (InstantonKnot.MetricBundle.trivial S V) r :=
  fun x => (h x).imp fun _ he => ⟨he.1, he.2.1, he.2.2.trivial⟩

variable [FiniteDimensional ℝ V] [I.Boundaryless]

/-- Smooth functions correspond. -/
theorem contMDiffAt_comp_iff :
    ContMDiffAt J 𝓘(ℝ, V) ∞ (f ∘ r) x ↔ IsSmoothFunctionAt I f (r x) :=
  h.trivial.isSmoothAt_comp_iff

/-- Derivatives of functions agree. -/
theorem frameDeriv_comp (hf : IsDiffFunctionAt I f (r x)) (i : Fin n) :
    Manifold.frameDeriv S.frame i (f ∘ r) x = T.frameDeriv i f (r x) := by
  have h1 := h.trivial.deriv_comp hf i
  rwa [InstantonKnot.MetricBundle.deriv_trivial, MetricBundle.deriv_trivial] at h1

end MetricFrame.IsBelow

end FurtherProofs.Orbifold
