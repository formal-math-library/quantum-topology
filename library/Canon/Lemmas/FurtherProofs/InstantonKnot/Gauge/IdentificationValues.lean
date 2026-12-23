/-
Identifications of bundles over four-manifolds carry the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values

/-!
# Identifications and sizes of sections

An identification of two manifolds with bundles preserves the norms of all covariant derivatives of
a section.  In dimension four it is also an identification of the bundles of the values of the
deformation operator.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.orderSize_comp`: sizes agree.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.values`: the bundles of values are
  identified.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {j : OpenPartialHomeomorph N M}

section OrderSize

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : MetricBundle T V}
  {F' : MetricBundle T' V}

/-- The size at a point depends on the section near the point. -/
theorem orderSize_congr_of_eventuallyEq (m : ℕ) {f g : M → V} {x : M}
    (h : f =ᶠ[𝓝 x] g) : F.orderSize m f x = F.orderSize m g x := by
  induction m generalizing V with
  | zero => rw [orderSize_zero, orderSize_zero, h.eq_of_nhds]
  | succ m ih =>
    rw [orderSize_succ, orderSize_succ, h.eq_of_nhds]
    refine congrArg _ (ih ?_)
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact PiLp.ext fun i => deriv_congr_of_eventuallyEq hy i

/-- **Identifications preserve the sizes** of smooth sections with their derivatives. -/
theorem IsIdentification.orderSize_comp (h : F'.IsIdentification F j) (m : ℕ) {f : M → V} {x : N}
    (hx : x ∈ j.source) (hf : F.IsSmoothAt f (j x)) :
    F'.orderSize m (f ∘ j) x = F.orderSize m f (j x) := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    rw [orderSize_succ, orderSize_succ, ← ih h.forms hf.gradient]
    refine congrArg _ (orderSize_congr_of_eventuallyEq m ?_)
    filter_upwards [j.open_source.mem_nhds hx,
      (j.continuousAt hx).eventually hf.eventually_isDiffAt] with y hy hy'
    exact h.gradient_comp hy hy'

end OrderSize

section Values

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : MetricBundle T V}
  {F' : MetricBundle T' V}

/-- Gauges of the bundles of values are carried to gauges. -/
theorem IsGaugeMap.values {g : T'.Index → T.Index} (h : IsGaugeMap F' F j g) :
    IsGaugeMap F'.values F.values j g :=
  h.tensor (fun k _ hx => congrArg PropertyP.valueTurn (h.frame_turn k hx))
    fun k i _ hx => congrArg valueForm (h.connection_eq k i hx).symm

/-- **Values are carried to values.** -/
theorem IsIdentification.values (h : F'.IsIdentification F j) :
    F'.values.IsIdentification F.values j := by
  obtain ⟨S, G, g, g', h1, h2⟩ := h.exists_isGaugeMap
  have h3 := h1.values.isIdentification.trans h2.values.isIdentification.symm
  rwa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.symm_symm] at h3

end Values

end FurtherProofs.InstantonKnot.MetricBundle
