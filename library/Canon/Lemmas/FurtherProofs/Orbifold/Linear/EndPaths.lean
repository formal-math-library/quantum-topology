/-
Sections on a cylindrical end of an orbifold as paths of sections over the slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Readings

/-!
# Sections on an end as paths

A section over an orbifold which vanishes at small times of an end is a path of sections over the
slice.  Its covariant derivatives are bounded by a weight of the time if and only if the derivatives
of the path in charts are.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle.orderSize_pull`: the derivatives.
* `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle.isReadingPath_iff`: the bounds.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X (n + 1)} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {e : T.End J} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {F : MetricBundle T V}
  {F₁ : MetricBundle e.frame S} {ρ : V ≃ₗᵢ[ℝ] S} (h : e.IsSliceBundle F F₁ ρ) {u : X → V}
  (hu : F.IsSmooth u) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0)
include h hu hδ h0

/-- **The covariant derivatives** on the end. -/
theorem orderSize_pull (m : ℕ) {p : ℝ × e.Slice} (hp : p ∈ e.map.source) :
    F₁.cylinder.orderSize m (fun p => ρ (e.pull u p)) p = F.orderSize m u (e.map p) := by
  obtain ⟨G, hG, hρ⟩ := h
  have h1 := End.isSmooth_pull hG hu hδ h0
  rw [← hG.orderSize_comp m hp (hu.isSmoothAt _),
    ← MetricBundle.orderSize_congr_of_eventuallyEq m (pull_eventuallyEq u hp)]
  refine le_antisymm (hρ.orderSize_le (fun v => (ρ.norm_map v).le) m h1 p) ?_
  have h2 := hρ.symm.orderSize_le (fun v => (ρ.symm.norm_map v).le) m (hρ.isSmooth h1) p
  simpa using h2

variable [MeasurableSpace E'] [BorelSpace E'] {w : ℝ → ℝ} {c : ℝ} {q : ℝ → SmoothSection F₁}

/-- **Bounds of a path over the slice** are bounds on the end. -/
theorem isReadingPath_iff (hw : ∀ t, 0 ≤ w t) (hq : ∀ t y, q (t + c) y = ρ (e.pull u (t, y))) :
    IsReadingPath F₁.readings w q ↔ ∀ m, ∃ C : ℝ≥0, ∀ p ∈ e.map.source,
      F.orderSize m u (e.map p) ≤ C * ENNReal.ofReal (w (p.1 + c)) := by
  have h1 : F₁.cylinder.IsSmooth fun p : ℝ × e.Slice => q p.1 p.2 := by
    refine (congrArg F₁.cylinder.IsSmooth (funext fun p => ?_)).mp
      ((h.isSmooth_pull hu hδ h0).comp_add (-c))
    rw [← hq, neg_add_cancel_right]
  have h2 (m : ℕ) (p : ℝ × e.Slice) : F₁.cylinder.orderSize m (fun p => q p.1 p.2) (p.1 + c, p.2) =
      F₁.cylinder.orderSize m (fun p => ρ (e.pull u p)) p := by
    rw [← MetricBundle.orderSize_comp_add h1, funext fun p : ℝ × e.Slice => hq p.1 p.2]
  rw [MetricBundle.isReadingPath_iff hw, and_iff_right h1]
  refine forall_congr' fun m => exists_congr fun C => ⟨fun h3 p hp => ?_, fun h3 p => ?_⟩
  · rw [← h.orderSize_pull hu hδ h0 m hp, ← h2]
    exact h3 _
  · obtain ⟨p, rfl⟩ : ∃ p' : ℝ × e.Slice, p = (p'.1 + c, p'.2) := ⟨(p.1 - c, p.2), by simp⟩
    rw [h2]
    by_cases hp : p ∈ e.map.source
    · rw [h.orderSize_pull hu hδ h0 m hp]
      exact h3 p hp
    · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m ?_).trans_le zero_le
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [pull_eventuallyEq_zero h0
        ((not_lt.1 fun h => hp ((e.mem_source_map p).2 h)).trans_lt hδ)] with y hy
      rw [hy]
      exact map_zero ρ

end FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle
