/-
Flat connections with a time component on the flat cylinder.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FlatForms

/-!
# A time component on an end

On the flat cylinder the connection `f(t) J dt` on the trivial bundle is flat and has zero slices.
On an end it tends to the product connection if `f` vanishes late, although it is not in temporal
gauge; if `f` is one late, it has no limit.

## Main results

* `GaugeAnalysis.WebsExamples.slice_timeForm`, `GaugeAnalysis.WebsExamples.curvature_slice_timeForm`: its
  slices are zero, and so flat.
* `GaugeAnalysis.WebsExamples.isAsymptotic_timeMarked`: its limit, if `f` vanishes late.
* `GaugeAnalysis.WebsExamples.not_isAsymptotic_timeMarked`: it has no limit if `f` is one late.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open InstantonWeb.FlatCylinder

variable {T : Set ℝ} (e : ProductEnd lineFlat flatMetric T)

/-- Its slices are zero. -/
theorem slice_timeForm (f : ℝ → ℝ) (t : ℝ) (i : (smoothAtlas 3).Index) (x : Coord 3) (μ : Fin 3) :
    e.slice (timeForm f) t i x μ = 0 :=
  if_neg fun h => Fin.succ_ne_zero μ h.2

/-- They are flat. -/
theorem curvature_slice_timeForm (f : ℝ → ℝ) (t : ℝ) (i : (smoothAtlas 3).Index) (x : Coord 3)
    (μ ν : Fin 3) : curvature (e.slice (timeForm f) t) i x μ ν = 0 := by
  simp [curvature, slice_timeForm, pderiv]

/-- Its time part at a time of the end. -/
theorem timeForm_timeCons {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ T) (i : (smoothAtlas 3).Index)
    (x : Coord 3) : timeForm f (e.index i) (timeCons t x) 0 = f t • generator := by
  have hm : timeCons t x ∈ lineCharts.domain (e.index i) := by
    rw [e.domain_index i]
    exact ⟨ht, trivial⟩
  exact if_pos ⟨hm.1, rfl⟩

/-- If `f` vanishes late on an end, the connection tends to the product connection there. -/
theorem isAsymptotic_timeMarked {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hT : T = window (e.index ()))
    {O T' : Set ℝ} (hO : IsOpen O) (hO' : O ⊆ T) (h' : T' ⊆ O) (h0 : ∀ t ∈ O, f t = 0) :
    e.IsAsymptotic (timeMarked hf) (spaceMarked 0) T' := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
    isExpSmall_of_eventually hO h' fun t ht i x => ⟨?_, fun μ => ?_⟩⟩
  · rintro p ⟨-, rfl⟩
    refine ⟨e.index (), Prod.ext rfl (Set.ext fun z => ?_)⟩
    change z 0 ∈ window (e.index ()) ∧ spaceProj z ∈ univ ↔
      z 0 ∈ T ∧ spacePart z ∈ (univ : Set (Coord 3)) \ (∅ ∪ ∅)
    rw [← hT]
    simp
  · change timeForm f (e.index i) (timeCons t x) 0 - 0 = 0
    rw [timeForm_timeCons e (hO' ht), h0 t ht, zero_smul_end, sub_zero]
  · change e.slice (timeForm f) t i x μ - (if μ = 0 then (0 : ℝ) • generator else 0) = 0
    rw [slice_timeForm, zero_smul_end, ite_self, sub_zero]

/-- If `f` is one at the times after `1`, the connection has no limit on the right end. -/
theorem not_isAsymptotic_timeMarked (e : ProductEnd lineFlat flatMetric (Ioi 1)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h1 : ∀ t, 1 < t → f t = 1)
    (α : MarkedConnection (smoothAtlas 3) univ ∅) :
    ¬ e.IsAsymptotic (timeMarked hf) α (Ici 2) := fun h => by
  obtain ⟨δ, hδ, hb⟩ := h.2.2.2
  refine not_isExpSmall_of_eq (u := fun t => ((0 : FrameZeroForm (smoothAtlas 3)), fun i x _ =>
    (e.oneFormPath (timeForm f) t - ((0 : FrameZeroForm (smoothAtlas 3)), α.form)).1 i x))
    (fun t ht => ?_) ⟨δ, hδ, fun i C hC hs k => (hb i C hC hs k).imp fun c hc t ht x hx =>
      ⟨?_, fun _ => (hc t ht x hx).1⟩⟩
  · exact (sub_zero _).trans ((timeForm_timeCons e ht _ _).trans (by rw [h1 t ht, one_smul]))
  · simpa using (norm_nonneg _).trans (hc t ht x hx).1

end GaugeAnalysis.WebsExamples

end
