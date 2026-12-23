/-
Data for the instanton complex of a closed manifold on which no marked connection is flat.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Lemmas.TopologicalTheories.Excision.FlatMarking
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.WebProductSphere.Metric

/-!
# Data for the complex on the circle times the sphere

On the circle times the sphere, marked everywhere and along the circle over a pole, no connection
is flat: the chart that misses the curve is simply connected, and so a lift off the curve of a flat
bundle extends across it.  So the perturbation with no terms is good up to every index, and the
product metric gives data with no generator and zero homology.

## Main results

* `GaugeAnalysis.WebProductSphere.notMem_criticalSet`: no marked connection is critical.
* `GaugeAnalysis.WebProductSphere.isGoodUpTo_nil`: goodness up to every index.
* `GaugeAnalysis.WebProductSphere.exists_floerData`: closed data, with convex charts, no generator and
  zero homology.
-/

noncomputable section

namespace GaugeAnalysis.WebProductSphere

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.FlatModel

attribute [local instance] fact_plane fact_space

/-- Space off an axis is connected. -/
theorem isPreconnected_offAxis : IsPreconnected {x : Coord 3 | x 1 ^ 2 + x 2 ^ 2 ≠ 0} := by
  have hc : IsConnected ({0}ᶜ : Set Plane) := isConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank]; norm_num) 0
  have hf : Continuous fun p : ℝ × Plane => pt p.1 (p.2 0) (p.2 1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> fun_prop)
  have e : {x : Coord 3 | x 1 ^ 2 + x 2 ^ 2 ≠ 0} =
      (fun p : ℝ × Plane => pt p.1 (p.2 0) (p.2 1)) '' (univ ×ˢ {0}ᶜ) := by
    ext x
    refine ⟨fun h => ⟨(x 0, WithLp.toLp 2 ![x 1, x 2]), ⟨mem_univ _, fun h0 => h ?_⟩,
      coord_ext fun k => by fin_cases k <;> simp⟩, ?_⟩
    · have a : x 1 = 0 := by simpa using congrArg (fun v : Plane => v 0) h0
      have b : x 2 = 0 := by simpa using congrArg (fun v : Plane => v 1) h0
      simp [a, b]
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩ h
      refine hp (PiLp.ext fun k => ?_)
      simp only [pt_one, pt_two] at h
      fin_cases k <;> simp <;> nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
  rw [e]
  exact (isPreconnected_univ.prod hc.isPreconnected).image _ hf.continuousOn

/-- A height on the sphere is at most one. -/
theorem height_le (p : M) : (p.2 : Coord 3) 2 ≤ 1 ∧ -1 ≤ (p.2 : Coord 3) 2 := by
  have := ball_sq p.2
  constructor <;> nlinarith [sq_nonneg ((p.2 : Coord 3) 0), sq_nonneg ((p.2 : Coord 3) 1)]

/-- **No marked connection is critical without a perturbation.** -/
theorem notMem_criticalSet (c : MarkedConnection atlas (univ : Set M) curve) :
    c.form ∉ criticalForms metric ([] : Perturbation atlas univ curve) c.spin := by
  intro hc
  have hflat : ∀ i x μ ν, curvature c.form i x μ ν = 0 := fun i x μ ν =>
    FarTopology.Excision.ParallelFrame.curvature_eq_zero metric c.spin hc (mem_univ x) μ ν
  have hr : ∀ (i : Bool × Bool) (p : M), p ∈ range (atlas.chart i) ↔ incl p ∈ half i :=
    fun i p => mem_range_chart
  refine FarTopology.Excision.FlatMarking.not_isMarking c.spin (fun _ => rfl) chart_injective
    c.isConnection hflat (plus := (true, true)) (minus := (true, false))
    (m := chart (true, false) 0) ?_ ?_ ?_ ?_ ⟨0, rfl⟩ c.isMarking
  · rintro p hp
    refine ⟨mem_univ p, ?_⟩
    rintro (h | h)
    · exact h
    · have := ((hr _ p).1 hp).2
      simp only [curve, mem_ofPred_eq] at h
      simp [sgn, incl, h] at this
  · rintro p ⟨hp, hw⟩
    refine (hr _ p).2 ⟨((hr _ p).1 hp).1, ?_⟩
    show sgn true * (p.2 : Coord 3) 2 < 1
    simpa [sgn] using lt_of_le_of_ne (height_le p).1 hw
  · rw [show atlas.chart (true, true) ⁻¹' range (atlas.chart (true, false)) =
      {x : Coord 3 | x 1 ^ 2 + x 2 ^ 2 ≠ 0} from ?_]
    · exact isPreconnected_offAxis
    ext x
    refine ((hr _ _).trans (incl_chart_mem_iff _ _ x)).trans ?_
    simp [overlap]
  · simp [curve, chart, ballVal, sgn]

/-- No connection being flat, the perturbation with no terms is good up to every index. -/
theorem isGoodUpTo_nil (k : ℤ) :
    IsGoodUpTo metric ([] : Perturbation atlas (univ : Set M) curve) k :=
  (Supplements.isGoodUpTo_iff_isGoodOver isOriented_atlas fun _ => convex_univ).2 fun c h =>
    absurd h (notMem_criticalSet c)

/-- The data: the product metric and no perturbation. -/
def floerData : FloerData (M := M) model (∅ : Set M) univ curve where
  atlas := atlas
  isOriented := isOriented_atlas
  convex_domain _ := convex_univ
  metric := metric
  perturbation := []
  isGood := isGoodUpTo_nil 2

/-- There is no generator. -/
theorem isEmpty_criticalClass : IsEmpty floerData.CriticalClass :=
  ⟨fun x => Quot.inductionOn x fun c => notMem_criticalSet c.1 c.2⟩

/-- The homology is zero. -/
theorem subsingleton_homology : Subsingleton floerData.homology := by
  have := isEmpty_criticalClass
  exact (Submodule.Quotient.mk_surjective floerData.boundaries).subsingleton

/-- **A closed manifold with points, convex data and no generator:** the homology is zero, unlike
that of the manifold with no points. -/
theorem exists_floerData :
    Nonempty M ∧ CompactSpace M ∧ curve.Nonempty ∧
      ∃ a : FloerData (M := M) model (∅ : Set M) univ curve,
        (∀ i, Convex ℝ (a.atlas.domain i)) ∧ IsEmpty a.CriticalClass ∧ Subsingleton a.homology :=
  ⟨⟨chart (true, true) 0⟩, inferInstance,
    ⟨chart (true, false) 0, by simp [curve, chart, ballVal, sgn]⟩, floerData,
    fun _ => convex_univ, isEmpty_criticalClass, subsingleton_homology⟩

end GaugeAnalysis.WebProductSphere

end
