/-
Convex open regions of hyperbolic 3-space as metric spaces.
-/
import Canon.Hyperbolic.ConeVolume
import Canon.Lemmas.Hyperbolic.Detour
import Canon.Lemmas.Hyperbolic.IncompleteBall
import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp

/-!
# Convex regions of hyperbolic 3-space

In a metric space that is isometric to a convex open region of hyperbolic 3-space every point is the
centre of a ball isometric to a ball of hyperbolic 3-space, and the distance of two points is the
infimum of the lengths of the paths between them.

## Main results

* `Hyperbolic.isConeManifold_of_isometry`, `Hyperbolic.metricVolume_eq_volume_range`.
* `Hyperbolic.edist_eq_iInf_of_segments`.
* `Hyperbolic.edist_eq_iInf_of_range_eq_ball`, `Hyperbolic.edist_eq_iInf_of_surjective`.
-/

open Set Metric HypConvex unitInterval
open scoped NNReal

noncomputable section

namespace Hyperbolic

variable {Y : Type*} [MetricSpace Y] {f : Y → UpperHalfSpace}

/-- A metric space isometric to an open region of hyperbolic 3-space is locally isometric to
it. -/
theorem isConeManifold_of_isometry (hf : Isometry f) (ho : IsOpen (range f)) (α : Y → ℝ) :
    IsConeManifold Y ∅ α := by
  refine ⟨fun y _ => ?_, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 ho (f y) ⟨y, rfl⟩
  refine ⟨ε, hε, f, fun a _ b _ => hf.dist_eq a b, Subset.antisymm ?_ fun p hp => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rwa [mem_ball, hf.dist_eq]
  · obtain ⟨a, rfl⟩ := h hp
    exact ⟨a, by rwa [mem_ball, hf.dist_eq] at hp, rfl⟩

/-- A metric space isometric to a region of hyperbolic 3-space has the volume of the region. -/
theorem metricVolume_eq_volume_range (hf : Isometry f) :
    deformedVolume.metricVolume Y = MeasureTheory.volume (range f) :=
  (hausdorffVolume_eq_of_isometryEquiv (hf.isometryEquivOnRange) 3).trans
    (UpperHalfSpace.hausdorffVolume_three_subtype _)

/-- A segment in the region gives a path whose length is the distance of its ends. -/
theorem exists_path_of_isSegment (hf : Isometry f) {x y : Y} {c : ℝ → UpperHalfSpace}
    (hc : IsSegment c (f x) (f y)) (hr : MapsTo c (Icc 0 1) (range f)) :
    ∃ γ : Path x y, eVariationOn γ univ ≤ edist x y := by
  have : Nonempty Y := ⟨x⟩
  have hr' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y, f y = c t := fun t ht => hr ht
  choose! g hg using hr'
  have hlip : LipschitzOnWith (nndist x y) g (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [← hf.dist_eq, hg s hs, hg t ht, hc.dist_eq s hs t ht, hf.dist_eq, coe_nndist, mul_comm,
        Real.dist_eq]
  have h0 : g 0 = x := hf.injective (by rw [hg 0 ⟨le_rfl, zero_le_one⟩, hc.zero])
  have h1 : g 1 = y := hf.injective (by rw [hg 1 ⟨zero_le_one, le_rfl⟩, hc.one])
  refine ⟨⟨⟨fun t => g t, hlip.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩,
    by simp [h0], by simp [h1]⟩, ?_⟩
  have hcoe : eVariationOn (fun t : I => (t : ℝ)) univ = 1 := by
    have h := (Subtype.mono_coe (· ∈ Icc (0 : ℝ) 1)).monotoneOn univ |>.eVariationOn_eq
      (mem_univ (0 : I)) (mem_univ (1 : I))
    rw [show (univ : Set I) ∩ Icc 0 1 = univ from
      inter_eq_left.2 fun t _ => ⟨unitInterval.nonneg', unitInterval.le_one'⟩] at h
    rw [h]
    simp
  have h := hlip.comp_eVariationOn_le (g := fun t : I => (t : ℝ)) (s := univ) fun t _ => t.2
  rwa [hcoe, mul_one, ← edist_nndist] at h

/-- In a convex region the distance is the infimum of the lengths of paths. -/
theorem edist_eq_iInf_of_segments (hf : Isometry f)
    (h : ∀ x y, ∃ c, IsSegment c (f x) (f y) ∧ MapsTo c (Icc 0 1) (range f)) (x y : Y) :
    edist x y = ⨅ γ : Path x y, eVariationOn γ univ := by
  obtain ⟨c, hc, hr⟩ := h x y
  obtain ⟨γ, hγ⟩ := exists_path_of_isSegment hf hc hr
  exact le_antisymm (le_iInf fun γ => by simpa using γ.edist_add_edist_le_eVariationOn 0)
    (iInf_le_of_le γ hγ)

/-- In a metric space isometric to a ball of hyperbolic 3-space the distance is the infimum of the
lengths of paths. -/
theorem edist_eq_iInf_of_range_eq_ball (hf : Isometry f) {p : UpperHalfSpace} {r : ℝ}
    (hr : range f = ball p r) (x y : Y) :
    edist x y = ⨅ γ : Path x y, eVariationOn γ univ := by
  have hp : 0 < r := nonempty_ball.1 ⟨f x, hr ▸ mem_range_self x⟩
  exact edist_eq_iInf_of_segments hf (fun x y => hr ▸ (UpperHalfSpace.isHypBall p hp).segment _
    (hr ▸ mem_range_self x) _ (hr ▸ mem_range_self y)) x y

/-- In a metric space isometric to hyperbolic 3-space the distance is the infimum of the lengths of
paths. -/
theorem edist_eq_iInf_of_surjective (hf : Isometry f) (hs : Function.Surjective f) (x y : Y) :
    edist x y = ⨅ γ : Path x y, eVariationOn γ univ := by
  refine edist_eq_iInf_of_segments hf (fun x y => ?_) x y
  obtain ⟨c, hc, -⟩ := (UpperHalfSpace.isHypBall (f x) (r := dist (f x) (f y) + 1)
    (by positivity)).segment _ (mem_ball_self (by positivity)) (f y)
    (by rw [mem_ball, dist_comm]; linarith)
  exact ⟨c, hc, fun t _ => hs (c t)⟩

end Hyperbolic

end
