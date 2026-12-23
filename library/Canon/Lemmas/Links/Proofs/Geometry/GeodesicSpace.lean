import Canon.Lemmas.Geometry.CATZero.Midpoint
import Canon.Published.Geometry.GeodesicSpace
import Canon.Published2.Metric.Geodesic

/-!
# Geodesic spaces and local geodesics, in two parametrisations

In a geodesic space, `Published.Geometry.IsGeodesicSpace`, two points are joined by a curve that
preserves distances; `Metric.HasGeodesics` asks for a curve on the unit interval whose constant
speed is the distance of the points. The conditions are the same for metric spaces. They differ only
where distinct points have distance zero: there the second condition can hold and the first cannot.

The local geodesics `Metric.IsLocalGeodesicOn` of a speed that is not negative are the official
ones, `Published2.Metric.IsLocalGeodesicWith`. There are none of negative speed but on a discrete
set.

## Main results

* `Published.Links.GeodesicSpace.isGeodesicSpace_iff`: geodesic metric spaces.
* `Published.Links.GeodesicSpace.isGeodesicSpace_iff_and`: geodesic pseudometric spaces.
* `Published.Links.GeodesicSpace.hasGeodesics_and_not_isGeodesicSpace`: two points at distance zero.
* `Published.Links.GeodesicSpace.isLocalGeodesicOn_iff`: local geodesics.
* `Published.Links.GeodesicSpace.isLocalGeodesicOn_iff_of_neg`: negative speeds.
-/

namespace Published.Links.GeodesicSpace

open Set Published.Geometry

/-- A pseudometric space is geodesic, in the sense of `Published.Geometry.IsGeodesicSpace`, exactly
when it has the geodesics of `Metric.HasGeodesics` and distinct points have positive distance. -/
theorem isGeodesicSpace_iff_and {X : Type*} [PseudoMetricSpace X] :
    IsGeodesicSpace X ↔ Metric.HasGeodesics X ∧ ∀ x y : X, dist x y = 0 → x = y := by
  constructor
  · intro h
    have key : ∀ {γ : ℝ → X} {L : ℝ} {x y : X}, EMetric.IsGeodesic γ L x y → ∀ s ∈ Icc 0 L,
        ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t| := fun hγ s hs t ht => by
      rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _), ← edist_dist]
      exact hγ.2.2.2 s hs t ht
    have len : ∀ {γ : ℝ → X} {L : ℝ} {x y : X}, EMetric.IsGeodesic γ L x y → dist x y = L :=
      fun {γ L x y} hγ => by
        rw [← hγ.2.1, ← hγ.2.2.1, key hγ 0 (left_mem_Icc.2 hγ.1) L (right_mem_Icc.2 hγ.1), zero_sub,
          abs_neg, abs_of_nonneg hγ.1]
    refine ⟨fun x y => ?_, fun x y hxy => ?_⟩
    · obtain ⟨γ, L, hγ⟩ := h x y
      have hmem : ∀ r ∈ Icc (0 : ℝ) 1, r * L ∈ Icc 0 L := fun r hr =>
        ⟨mul_nonneg hr.1 hγ.1, mul_le_of_le_one_left hγ.1 hr.2⟩
      refine ⟨fun t => γ (t * L), by simpa using hγ.2.1, by simpa using hγ.2.2.1,
        fun u hu w hw => ?_⟩
      rw [key hγ _ (hmem u hu) _ (hmem w hw), len hγ, ← sub_mul, abs_mul, abs_of_nonneg hγ.1,
        mul_comm]
    · obtain ⟨γ, L, hγ⟩ := h x y
      have h0 : L = 0 := (len hγ).symm.trans hxy
      rw [← hγ.2.1, ← hγ.2.2.1, h0]
  · rintro ⟨h, hX⟩ x y
    obtain ⟨c, h0, h1, hc⟩ := h x y
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hD | hD
    · obtain rfl : x = y := hX x y hD.symm
      refine ⟨fun _ => x, 0, le_rfl, rfl, rfl, fun s hs t ht => ?_⟩
      rw [Icc_self, mem_singleton_iff] at hs ht
      simp [hs, ht]
    · have hmem : ∀ r ∈ Icc (0 : ℝ) (dist x y), r / dist x y ∈ Icc (0 : ℝ) 1 := fun r hr =>
        ⟨div_nonneg hr.1 hD.le, (div_le_one hD).2 hr.2⟩
      refine ⟨fun t => c (t / dist x y), dist x y, hD.le, by simpa using h0,
        by simpa [div_self hD.ne'] using h1, fun s hs t ht => ?_⟩
      rw [edist_dist, hc _ (hmem s hs) _ (hmem t ht), ← sub_div, abs_div, abs_of_pos hD,
        mul_div_cancel₀ _ hD.ne']

/-- **Geodesic metric spaces.** For a metric space the conditions
`Published.Geometry.IsGeodesicSpace` and `Metric.HasGeodesics` are equivalent. -/
theorem isGeodesicSpace_iff {X : Type*} [MetricSpace X] :
    IsGeodesicSpace X ↔ Metric.HasGeodesics X :=
  isGeodesicSpace_iff_and.trans (and_iff_left fun _ _ => dist_eq_zero.1)

/-- The space of two points at distance zero: it has the geodesics of `Metric.HasGeodesics`, but it
is no geodesic space in the sense of `Published.Geometry.IsGeodesicSpace`. -/
theorem hasGeodesics_and_not_isGeodesicSpace :
    letI : PseudoMetricSpace Bool := .induced (fun _ => (0 : ℝ)) inferInstance
    Metric.HasGeodesics Bool ∧ ¬ IsGeodesicSpace Bool := by
  let _ : PseudoMetricSpace Bool := .induced (fun _ => (0 : ℝ)) inferInstance
  have h0 : ∀ x y : Bool, dist x y = 0 := fun _ _ => dist_self (0 : ℝ)
  refine ⟨fun x y => ⟨fun t => if t = 0 then x else y, by simp, by simp, fun u _ w _ => by
    simp [h0]⟩, fun h => ?_⟩
  exact Bool.false_ne_true ((isGeodesicSpace_iff_and.1 h).2 _ _ (h0 false true))

/-- **Local geodesics.** A curve is a local geodesic of speed `v` on a set of times in the sense of
`Metric.IsLocalGeodesicOn` exactly when its restriction to the set is an official one. -/
theorem isLocalGeodesicOn_iff {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (v : NNReal)
    (s : Set ℝ) : Metric.IsLocalGeodesicOn γ v s ↔
      Published2.Metric.IsLocalGeodesicWith v (s.domRestrict γ) := by
  constructor
  · rintro h ⟨t, ht⟩
    obtain ⟨δ, hδ, h⟩ := h t ht
    exact ⟨_, Metric.ball_mem_nhds _ hδ, fun a ha b hb => h a ⟨a.2, ha⟩ b ⟨b.2, hb⟩⟩
  · intro h t ht
    obtain ⟨U, hU, h⟩ := h ⟨t, ht⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨δ, hδ, fun a ha b hb => h ⟨a, ha.1⟩ (hball ha.2) ⟨b, hb.1⟩ (hball hb.2)⟩

/-- A curve is a local geodesic of negative speed only on a discrete set of times. -/
theorem isLocalGeodesicOn_iff_of_neg {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {v : ℝ}
    (hv : v < 0) (s : Set ℝ) : Metric.IsLocalGeodesicOn γ v s ↔ DiscreteTopology s := by
  simp only [discreteTopology_iff_isOpen_singleton, Metric.isOpen_singleton_iff, Subtype.forall]
  refine forall₂_congr fun t ht => exists_congr fun δ => and_congr_right fun hδ =>
    ⟨fun h a ha hat => ?_, fun h a ha b hb => ?_⟩
  · have h1 := h a ⟨ha, hat⟩ t ⟨ht, Metric.mem_ball_self hδ⟩
    refine Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))))
    nlinarith [dist_nonneg (x := γ a) (y := γ t)]
  · have h1 : a = t := congrArg Subtype.val (h a ha.1 ha.2)
    have h2 : b = t := congrArg Subtype.val (h b hb.1 hb.2)
    rw [h1, h2, dist_self, sub_self, abs_zero, mul_zero]

end Published.Links.GeodesicSpace
