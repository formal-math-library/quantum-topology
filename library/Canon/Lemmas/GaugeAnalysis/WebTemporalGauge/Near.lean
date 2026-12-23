/-
A temporal frame is near its limit at some time.
-/
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Limit

/-!
# A temporal frame near its limit

Over a compact space a frame that tends to a limit at an end is within any distance of it at all
regular points at one time: the distance does not depend on the chart, so finitely many compact
pieces of charts decide.

## Main results

* `GaugeAnalysis.WebTemporalGauge.HasEndLimit.exists_near`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel SmoothDecay
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P P' : BifoldBundle A} {Q : BifoldBundle (atlas A)}
  {K : FrameZeroForm (atlas A)} {ε : FrameZeroForm A} {e : Bool}

/-- Rotations keep the norm of a product. -/
theorem norm_eq_of_rotations {a b s s' : End3} (hs : IsRotation s) (hs' : IsRotation s')
    (h : s' * a = b * s) : ‖a‖ ≤ ‖b‖ := by
  have e : a = star s' * (b * s) := by rw [← h, ← mul_assoc, hs'.1, one_mul]
  have h1 : ‖star s'‖ ≤ 1 := (norm_star s').trans_le (norm_le_one_of_isRotation hs')
  have h2 : ‖b * s‖ ≤ ‖b‖ * 1 := (norm_mul_le b s).trans
    (mul_le_mul_of_nonneg_left (norm_le_one_of_isRotation hs) (norm_nonneg b))
  calc ‖a‖ = ‖star s' * (b * s)‖ := by rw [← e]
    _ ≤ ‖star s'‖ * ‖b * s‖ := norm_mul_le _ _
    _ ≤ 1 * (‖b‖ * 1) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = ‖b‖ := by ring

/-- A bifold over a compact space is covered by finitely many compact pieces of charts. -/
theorem exists_finite_pieces [CompactSpace M] (A : BifoldAtlas 3 I M S) :
    ∃ F : Set (A.Index × Set (Coord 3)), F.Finite ∧ (∀ p ∈ F, IsCompact p.2 ∧ p.2 ⊆ A.domain p.1) ∧
      ∀ m, ∃ p ∈ F, ∃ x ∈ p.2, A.chart p.1 x = m := by
  choose i x hx hm using A.exists_chart
  choose N hN hxN hNd using fun m => exists_compact_subset (A.isOpen_domain (i m)) (hx m)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun m => A.chart (i m) '' interior (N m))
    (fun m => A.isOpen_image _ _ isOpen_interior (interior_subset.trans (hNd m)))
    fun m _ => mem_iUnion.2 ⟨m, x m, hxN m, hm m⟩
  refine ⟨(fun m => (i m, N m)) '' s, s.finite_toSet.image _, ?_, fun m => ?_⟩
  · rintro _ ⟨m, -, rfl⟩
    exact ⟨hN m, hNd m⟩
  · obtain ⟨m', hm', y, hy, e⟩ := mem_iUnion₂.1 (hs (mem_univ m))
    exact ⟨_, mem_image_of_mem _ hm', y, interior_subset hy, e⟩

/-- **Over a compact space a frame is near its limit at some time.** -/
theorem HasEndLimit.exists_near [CompactSpace M] (hlim : HasEndLimit e K ε)
    (hK : (bundle P).IsBundleIso Q K)
    (hQ : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      ∀ t ∈ window (some e), Q.transition (some e, i) (some e, j) (joinTime t x) (joinTime t y) =
        P'.transition i j x y) (hε : P.IsBundleIso P' ε) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ window (some e), ∀ i x, A.IsRegularPoint i x →
      ‖K (some e, i) (joinTime t x) - ε i x‖ < r := by
  obtain ⟨F, hF, hFc, hcov⟩ := exists_finite_pieces A
  obtain ⟨δ, hδ, hd⟩ := hlim
  have hev : ∀ p ∈ F, ∀ᶠ t in endFilter e, ∀ x ∈ p.2,
      ‖K (some e, p.1) (joinTime t x) - ε p.1 x‖ < r := fun p hp => by
    obtain ⟨c, hc⟩ := hd p.1 p.2 (hFc p hp).2 (hFc p hp).1 0
    filter_upwards [eventually_mem_farTimes e,
      (tendsto_exp_endFilter hδ c e).eventually (gt_mem_nhds hr)] with t ht ht' x hx
    exact lt_of_le_of_lt (by simpa using hc t ht x hx) ht'
  obtain ⟨t, ht, hn⟩ := ((eventually_mem_farTimes e).and (hF.eventually_all.2 hev)).exists
  refine ⟨t, farTimes_subset e ht, fun i x hx => ?_⟩
  obtain ⟨⟨j, N⟩, hp, y, hy, hxy⟩ := hcov (A.chart i x)
  have hyd : y ∈ A.domain j := (hFc _ hp).2 hy
  have hyr : A.IsRegularPoint j y := ⟨hyd, not_not.1 fun h => (A.chart_mem_iff i x hx.1).1
    (hxy ▸ (A.chart_mem_iff j y hyd).2 h) hx.2⟩
  have htw := farTimes_subset e ht
  have h1 := hK.2.2 (some e, i) (some e, j) (joinTime t x) (joinTime t y)
    (isRegularPoint_join htw hx) (isRegularPoint_join htw hyr) (Prod.ext rfl (by
      change A.chart i (spaceProj (joinTime t x)) = A.chart j (spaceProj (joinTime t y))
      rw [spaceProj_joinTime, spaceProj_joinTime, hxy]))
  have h1' : P'.transition i j x y * K (some e, i) (joinTime t x) =
      K (some e, j) (joinTime t y) * P.transition i j x y := by
    rw [← hQ i j x y hx hyr hxy.symm t htw]
    refine h1.trans ?_
    change _ * P.transition i j (spaceProj (joinTime t x)) (spaceProj (joinTime t y)) = _
    rw [spaceProj_joinTime, spaceProj_joinTime]
  refine lt_of_le_of_lt (norm_eq_of_rotations (P.isRotation i j x y hx hyr hxy.symm)
    (P'.isRotation i j x y hx hyr hxy.symm) ?_) (hn _ hp y hy)
  rw [mul_sub, sub_mul, h1', hε.2.2 i j x y hx hyr hxy.symm]

end GaugeAnalysis.WebTemporalGauge

end
