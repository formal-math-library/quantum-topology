/-
Continuous sections over orbifolds are near to smooth ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BoundedMean

/-!
# Smooth sections near continuous ones

Over a compact part of an orbifold each continuous section of a bundle is near to smooth sections.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_sub_le`
-/

open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : X → V}

/-- Near a point a continuous section is near to one which is constant in a gauge. -/
private theorem exists_near {x : X} (hf : F.IsContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W Z : Set (Cover I X)) (a : Finset (Move I X)) (s : Cover I X → V) (C : ℝ), lift x ∈ W ∧
      IsUniformized W a ∧ IsCompact Z ∧ W ⊆ Z ∧ ∀ u ∈ W, (F.cover.IsSmoothAt s u ∧ ‖s u‖ ≤ C ∧
        ∀ i, ‖F.cover.deriv i s u‖ ≤ C) ∧ (u ∈ regular → ‖s u - f (proj u)‖ ≤ ε) := by
  have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  set k := T.cover.index (lift x)
  set c := F.cover.read k (f ∘ proj) (lift x)
  obtain ⟨Z, hxZ, hZO, hZ⟩ := local_compact_nhds (inter_mem
    ((T.cover.isOpen_source k).mem_nhds (T.cover.mem_source_index (lift x)))
    (eventually_nhdsWithin_iff.1 (hf.eventually (Metric.ball_mem_nhds c hε))))
  obtain ⟨W, a, hxW, hWZ, hW⟩ := exists_isUniformized_subset hxZ
  have hs (u) (hu : u ∈ Z) : F.cover.IsSmoothAt (fun u => (F.cover.turn k u).symm c) u :=
    (InstantonKnot.MetricBundle.isSmoothAt_iff (hZO hu).1).2 ((contMDiffAt_const
      (c := c)).congr_of_eventuallyEq (.of_forall fun _ => (F.cover.turn k _).apply_symm_apply c))
  obtain ⟨C, hC⟩ := hZ.exists_bound_of_continuousOn fun u hu =>
    (hs u hu).gradient.continuousAt_norm.continuousWithinAt
  refine ⟨W, Z, a, _, max ‖c‖ C, hxW, hW, hZ, hWZ, fun u hu => ⟨⟨hs u (hWZ hu), ?_, fun i => ?_⟩,
    fun hr => ?_⟩⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact le_max_left _ _
  · exact (PiLp.norm_apply_le (F.cover.gradient _ u) i).trans
      ((le_abs_self _).trans ((hC u (hWZ hu)).trans (le_max_right _ _)))
  · have h1 := (hZO (hWZ hu)).2 hr
    rw [← (F.cover.turn k u).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    exact (mem_ball_iff_norm.1 h1).le

/-- **Continuous sections are near to smooth ones** over compact sets. -/
theorem MetricBundle.exists_isSmooth_sub_le [I.Boundaryless] [T2Space X] {K : Set X}
    (hK : IsCompact K) (hf : ∀ x ∈ K, F.IsContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F.IsSmooth g ∧
      ∀ u ∈ (regular : Set (Cover I X)), proj u ∈ K → ‖g (proj u) - f (proj u)‖ ≤ ε := by
  choose W Z a s C hxW hW hZ hWZ hs using fun x : K => exists_near (hf x x.2) hε
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => proj '' W ⟨x, hx⟩) fun x hx =>
    (isOpenMap_proj _ (hW ⟨x, hx⟩).isOpen).mem_nhds ⟨lift x, hxW ⟨x, hx⟩, proj_lift x⟩
  obtain ⟨ρ, hρ, hsub⟩ := exists_smoothPartition I hK.isClosed (fun x : t => proj '' W x)
    (fun x => isOpenMap_proj _ (hW x).isOpen)
    (ht.trans (iUnion_subtype (· ∈ t) fun x => proj '' W x).ge)
  have hc (x : t) : HasCompactSupport (ρ x) := ((hZ x).image continuous_proj).of_isClosed_subset
    (isClosed_tsupport _) ((hsub x).trans (image_mono (hWZ x)))
  obtain ⟨D, hD⟩ := Finite.exists_le fun x : t => C x
  obtain ⟨B, hB⟩ := T.exists_isSmooth_near V (fun x : t => hW x) hρ hc hsub (fun x => ρ.nonneg x) D
  obtain ⟨g, hg, hgB⟩ := hB F (fun x => s x) fun x u hu => by
    obtain ⟨h1, h2, h3⟩ := (hs x u hu).1
    exact ⟨h1, h2.trans (hD x), fun i => (h3 i).trans (hD x)⟩
  refine ⟨g, hg, fun u hu hux => (hgB u hu).2.2 ?_ _ _ fun x w hw hwu => ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hux
  · rw [← hwu]
    refine (hs x w hw).2 ?_
    rwa [← lift_mem_regular_iff, hwu, lift_mem_regular_iff]

end FurtherProofs.Orbifold
