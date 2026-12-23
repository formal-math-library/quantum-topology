/-
The two sides of the new points of a band sum.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSumRegion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.DetourMap

/-!
# The sides of a band sum

Of a system of bands the circles after a band sum are the other cores and the band sum.  Their new
points are the detour without its ends.  The region of the band sum lies on one side of each of
them and on one side of each point of the foot that has been removed.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.coreUnion`: the middle circles.
* `FloerTheory.BorderedUniqueness.Lower.slidUnion`: the circles after the band sum.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_outer_nhds`: the outer side of a new point.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

/-- The middle circles of the bands. -/
def coreUnion (G : n → ℝ × ℝ → S) : Set S :=
  ⋃ k, range fun u => G k (u, 0)

/-- The other middle circles and the band sum. -/
def slidUnion (G : n → ℝ × ℝ → S) (s j : n) (ψ : ℝ × ℝ → S) (u₀ w₀ ε η : ℝ) (g : ℝ → ℝ) : Set S :=
  (⋃ k, ⋃ _ : k ≠ s, range fun u => G k (u, 0)) ∪ bandSumSet G s j ψ u₀ w₀ ε η g

variable {G : n → ℝ × ℝ → S} {K B : Set S} {s j : n} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}
  {g : ℝ → ℝ} (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hg : IsStrandWidth g ε η) (hε : 0 < ε) (hεδ : ε < δ) (hη : 0 < η) (hηδ : η < δ)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points of the middle circles. -/
theorem core_mem (G : n → ℝ × ℝ → S) (k : n) (u : ℝ) : G k (u, 0) ∈ coreUnion G :=
  mem_iUnion_of_mem k (mem_range_self u)

include hG in
/-- The middle circles form a closed set. -/
theorem isClosed_coreUnion [T2Space S] [Finite n] : IsClosed (coreUnion G) := by
  refine isClosed_iUnion_of_finite fun k => ?_
  rw [← (show Periodic (fun u => G k (u, 0)) (2 * π) from fun u => (hG.isBand k).periodic u 0)
    |>.image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image
    ((hG.isBand k).contMDiff.continuous.comp (continuous_id.prodMk continuous_const))).isClosed

include hG hψ hg hεδ hη in
/-- The circles after the band sum form a closed set. -/
theorem isClosed_slidUnion [T2Space S] [Finite n] :
    IsClosed (slidUnion G s j ψ u₀ w₀ ε η g) := by
  have hc : ∀ k t, Continuous fun u => G k (u, t) := fun k t =>
    (hG.isBand k).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨U, -, hsub, hψc, -, -⟩ := exists_rect_open hψ
  have hstrand : ∀ σ : ℝ, |σ| = 1 → IsCompact ((fun y => ψ (σ * g y, y)) '' Icc 0 (1 - η)) :=
    fun σ hσ => isCompact_Icc.image_of_continuousOn (hψc.comp
      ((continuousOn_const.mul hg.continuousOn).prodMk continuousOn_id) fun y hy => hsub
        ⟨abs_le.1 (by
          rw [abs_mul, hσ, one_mul, abs_of_pos (hg.bound y hy).1]
          linarith [(hg.bound y hy).2]),
        hy.1, le_trans hy.2 (by linarith)⟩)
  refine IsClosed.union ?_ (IsCompact.isClosed (IsCompact.union ?_ (IsCompact.union ?_ ?_)))
  · refine isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => ?_
    rw [← (show Periodic (fun u => G k (u, 0)) (2 * π) from fun u => (hG.isBand k).periodic u 0)
      |>.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image (hc k 0)).isClosed
  · exact (isCompact_Icc.image (hc s 0)).union (isCompact_Icc.image (hc j η))
  · simpa using hstrand 1 (by simp)
  · simpa using hstrand (-1) (by simp)

include hG hψ hη hηδ in
/-- A point on the copy in the rectangle between the two strands is on no middle circle. -/
theorem copy_notMem_coreUnion (u : ℝ) : G j (u, η) ∉ coreUnion G := fun h => by
  obtain ⟨k, v, hv⟩ := mem_iUnion.1 h
  exact detourSpace_notMem_core hG hψ hη hηδ (Or.inr ⟨u, rfl⟩) k v hv.symm

include hG hψ hε hεδ hη hηδ in
/-- **The new points** are those of the detour over the inner foot. -/
theorem slidUnion_diff_coreUnion (hgs : ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y)) :
    slidUnion G s j ψ u₀ w₀ ε η g \ coreUnion G = detour G j ψ w₀ ε η '' Ioo (-ε) ε := by
  have him := image_detour hG hψ hε hεδ hη hηδ hgs
  apply Subset.antisymm
  · rintro p ⟨(h | (h | h) | h), hp⟩
    · obtain ⟨k, h⟩ := mem_iUnion.1 h
      obtain ⟨-, h⟩ := mem_iUnion.1 h
      exact absurd (mem_iUnion.2 ⟨k, h⟩) hp
    · obtain ⟨u, -, rfl⟩ := h
      exact absurd (core_mem G s u) hp
    all_goals
      obtain ⟨x, hx, rfl⟩ : p ∈ detour G j ψ w₀ ε η '' Icc (-ε) ε := by
        rw [him]
        first | exact Or.inl h | exact Or.inr h
      refine ⟨x, abs_lt.1 (not_le.1 fun h' => hp ?_), rfl⟩
      rw [detour_eq_foot hψ hε hεδ (le_trans (abs_le.2 hx) hεδ.le) h']
      exact core_mem G s _
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Or.inr ?_, fun h => ?_⟩
    · rcases him.subset ⟨x, Ioo_subset_Icc_self hx, rfl⟩ with h | h
      exacts [Or.inl (Or.inr h), Or.inr h]
    · obtain ⟨k, v, hv⟩ := mem_iUnion.1 h
      exact detourSpace_notMem_core hG hψ hη hηδ (detour_mem hψ hε hεδ hηδ hx) k v hv.symm

include hG hψ hε hεδ hη hηδ in
/-- The new points form a connected set. -/
theorem isPreconnected_slidUnion_diff (hgs : ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y)) :
    IsPreconnected (slidUnion G s j ψ u₀ w₀ ε η g \ coreUnion G) := by
  rw [slidUnion_diff_coreUnion hG hψ hε hεδ hη hηδ hgs]
  refine isPreconnected_Ioo.image _ fun x hx => ?_
  refine (ContinuousAt.comp ?_ (contDiff_detourShift ε).continuous.continuousAt).continuousWithinAt
  exact (regular_detourPath hG hψ hε hεδ hη hηδ
    (detourShift_mem hψ hε hεδ ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1.continuousAt

include hG hψ hε hεδ in
/-- The map keeps the other middle circles. -/
theorem image_detourMap_other {k : n} (hk : k ≠ s) :
    detourMap G s j ψ u₀ w₀ δ ε η '' (range fun u => G k (u, 0)) = range fun u => G k (u, 0) := by
  refine (EqOn.image_eq ?_).trans (image_id _)
  rintro _ ⟨u, rfl⟩
  refine detourMap_of_notMem hG hψ hε hεδ ?_
  rintro ⟨x, -, he⟩
  exact hk (hG.eq_of_apply_eq s k _ _ (by norm_num) (by norm_num) he).symm

include hG hψ hε hεδ hη hηδ in
/-- The map carries the middle circle of `s` to the band sum. -/
theorem image_detourMap_slid (hgs : ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y)) :
    detourMap G s j ψ u₀ w₀ δ ε η '' (range fun u => G s (u, 0)) =
      bandSumSet G s j ψ u₀ w₀ ε η g := by
  have hper : Periodic (fun u => G s (u, 0)) (2 * π) := fun u => (hG.isBand s).periodic u 0
  have hfoot : ∀ x ∈ Icc (-ε) ε, detourMap G s j ψ u₀ w₀ δ ε η (G s (u₀ + x, 0)) =
      detour G j ψ w₀ ε η x := fun x hx =>
    detourMap_foot hG hψ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hkeep : ∀ u ∈ Icc (u₀ + ε) (u₀ + 2 * π - ε),
      detourMap G s j ψ u₀ w₀ δ ε η (G s (u, 0)) = G s (u, 0) := fun u hu =>
    detourMap_of_notMem hG hψ hε hεδ fun ⟨x, hx, he⟩ => by
      have h := congrArg Prod.fst ((hG.isBand s).eq_of_abs_lt (p := (u₀ + x, 0)) (q := (u, 0))
        (by norm_num) (by norm_num) he
        (abs_lt.2 ⟨by linarith [hu.2, hx.1], by linarith [hu.1, hx.2, Real.pi_pos]⟩))
      simp only at h
      linarith [hu.1, hx.2]
  rw [bandSumSet, union_assoc, ← image_detour hG hψ hε hεδ hη hηδ hgs]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨v, hv, he⟩ := hper.exists_mem_Ico Real.two_pi_pos u (u₀ - ε)
    simp only at he ⊢
    rw [he]
    rcases le_or_gt v (u₀ + ε) with h | h
    · refine Or.inr ⟨v - u₀, ⟨by linarith [hv.1], by linarith⟩, ?_⟩
      rw [← hfoot _ ⟨by linarith [hv.1], by linarith⟩, add_sub_cancel]
    · exact Or.inl ⟨v, ⟨h.le, by linarith [hv.2]⟩,
        (hkeep v ⟨h.le, by linarith [hv.2]⟩).symm⟩
  · rintro _ (⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨_, mem_range_self u, hkeep u hu⟩
    · exact ⟨_, mem_range_self (u₀ + x), hfoot x hx⟩

include hG hψ hε hεδ hη hηδ in
/-- The map carries the middle circles to the circles after the band sum. -/
theorem image_detourMap_coreUnion (hgs : ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y)) :
    detourMap G s j ψ u₀ w₀ δ ε η '' coreUnion G = slidUnion G s j ψ u₀ w₀ ε η g := by
  rw [coreUnion, image_iUnion]
  apply Subset.antisymm
  · refine iUnion_subset fun k => ?_
    by_cases hk : k = s
    · rw [hk, image_detourMap_slid hG hψ hε hεδ hη hηδ hgs]
      exact subset_union_right
    · rw [image_detourMap_other hG hψ hε hεδ hk]
      exact (subset_iUnion₂ (s := fun k (_ : k ≠ s) => range fun u => G k (u, 0)) k hk).trans
        subset_union_left
  · refine union_subset (iUnion₂_subset fun k hk => ?_) ?_
    · exact (image_detourMap_other hG hψ hε hεδ hk).ge.trans (subset_iUnion_of_subset k le_rfl)
    · exact (image_detourMap_slid hG hψ hε hεδ hη hηδ hgs).ge.trans
        (subset_iUnion_of_subset s le_rfl)

include hG hψ hg hεδ hη hηδ in
/-- The region avoids the middle circles and the circles after the band sum. -/
theorem disjoint_region_slidUnion :
    Disjoint (bandSumRegion G j ψ g η) (coreUnion G ∪ slidUnion G s j ψ u₀ w₀ ε η g) := by
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  have hη1 : |η| < 1 := abs_lt.2 ⟨by linarith [hψ.pos], by linarith⟩
  -- a point of the band up to the copy is not on the copy, nor on a strand, nor on a middle circle
  have hband : ∀ w t, 0 < t → t < η →
      G j (w, t) ∉ coreUnion G ∪ slidUnion G s j ψ u₀ w₀ ε η g := by
    intro w t h0 h1
    have ht : |t| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hcore : ∀ k v, G j (w, t) ≠ G k (v, 0) := fun k v he => by
      obtain rfl := hG.eq_of_apply_eq _ _ _ _ ht (by norm_num) he
      exact h0.ne' ((hG.isBand j).injective _ _ ht (by norm_num) he).1
    have hstrand : ∀ y ∈ Icc 0 (1 - η), ∀ X, |X| ≤ δ → ψ (X, y) ≠ G j (w, t) := by
      intro y hy X hX he
      rcases rect_eq_band hG hψ hX ⟨hy.1, by linarith [hy.2]⟩
        (abs_le.2 ⟨by linarith [hψ.pos], by linarith⟩) he with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact hψ.ne h.symm
      · simp only at h
        linarith [hy.2]
    rintro (h | h | (⟨v, -, h⟩ | ⟨v, -, h⟩) | (⟨y, hy, h⟩ | ⟨y, hy, h⟩))
    · obtain ⟨k, v, hv⟩ := mem_iUnion.1 h
      exact hcore k v hv.symm
    · simp only [mem_iUnion] at h
      obtain ⟨k, -, v, hv⟩ := h
      exact hcore k v hv.symm
    · exact hcore s v h.symm
    · exact h1.ne ((hG.isBand j).injective (v, η) (w, t) hη1 ht h).1.symm
    all_goals refine hstrand y hy _ ?_ h
    · rw [abs_of_pos (hg.bound y hy).1]; linarith [(hg.bound y hy).2]
    · rw [abs_neg, abs_of_pos (hg.bound y hy).1]; linarith [(hg.bound y hy).2]
  refine disjoint_left.2 ?_
  rintro _ (⟨⟨X, Y⟩, hp, rfl⟩ | ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩)
  swap
  · exact hband w t ht.1 ht.2
  obtain ⟨⟨hX1, hX2⟩, hY⟩ := stripBetween_subset hψ hg hεδ hηδ hp
  have hXδ : |X| ≤ δ := abs_le.2 ⟨hX1.le, hX2.le⟩
  rcases lt_or_ge (1 - η) Y with hYη | hYη
  · have h := hψ.apply_end X (1 - Y) hXδ (abs_le.2 ⟨by linarith [hY.2, hψ.pos], by linarith⟩)
    rw [sub_sub_cancel] at h
    rw [h]
    exact hband _ _ (by linarith [hY.2]) (by linarith)
  have hcore : ∀ k v, ψ (X, Y) ≠ G k (v, 0) := fun k v =>
    detourSpace_notMem_core hG hψ hη hηδ (Or.inl ⟨_, ⟨⟨hX1, hX2⟩, hY.1, hYη⟩, rfl⟩) k v
  have hstrand : ∀ y ∈ Icc 0 (1 - η), ∀ x, |x| = g y → ψ (x, y) ≠ ψ (X, Y) := by
    intro y hy x hx he
    have hxy := (rect_chart hψ).1 ⟨abs_le.1 (by linarith [(hg.bound y hy).2]),
      hy.1, by linarith [hy.2]⟩ ⟨abs_le.1 hXδ, Ioo_subset_Icc_self hY⟩ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    have := hp.2
    rw [clampWidth_of_mem hy, hx] at this
    exact lt_irrefl _ this
  rintro (h | h | (⟨v, -, h⟩ | ⟨v, hv, h⟩) | (⟨y, hy, h⟩ | ⟨y, hy, h⟩))
  · obtain ⟨k, v, hv⟩ := mem_iUnion.1 h
    exact hcore k v hv.symm
  · simp only [mem_iUnion] at h
    obtain ⟨k, -, v, hv⟩ := h
    exact hcore k v hv.symm
  · exact hcore s v h.symm
  · rcases rect_eq_band hG hψ hXδ (Ioo_subset_Icc_self hY)
      (by show |η| ≤ δ; rw [abs_of_pos hη]; exact hηδ.le) h.symm with ⟨hjs, -⟩ | ⟨-, -, i, hi⟩
    · exact hψ.ne hjs.symm
    · have hXε : |X| < ε := hp.2.trans_le (clampWidth_mem hψ hg hηδ _).2
      obtain ⟨h1, h2⟩ := abs_lt.1 hXε
      simp only at hi
      rcases le_or_gt i 0 with hi0 | hi0
      · rcases hi0.lt_or_eq with hi' | rfl
        · have : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hi'
          nlinarith [hv.2, Real.pi_pos]
        · simp only [Int.cast_zero, zero_mul] at hi
          linarith [hv.1]
      · have : (1 : ℝ) ≤ i := by exact_mod_cast hi0
        nlinarith [hv.1, Real.pi_pos]
  · exact hstrand y hy _ (abs_of_pos (hg.bound y hy).1) h
  · exact hstrand y hy _ (by rw [abs_neg]; exact abs_of_pos (hg.bound y hy).1) h

include hG hψ hg hεδ hη hηδ in
/-- The removed points of the foot are limits of the region. -/
theorem foot_subset_closure_region {x : ℝ} (hx : x ∈ Ioo (-ε) ε) :
    G s (u₀ + x, 0) ∈ closure (bandSumRegion G j ψ g η) := by
  have ht : Tendsto (fun t : ℝ => ((u₀ + x, t) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (u₀ + x, 0)) :=
    ((Continuous.prodMk_right (u₀ + x)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ((hG.isBand s).contMDiff.continuous.continuousAt.tendsto.comp ht) ?_
  filter_upwards [ht.eventually (eventually_mem_region_foot hG hψ hg hεδ hη hηδ hx),
    self_mem_nhdsWithin] with t h1 h2
  exact h1.2 h2

include hG hψ hg hε hεδ hη hηδ in
/-- A short segment across the foot joins the region to its outside off the new circles. -/
theorem exists_crossing_foot [T2Space S] [Finite n] {M : Set S} (hM : IsClosed M)
    (h0 : G s (u₀, 0) ∉ M) (hgs : G s (u₀, 0) ∉ slidUnion G s j ψ u₀ w₀ ε η g) :
    ∃ P : Set S, IsPreconnected P ∧ Disjoint P (M ∪ slidUnion G s j ψ u₀ w₀ ε η g) ∧
      (P ∩ bandSumRegion G j ψ g η).Nonempty ∧
      (P \ (bandSumRegion G j ψ g η ∪ coreUnion G)).Nonempty := by
  have hc : Continuous fun t : ℝ => G s (u₀, t) :=
    (hG.isBand s).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have ht : Tendsto (fun t : ℝ => ((u₀, t) : ℝ × ℝ)) (𝓝 0) (𝓝 (u₀ + 0, 0)) := by
    rw [add_zero]
    exact (Continuous.prodMk_right u₀).tendsto 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), G s (u₀, t) ∉ M ∪ slidUnion G s j ψ u₀ w₀ ε η g ∧
      (G s (u₀, t) ∈ bandSumRegion G j ψ g η ↔ 0 < t) ∧ |t| < 1 := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((hM.union (isClosed_slidUnion hG hψ hg hεδ hη)).isOpen_compl.mem_nhds
        (show G s (u₀, 0) ∉ _ from fun h => h.elim h0 hgs)),
      ht.eventually (eventually_mem_region_foot hG hψ hg hεδ hη hηδ
        (x := 0) ⟨by linarith, hε⟩),
      continuous_abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨(fun t => G s (u₀, t)) '' Metric.ball 0 r,
    (Real.ball_eq_Ioo (0 : ℝ) r ▸ isPreconnected_Ioo).image _ hc.continuousOn, ?_,
    ⟨_, ⟨r / 2, ?_, rfl⟩, ?_⟩, ⟨_, ⟨-(r / 2), ?_, rfl⟩, ?_⟩⟩
  · exact disjoint_left.2 fun _ ⟨t, ht, h⟩ => h ▸ (hball t ht).1
  · simp [abs_of_pos hr]; linarith
  · exact (hball (r / 2) (by simp [abs_of_pos hr]; linarith)).2.1.2 (by linarith)
  · simp [abs_of_pos hr]; linarith
  · have hmem : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by simp [abs_of_pos hr]; linarith
    rintro (h | h)
    · have := (hball _ hmem).2.1.1 h
      linarith
    · obtain ⟨k, v, hv⟩ := mem_iUnion.1 h
      have h1 : |((v, (0 : ℝ)) : ℝ × ℝ).2| < 1 := by norm_num
      obtain rfl := hG.eq_of_apply_eq _ _ _ _ h1 (hball _ hmem).2.2 hv
      have := ((hG.isBand k).injective (v, 0) (u₀, -(r / 2)) h1 (hball _ hmem).2.2 hv).1
      simp only at this
      linarith

include hG hψ hg hεδ hη hηδ in
/-- The outer side of a point of a strand, up to the upper end. -/
theorem exists_outer_nhds_strand [T2Space S] {M : Set S} (hM : IsClosed M) (hΓ : coreUnion G ⊆ M)
    {σ y₀ : ℝ} (hσ : |σ| = 1) (hy₀ : y₀ ∈ Ioc 0 (1 - η)) (hp : ψ (σ * g y₀, y₀) ∉ M) :
    ∃ U : Set S, IsOpen U ∧ ψ (σ * g y₀, y₀) ∈ U ∧ Disjoint U M ∧
      IsPreconnected (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) ∧
      ψ (σ * g y₀, y₀) ∈
        closure (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) := by
  obtain ⟨V, hV, hVsub, hψc, -, hψo⟩ := exists_rect_open hψ
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  have hη1 : |η| < 1 := abs_lt.2 ⟨by linarith [hψ.pos], by linarith⟩
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hw : ∀ Y, clampWidth g η Y ∈ Ioc 0 ε := clampWidth_mem hψ hg hηδ
  have hwc := continuous_clampWidth hψ hg hηδ
  have hw₀ : clampWidth g η y₀ = g y₀ := clampWidth_of_mem ⟨hy₀.1.le, hy₀.2⟩
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (σ * (clampWidth g η q.2 + q.1), q.2) with hΦdef
  have hΦc : Continuous Φ :=
    (continuous_const.mul ((hwc.comp continuous_snd).add continuous_fst)).prodMk continuous_snd
  have hΦ0 : Φ (0, y₀) = (σ * g y₀, y₀) := by simp only [hΦdef, add_zero, hw₀]
  have hV₀ : Φ (0, y₀) ∈ V := hΦ0 ▸ hVsub ⟨abs_le.1 (by
      rw [abs_mul, hσ, one_mul, abs_of_pos (hg.bound y₀ ⟨hy₀.1.le, hy₀.2⟩).1]
      linarith [(hg.bound y₀ ⟨hy₀.1.le, hy₀.2⟩).2]),
    hy₀.1.le, by linarith [hy₀.2]⟩
  have hψat : ContinuousAt ψ (Φ (0, y₀)) := hψc.continuousAt (hV.mem_nhds hV₀)
  have hp' : ψ (Φ (0, y₀)) ∉ M := by rw [hΦ0]; exact hp
  have hev : ∀ᶠ q in 𝓝 ((0, y₀) : ℝ × ℝ), ψ (Φ q) ∉ M ∧
      clampWidth g η q.2 + q.1 ∈ Ioo 0 δ ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [(hψat.comp hΦc.continuousAt).preimage_mem_nhds
        (hM.isOpen_compl.mem_nhds hp'),
      ((hwc.comp continuous_snd).add continuous_fst).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (0 : ℝ) < clampWidth g η ((0, y₀) : ℝ × ℝ).2 + ((0, y₀) : ℝ × ℝ).1 by
          simpa using (hw y₀).1) (show _ < δ by simpa using (hw y₀).2.trans_lt hεδ)),
      continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (show (0 : ℝ) <
        ((0, y₀) : ℝ × ℝ).2 from hy₀.1) (show _ < (1 : ℝ) by show y₀ < 1; linarith [hy₀.2]))]
      with q h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmem : ∀ q ∈ Metric.ball ((0, y₀) : ℝ × ℝ) r, Φ q ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ∧
      |(Φ q).1| = clampWidth g η q.2 + q.1 := fun q hq => by
    obtain ⟨-, h2, h3⟩ := hbox q hq
    have ha : |(Φ q).1| = clampWidth g η q.2 + q.1 := by
      show |σ * _| = _
      rw [abs_mul, hσ, one_mul]
      exact abs_of_pos h2.1
    exact ⟨⟨abs_le.1 (ha ▸ h2.2.le), Ioo_subset_Icc_self h3⟩, ha⟩
  have himg : Φ '' Metric.ball (0, y₀) r =
      (fun p : ℝ × ℝ => (σ * p.1 - clampWidth g η p.2, p.2)) ⁻¹'
      Metric.ball (0, y₀) r := by
    ext ⟨X, Y⟩
    constructor
    · rintro ⟨⟨a, b⟩, hq, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      show (σ * (σ * (clampWidth g η b + a)) - clampWidth g η b, b) ∈
        Metric.ball ((0, y₀) : ℝ × ℝ) r
      rwa [show σ * (σ * (clampWidth g η b + a)) - clampWidth g η b = a by
        rw [← mul_assoc, hσ2]; ring]
    · intro h
      refine ⟨_, h, Prod.ext ?_ rfl⟩
      show σ * (clampWidth g η Y + (σ * X - clampWidth g η Y)) = X
      rw [add_sub_cancel, ← mul_assoc, hσ2, one_mul]
  have hopen : IsOpen (Φ '' Metric.ball (0, y₀) r) := himg ▸ Metric.isOpen_ball.preimage
    (((continuous_const.mul continuous_fst).sub (hwc.comp continuous_snd)).prodMk continuous_snd)
  have hsub : Φ '' Metric.ball (0, y₀) r ⊆ V := by
    rintro _ ⟨q, hq, rfl⟩
    exact hVsub (hmem q hq).1
  set O : Set S := bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g
  -- outside are the points beyond the width, below the copy
  have hout : ψ '' (Φ '' Metric.ball (0, y₀) r) \ O =
      ψ '' (Φ '' (Metric.ball (0, y₀) r ∩ Ioi 0 ×ˢ Iio (1 - η))) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨_, ⟨⟨a, b⟩, hq, rfl⟩, rfl⟩, hO⟩
      obtain ⟨⟨hX, hY⟩, ha⟩ := hmem _ hq
      have hb : b ∈ Ioo (0 : ℝ) 1 := (hbox _ hq).2.2
      refine mem_image_of_mem _ (mem_image_of_mem _ ⟨hq, ?_⟩)
      by_contra hn
      refine hO ?_
      rcases lt_trichotomy a 0 with h | h | h
      · refine Or.inl (Or.inl (mem_image_of_mem _ ⟨hb, ?_⟩))
        show |(Φ (a, b)).1| < clampWidth g η b
        rw [ha]
        simp only
        linarith
      all_goals rcases lt_or_ge (1 - η) b with hb' | hb'
      all_goals have he := hψ.apply_end (Φ (a, b)).1 (1 - b) (abs_le.2 hX)
      · rw [sub_sub_cancel] at he
        exact Or.inl (Or.inr ⟨_, ⟨mem_univ _, by linarith [hb.2], by linarith⟩,
          (he (abs_le.2 ⟨by linarith [hb.2, hψ.pos], by linarith⟩)).symm⟩)
      · exact Or.inr (Or.inr (rect_mem_bandSumSet ⟨hb.1.le, hb'⟩ (by
          rw [ha, h]; exact add_zero _)))
      · rw [sub_sub_cancel] at he
        exact Or.inl (Or.inr ⟨_, ⟨mem_univ _, by linarith [hb.2], by linarith⟩,
          (he (abs_le.2 ⟨by linarith [hb.2, hψ.pos], by linarith⟩)).symm⟩)
      · obtain rfl : b = 1 - η := by
          by_contra hb''
          exact hn ⟨h, lt_of_le_of_ne hb' hb''⟩
        rw [sub_sub_cancel] at he
        refine Or.inr (Or.inr (Or.inl (Or.inr ?_)))
        have hX' := ha
        simp only [clampWidth_of_ge hψ hg hηδ le_rfl] at hX'
        show ψ ((Φ (a, 1 - η)).1, 1 - η) ∈ _
        rw [he (by rw [abs_of_pos hη]; exact hηδ.le)]
        rcases abs_choice (Φ (a, 1 - η)).1 with h' | h' <;> rw [h'] at hX'
        · refine ⟨w₀ - (Φ (a, 1 - η)).1 + 2 * π,
            ⟨by linarith [hX.2, Real.pi_gt_three, hψ.lt], by linarith⟩, ?_⟩
          exact (hG.isBand j).periodic _ _
        · exact ⟨_, ⟨by linarith, by linarith [hX.1, Real.pi_gt_three, hψ.lt]⟩, rfl⟩
    · rintro _ ⟨_, ⟨⟨a, b⟩, ⟨hq, ha0, hb1⟩, rfl⟩, rfl⟩
      obtain ⟨hXY, ha⟩ := hmem _ hq
      have ha0 : (0 : ℝ) < a := ha0
      have hb1 : b < 1 - η := hb1
      have hb : b ∈ Ioo (0 : ℝ) 1 := (hbox _ hq).2.2
      have hXδ : |(Φ (a, b)).1| ≤ δ := abs_le.2 hXY.1
      refine ⟨mem_image_of_mem _ (mem_image_of_mem _ hq), ?_⟩
      have hnot : ψ (Φ (a, b)) ∉ coreUnion G := fun h => (hbox _ hq).1 (hΓ h)
      have hj : ∀ w t, |t| ≤ δ → ψ (Φ (a, b)) = G j (w, t) → 1 - b = t := fun w t ht he => by
        rcases rect_eq_band hG hψ hXδ (Ioo_subset_Icc_self hb) ht he with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact absurd h hψ.ne.symm
        · exact h
      have hrect : ∀ q : ℝ × ℝ, q ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 → ψ (Φ (a, b)) = ψ q →
          |q.1| = clampWidth g η q.2 + a := fun q hq' he => by
        rw [← (rect_chart hψ).1 hXY hq' he]
        exact ha
      rintro ((⟨q, hq', h⟩ | ⟨⟨w, t⟩, ⟨-, ht⟩, h⟩) | (h | (⟨v, -, h⟩ | ⟨v, -, h⟩) |
        (⟨y, hy, h⟩ | ⟨y, hy, h⟩)))
      · have := hrect q (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
          (stripBetween_subset hψ hg hεδ hηδ hq')) h.symm
        linarith [hq'.2]
      · linarith [hj w t (abs_le.2 ⟨by linarith [ht.1, hψ.pos], by linarith [ht.2]⟩) h.symm, ht.2]
      · simp only [mem_iUnion] at h
        obtain ⟨k, -, h⟩ := h
        exact hnot (mem_iUnion.2 ⟨k, h⟩)
      · exact hnot (mem_iUnion.2 ⟨s, v, h⟩)
      · linarith [hj v η (by rw [abs_of_pos hη]; exact hηδ.le) h.symm]
      all_goals
        have hbd := hg.bound y hy
        have := hrect _ ⟨abs_le.1 (by
          simp only [abs_neg, abs_of_pos hbd.1]; linarith [hbd.2]), hy.1,
            by linarith [hy.2]⟩ h.symm
        simp only [abs_neg, abs_of_pos hbd.1, clampWidth_of_mem hy] at this
        linarith
  have hcont : ContinuousOn (ψ ∘ Φ) (Metric.ball (0, y₀) r) :=
    hψc.comp hΦc.continuousOn fun q hq => hVsub (hmem q hq).1
  refine ⟨ψ '' (Φ '' Metric.ball (0, y₀) r), hψo _ hsub hopen,
    ⟨_, ⟨_, Metric.mem_ball_self hr, rfl⟩, by rw [hΦ0]⟩, ?_, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact (hbox q hq).1
  · rw [hout, image_image]
    exact ((convex_ball _ r).inter ((convex_Ioi 0).prod (convex_Iio _))).isPreconnected.image _
      (hcont.mono inter_subset_left)
  · rw [hout, image_image, ← hΦ0]
    have hcl : ((0, y₀) : ℝ × ℝ) ∈ closure (Metric.ball (0, y₀) r ∩ Ioi 0 ×ˢ Iio (1 - η)) := by
      refine Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hr, ?_⟩
      rw [closure_prod_eq, closure_Ioi, closure_Iio]
      exact ⟨self_mem_Ici, hy₀.2⟩
    exact ((hcont (0, y₀) (Metric.mem_ball_self hr)).mono inter_subset_left).mem_closure_image hcl

include hG hψ hg hεδ hη hηδ in
/-- The outer side of a point of the copy. -/
theorem exists_outer_nhds_copy [T2Space S] {M : Set S} (hM : IsClosed M) (hΓ : coreUnion G ⊆ M)
    {u : ℝ} (hu : u ∈ Ioo (w₀ + ε) (w₀ + 2 * π - ε)) (hp : G j (u, η) ∉ M) :
    ∃ U : Set S, IsOpen U ∧ G j (u, η) ∈ U ∧ Disjoint U M ∧
      IsPreconnected (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) ∧
      G j (u, η) ∈
        closure (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) := by
  have hc : Continuous (G j) := (hG.isBand j).contMDiff.continuous
  have hev : ∀ᶠ q in 𝓝 ((u, η) : ℝ × ℝ), G j q ∉ M ∧
      q.1 ∈ Ioo (w₀ + ε) (w₀ + 2 * π - ε) ∧ q.2 ∈ Ioo 0 δ := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hM.isOpen_compl.mem_nhds hp),
      continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show w₀ + ε < ((u, η) : ℝ × ℝ).1 from hu.1) hu.2),
      continuous_snd.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (0 : ℝ) < ((u, η) : ℝ × ℝ).2 from hη) hηδ)] with q h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsmall : ∀ q ∈ Metric.ball ((u, η) : ℝ × ℝ) r, |q.2| < 1 := fun q hq => by
    obtain ⟨h1, h2⟩ : q.2 ∈ Ioo 0 δ := (hbox q hq).2.2
    exact abs_lt.2 ⟨by linarith, by linarith [hψ.lt]⟩
  -- outside are the points beyond the height
  have hout : G j '' Metric.ball (u, η) r \
      (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g) =
      G j '' (Metric.ball (u, η) r ∩ univ ×ˢ Ioi η) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨⟨w, t⟩, hq, rfl⟩, hO⟩
      obtain ⟨-, hwu, ht⟩ := hbox _ hq
      refine mem_image_of_mem _ ⟨hq, mem_univ _, ?_⟩
      by_contra hn
      rcases (show t ≤ η from not_lt.1 hn).lt_or_eq with h | h
      · exact hO (Or.inl (Or.inr ⟨(w, t), ⟨mem_univ _, ht.1, h⟩, rfl⟩))
      · exact hO (Or.inr (Or.inr (Or.inl (Or.inr ⟨w, Ioo_subset_Icc_self hwu, by
          show G j (w, η) = G j (w, t); rw [show t = η from h]⟩))))
    · rintro _ ⟨⟨w, t⟩, ⟨hq, -, hηt⟩, rfl⟩
      obtain ⟨hnM, hwu, ht⟩ := hbox _ hq
      have hηt : η < t := hηt
      have hwu : w ∈ Ioo (w₀ + ε) (w₀ + 2 * π - ε) := hwu
      have ht : t ∈ Ioo 0 δ := ht
      have htb : |t| ≤ δ := abs_le.2 ⟨by linarith [ht.1, hψ.pos], ht.2.le⟩
      refine ⟨mem_image_of_mem _ hq, ?_⟩
      have hnot : G j (w, t) ∉ coreUnion G := fun h => hnM (hΓ h)
      have hrect : ∀ X Y, |X| ≤ ε → Y ∈ Icc (0 : ℝ) 1 → ψ (X, Y) ≠ G j (w, t) :=
        fun X Y hX hY he => by
        rcases rect_eq_band hG hψ (hX.trans hεδ.le) hY htb he with ⟨h, -⟩ | ⟨-, -, i, hi⟩
        · exact hψ.ne h.symm
        obtain ⟨h1, h2⟩ := abs_le.1 hX
        simp only at hi
        rcases le_or_gt i 0 with hi0 | hi0
        · rcases hi0.lt_or_eq with hi' | rfl
          · have : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hi'
            nlinarith [hwu.2, Real.pi_pos]
          · simp only [Int.cast_zero, zero_mul] at hi
            linarith [hwu.1]
        · have : (1 : ℝ) ≤ i := by exact_mod_cast hi0
          nlinarith [hwu.1, Real.pi_pos]
      have hband : ∀ v t', |t'| < 1 → G j (v, t') = G j (w, t) → t' = t := fun v t' h' he =>
        ((hG.isBand j).injective _ _ h' (hsmall _ hq) he).1
      rintro ((⟨⟨X, Y⟩, hq', h⟩ | ⟨⟨v, t'⟩, ⟨-, ht'⟩, h⟩) | (h | (⟨v, -, h⟩ | ⟨v, -, h⟩) |
        (⟨y, hy, h⟩ | ⟨y, hy, h⟩)))
      · exact hrect X Y (hq'.2.le.trans (clampWidth_mem hψ hg hηδ Y).2)
          (Ioo_subset_Icc_self hq'.1) h
      · linarith [hband v t' (abs_lt.2 ⟨by linarith [ht'.1], by linarith [ht'.2, hψ.lt]⟩) h, ht'.2]
      · simp only [mem_iUnion] at h
        obtain ⟨k, -, h⟩ := h
        exact hnot (mem_iUnion.2 ⟨k, h⟩)
      · exact hnot (mem_iUnion.2 ⟨s, v, h⟩)
      · linarith [hband v η (abs_lt.2 ⟨by linarith, by linarith [hψ.lt]⟩) h]
      · exact hrect _ _ (by rw [abs_of_pos (hg.bound y hy).1]; exact (hg.bound y hy).2)
          ⟨hy.1, by linarith [hy.2]⟩ h
      · exact hrect _ _ (by rw [abs_neg, abs_of_pos (hg.bound y hy).1]; exact (hg.bound y hy).2)
          ⟨hy.1, by linarith [hy.2]⟩ h
  refine ⟨G j '' Metric.ball (u, η) r,
    hG.isBandSystem.isOpen_image j _ Metric.isOpen_ball
      (fun q hq => ⟨mem_univ _, abs_lt.1 (hsmall q hq)⟩),
    mem_image_of_mem _ (Metric.mem_ball_self hr), ?_, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (hbox q hq).1
  · rw [hout]
    exact ((convex_ball _ r).inter (convex_univ.prod (convex_Ioi η))).isPreconnected.image _
      hc.continuousOn
  · rw [hout]
    refine image_closure_subset_closure_image hc (mem_image_of_mem _ ?_)
    refine Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hr, ?_⟩
    rw [closure_prod_eq, closure_univ, closure_Ioi]
    exact ⟨mem_univ _, self_mem_Ici⟩

include hG hψ hg hεδ hη hηδ in
/-- **The outer side of a new point** is connected and has it as a limit. -/
theorem exists_outer_nhds [T2Space S] {M : Set S} (hM : IsClosed M) (hΓ : coreUnion G ⊆ M)
    {p : S} (hp : p ∈ slidUnion G s j ψ u₀ w₀ ε η g) (hpM : p ∉ M) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ Disjoint U M ∧
      IsPreconnected (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) ∧
      p ∈ closure (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) := by
  have hstrand : ∀ σ y : ℝ, |σ| = 1 → y ∈ Icc 0 (1 - η) → ψ (σ * g y, y) = p →
      ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ Disjoint U M ∧
        IsPreconnected (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) ∧
        p ∈ closure (U \ (bandSumRegion G j ψ g η ∪ slidUnion G s j ψ u₀ w₀ ε η g)) := by
    rintro σ y hσ hy rfl
    rcases hy.1.eq_or_lt with rfl | h0
    · refine absurd (hΓ (mem_iUnion.2 ⟨s, u₀ + σ * g 0, (rect_zero hψ ?_).symm⟩)) hpM
      rw [abs_mul, hσ, one_mul, abs_of_pos (hg.bound 0 hy).1]
      linarith [(hg.bound 0 hy).2]
    · exact exists_outer_nhds_strand hG hψ hg hεδ hη hηδ hM hΓ hσ ⟨h0, hy.2⟩ hpM
  have htop : ∀ σ : ℝ, |σ| = 1 → ψ (σ * g (1 - η), 1 - η) = G j (w₀ - σ * ε, η) := fun σ hσ => by
    rw [hg.apply_top, rect_top hψ hη hηδ (by
      rw [abs_mul, hσ, one_mul, abs_of_pos]
      exacts [hεδ.le, (clampWidth_mem hψ hg hηδ 0).1.trans_le (clampWidth_mem hψ hg hηδ 0).2])]
  have hy1 : 1 - η ∈ Icc 0 (1 - η) := right_mem_Icc.2 (by linarith [hψ.lt])
  rcases hp with h | (⟨v, -, rfl⟩ | ⟨v, hv, rfl⟩) | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · simp only [mem_iUnion] at h
    obtain ⟨k, -, h⟩ := h
    exact absurd (hΓ (mem_iUnion.2 ⟨k, h⟩)) hpM
  · exact absurd (hΓ (mem_iUnion.2 ⟨s, v, rfl⟩)) hpM
  · rcases hv.1.eq_or_lt with rfl | h1
    · refine hstrand (-1) _ (by simp) hy1 ((htop _ (by simp)).trans ?_)
      simp only [neg_mul, one_mul, sub_neg_eq_add]
    rcases hv.2.eq_or_lt with rfl | h2
    · refine hstrand 1 _ (by simp) hy1 ((htop _ (by simp)).trans ?_)
      show _ = G j (w₀ + 2 * π - ε, η)
      rw [one_mul, show w₀ + 2 * π - ε = w₀ - ε + 2 * π by ring, (hG.isBand j).periodic]
    · exact exists_outer_nhds_copy hG hψ hg hεδ hη hηδ hM hΓ ⟨h1, h2⟩ hpM
  · exact hstrand 1 y (by simp) hy (by rw [one_mul])
  · exact hstrand (-1) y (by simp) hy (by rw [neg_mul, one_mul])

end FloerTheory.BorderedUniqueness.Lower

end
