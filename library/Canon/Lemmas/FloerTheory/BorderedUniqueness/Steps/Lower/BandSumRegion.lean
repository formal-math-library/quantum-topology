/-
The region between a circle and its band sum with a parallel copy of another circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The region of a band sum

A band sum cuts off the band between the core of the copied circle and the copy, joined to the
part of the rectangle between the two strands.  Near the foot and near the copied core this region
is the positive side.  Its closure adds only the band sum, the foot and the copied core.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.bandSumRegion`: the region.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.closure_bandSumRegion_subset`: its closure.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

/-- The width `g`, continued constantly beyond the strands. -/
def clampWidth (g : ℝ → ℝ) (η y : ℝ) : ℝ :=
  g (max 0 (min y (1 - η)))

/-- The points of the rectangle between the strands of width `g`. -/
def stripBetween (g : ℝ → ℝ) (η : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ |p.1| < clampWidth g η p.2}

/-- The region of the band sum. -/
def bandSumRegion (G : n → ℝ × ℝ → S) (j : n) (ψ : ℝ × ℝ → S) (g : ℝ → ℝ) (η : ℝ) : Set S :=
  ψ '' stripBetween g η ∪ G j '' (univ ×ˢ Ioo 0 η)

/-- The width of a band sum: positive, at most `ε`, equal to `ε` at both ends and continuous. -/
structure IsStrandWidth (g : ℝ → ℝ) (ε η : ℝ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn g (Icc 0 (1 - η))
  /-- It starts at `ε`. -/
  apply_zero : g 0 = ε
  /-- It ends at `ε`. -/
  apply_top : g (1 - η) = ε
  /-- It is positive and at most `ε`. -/
  bound : ∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε

variable {G : n → ℝ × ℝ → S} {K B : Set S} {s j : n} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}
  {g : ℝ → ℝ} (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hg : IsStrandWidth g ε η) (hεδ : ε < δ) (hη : 0 < η) (hηδ : η < δ)

include hψ hηδ in
theorem height_mem {y : ℝ} : max 0 (min y (1 - η)) ∈ Icc 0 (1 - η) :=
  ⟨le_max_left _ _, max_le (by linarith [hψ.lt]) (min_le_right _ _)⟩

include hψ hg hηδ in
/-- The continued width is continuous. -/
theorem continuous_clampWidth : Continuous (clampWidth g η) :=
  hg.continuousOn.comp_continuous (by fun_prop) fun _ => height_mem hψ hηδ

include hψ hg hηδ in
/-- The continued width is positive and at most `ε`. -/
theorem clampWidth_mem (y : ℝ) : clampWidth g η y ∈ Ioc 0 ε :=
  hg.bound _ (height_mem hψ hηδ)

include hψ hg hηδ in
/-- Above the strands the width is `ε`. -/
theorem clampWidth_of_ge {y : ℝ} (h : 1 - η ≤ y) : clampWidth g η y = ε := by
  rw [clampWidth, min_eq_right h, max_eq_right (by linarith [hψ.lt]), hg.apply_top]

/-- Along the strands the width is that of the strands. -/
theorem clampWidth_of_mem {y : ℝ} (h : y ∈ Icc 0 (1 - η)) : clampWidth g η y = g y := by
  rw [clampWidth, min_eq_left h.2, max_eq_right h.1]

include hψ in
/-- The rectangle is open and injective on a neighbourhood of its closed part. -/
theorem exists_rect_open : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ⊆ U ∧
    ContinuousOn ψ U ∧ InjOn ψ U ∧ ∀ O ⊆ U, IsOpen O → IsOpen (ψ '' O) := by
  obtain ⟨U, hU, hsub, hsm, hinj, hloc⟩ := hψ.chart
  refine ⟨U, hU, hsub, hsm.continuousOn, hinj, fun O hOU hO => isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := hloc p (hOU hp)
  have ho := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hO.inter Φ.open_source) inter_subset_right
  refine mem_of_superset (ho.mem_nhds ⟨p, ⟨hp, hpΦ⟩, (hΦ hpΦ).symm⟩) ?_
  rintro _ ⟨x, ⟨hx, hxΦ⟩, rfl⟩
  exact ⟨x, hx, hΦ hxΦ⟩

include hψ hg hεδ hηδ in
/-- The strip between the strands is in the rectangle. -/
theorem stripBetween_subset : stripBetween g η ⊆ Ioo (-δ) δ ×ˢ Ioo (0 : ℝ) 1 := by
  rintro ⟨X, Y⟩ ⟨hY, hX⟩
  exact ⟨abs_lt.1 (hX.trans_le ((clampWidth_mem hψ hg hηδ Y).2.trans hεδ.le)), hY⟩

include hG hψ hg hεδ hηδ in
/-- The region is open. -/
theorem isOpen_bandSumRegion : IsOpen (bandSumRegion G j ψ g η) := by
  obtain ⟨U, -, hsub, -, -, hopen⟩ := exists_rect_open hψ
  refine (hopen _ ((stripBetween_subset hψ hg hεδ hηδ).trans
    ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hsub)) ?_).union
    (hG.isBandSystem.isOpen_image j _ (isOpen_univ.prod isOpen_Ioo) fun p hp =>
      ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2, hψ.lt]⟩)
  exact (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (continuous_abs.comp continuous_fst)
    ((continuous_clampWidth hψ hg hηδ).comp continuous_snd))

include hG hψ in
/-- A point of the rectangle in the band of a circle is at one of its two ends. -/
theorem rect_eq_band {X Y : ℝ} {k : n} {q : ℝ × ℝ} (hX : |X| ≤ δ) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hq : |q.2| ≤ δ) (he : ψ (X, Y) = G k q) :
    (k = s ∧ Y = q.2) ∨ (k = j ∧ 1 - Y = q.2 ∧ ∃ i : ℤ, w₀ - X - q.1 = i * (2 * π)) := by
  have h1 : δ < 1 := by linarith [hψ.lt]
  rcases le_or_gt Y δ with hY1 | hY1
  · have hY' : |Y| ≤ δ := abs_le.2 ⟨by linarith [hY.1, hψ.pos], hY1⟩
    rw [hψ.apply_start X Y hX hY'] at he
    obtain rfl := hG.eq_of_apply_eq _ _ _ _ (hY'.trans_lt h1) (hq.trans_lt h1) he
    exact Or.inl ⟨rfl, ((hG.isBand _).injective _ _ (hY'.trans_lt h1) (hq.trans_lt h1) he).1⟩
  rcases lt_or_ge Y (1 - δ) with hY2 | hY2
  · exact absurd he (hψ.apply_between X Y hX hY1 hY2 k q hq)
  · have hY' : |1 - Y| ≤ δ := abs_le.2 ⟨by linarith [hY.2, hψ.pos], by linarith⟩
    have h := hψ.apply_end X (1 - Y) hX hY'
    rw [sub_sub_cancel] at h
    rw [h] at he
    obtain rfl := hG.eq_of_apply_eq _ _ _ _ (hY'.trans_lt h1) (hq.trans_lt h1) he
    exact Or.inr ⟨rfl, (hG.isBand _).injective _ _ (hY'.trans_lt h1) (hq.trans_lt h1) he⟩

include hG hψ hg hεδ hη hηδ in
/-- Near the foot the region is the positive side. -/
theorem eventually_mem_region_foot {x : ℝ} (hx : x ∈ Ioo (-ε) ε) :
    ∀ᶠ q in 𝓝 ((u₀ + x, 0) : ℝ × ℝ), G s q ∈ bandSumRegion G j ψ g η ↔ 0 < q.2 := by
  obtain ⟨U, hU, hsub, -, hinj, -⟩ := exists_rect_open hψ
  have hδ : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set τ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - u₀, q.2)
  have hτc : ContinuousAt τ (u₀ + x, 0) :=
    ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousAt
  have hτ0 : τ (u₀ + x, 0) = (x, 0) := by simp [τ]
  filter_upwards [hτc.preimage_mem_nhds (hU.mem_nhds (hτ0 ▸ hsub
      ⟨Ioo_subset_Icc_self hδ, left_mem_Icc.2 zero_le_one⟩)),
    hτc.preimage_mem_nhds ((hτ0 ▸ (isOpen_lt (continuous_abs.comp continuous_fst)
      ((continuous_clampWidth hψ hg hηδ).comp continuous_snd)).mem_nhds (show
        |((x, (0 : ℝ)) : ℝ × ℝ).1| < clampWidth g η ((x, (0 : ℝ)) : ℝ × ℝ).2 by
        rw [clampWidth_of_mem (left_mem_Icc.2 (by linarith [hψ.lt])), hg.apply_zero]
        exact abs_lt.2 hx))),
    continuous_snd.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show -δ < ((u₀ + x, (0 : ℝ)) : ℝ × ℝ).2 by simpa using hψ.pos)
        (show ((u₀ + x, (0 : ℝ)) : ℝ × ℝ).2 < δ by simpa using hψ.pos))] with q h1 h2 h3
  have hX : |q.1 - u₀| ≤ δ :=
    (le_of_lt h2).trans ((clampWidth_mem hψ hg hηδ q.2).2.trans hεδ.le)
  have hq : |q.2| ≤ δ := abs_le.2 ⟨h3.1.le, h3.2.le⟩
  have he : ψ (τ q) = G s q := by
    rw [hψ.apply_start _ _ hX hq]
    congr 1
    exact Prod.ext (add_sub_cancel u₀ q.1) rfl
  refine ⟨?_, fun hpos => Or.inl ⟨τ q, ⟨⟨hpos, by linarith [h3.2, hψ.lt]⟩, h2⟩, he⟩⟩
  rintro (⟨p, hp, hpe⟩ | ⟨p, ⟨-, hp⟩, hpe⟩)
  · have := hinj (hsub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      (stripBetween_subset hψ hg hεδ hηδ hp))) h1 (hpe.trans he.symm)
    exact congrArg Prod.snd this ▸ hp.1.1
  · exact absurd (hG.eq_of_apply_eq _ _ _ _ (abs_lt.2 ⟨by linarith [hp.1],
      by linarith [hp.2, hψ.lt]⟩) (hq.trans_lt (by linarith [hψ.lt])) hpe) hψ.ne.symm

include hG hψ hg hεδ hη hηδ in
/-- Near the copied core the region is the positive side. -/
theorem mem_region_core_iff {q : ℝ × ℝ} (hq : |q.2| < η) :
    G j q ∈ bandSumRegion G j ψ g η ↔ 0 < q.2 := by
  refine ⟨?_, fun h => Or.inr ⟨q, ⟨mem_univ _, h, (abs_lt.1 hq).2⟩, rfl⟩⟩
  rintro (⟨⟨X, Y⟩, hp, hpe⟩ | ⟨p, ⟨-, hp⟩, hpe⟩)
  · obtain ⟨hX, hY⟩ := stripBetween_subset hψ hg hεδ hηδ hp
    rcases rect_eq_band hG hψ (abs_le.2 ⟨hX.1.le, hX.2.le⟩) (Ioo_subset_Icc_self hY)
      (hq.le.trans hηδ.le) hpe with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hψ.ne.symm
    · rw [← h]; linarith [hY.2]
  · rw [← ((hG.isBand j).injective p q (abs_lt.2 ⟨by linarith [hp.1],
      by linarith [hp.2, hψ.lt]⟩) (hq.trans (by linarith [hψ.lt])) hpe).1]
    exact hp.1

include hG hψ hg hεδ hη hηδ in
/-- The region is connected. -/
theorem isPreconnected_bandSumRegion : IsPreconnected (bandSumRegion G j ψ g η) := by
  obtain ⟨U, -, hsub, hc, -, -⟩ := exists_rect_open hψ
  have himg : stripBetween g η = (fun p : ℝ × ℝ => (p.1 * clampWidth g η p.2, p.2)) ''
      (Ioo (-1) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext ⟨X, Y⟩
    have hw := (clampWidth_mem hψ hg hηδ Y).1
    constructor
    · rintro ⟨hY, hX⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hX
      refine ⟨(X / clampWidth g η Y, Y), ⟨⟨?_, ?_⟩, hY⟩, ?_⟩
      · rw [lt_div_iff₀ hw]; linarith
      · rw [div_lt_one hw]; exact h2
      · simp [hw.ne']
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨hb, ?_⟩
      simp only [abs_mul, abs_of_pos hw]
      exact mul_lt_of_lt_one_left hw (abs_lt.2 ha)
  have h1 : IsPreconnected (ψ '' stripBetween g η) := by
    refine IsPreconnected.image ?_ ψ (hc.mono ((stripBetween_subset hψ hg hεδ hηδ).trans
      ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hsub)))
    rw [himg]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ((continuous_fst.mul
      ((continuous_clampWidth hψ hg hηδ).comp continuous_snd)).prodMk continuous_snd).continuousOn
  have h2 : IsPreconnected (G j '' (univ ×ˢ Ioo (0 : ℝ) η)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (hG.isBand j).contMDiff.continuous.continuousOn
  refine h1.union' ⟨ψ (0, 1 - η / 2), mem_image_of_mem _ ⟨⟨by linarith [hψ.lt], by linarith⟩, ?_⟩,
    ?_⟩ h2
  · simpa using (clampWidth_mem hψ hg hηδ _).1
  · rw [hψ.apply_end 0 (η / 2) (by simpa using hψ.pos.le)
      (by rw [abs_of_pos (by linarith)]; linarith)]
    exact mem_image_of_mem _ ⟨mem_univ _, by linarith, by linarith⟩

/-- The closed rectangle between the strands and the closed band up to the copy. -/
def closedRegion (G : n → ℝ × ℝ → S) (j : n) (ψ : ℝ × ℝ → S) (g : ℝ → ℝ) (η : ℝ) : Set S :=
  ψ '' {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ |p.1| ≤ clampWidth g η p.2} ∪
    G j '' (univ ×ˢ Icc 0 η)

include hG hψ hg hεδ hηδ in
/-- The closed region is closed. -/
theorem isClosed_closedRegion [T2Space S] : IsClosed (closedRegion G j ψ g η) := by
  obtain ⟨U, -, hsub, hc, -, -⟩ := exists_rect_open hψ
  refine IsClosed.union ?_ ?_
  · refine (IsCompact.image_of_continuousOn ?_ (hc.mono ?_)).isClosed
    · refine IsCompact.of_isClosed_subset
        ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
        ((isClosed_Icc.preimage continuous_snd).inter (isClosed_le
          (continuous_abs.comp continuous_fst)
          ((continuous_clampWidth hψ hg hηδ).comp continuous_snd))) (fun p hp => ?_)
      exact (⟨abs_le.1 (hp.2.trans (clampWidth_mem hψ hg hηδ _).2), hp.1⟩ :
        p ∈ Icc (-ε) ε ×ˢ Icc (0 : ℝ) 1)
    · exact fun p hp => hsub
        ⟨abs_le.1 (hp.2.trans ((clampWidth_mem hψ hg hηδ _).2.trans hεδ.le)), hp.1⟩
  · rw [show G j '' (univ ×ˢ Icc 0 η) = G j '' (Icc 0 (2 * π) ×ˢ Icc 0 η) from ?_]
    · exact ((isCompact_Icc.prod isCompact_Icc).image (hG.isBand j).contMDiff.continuous).isClosed
    refine subset_antisymm ?_ (image_mono (Set.prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨w', hw', he⟩ := (show Periodic (fun u => G j (u, t)) (2 * π) from
      fun u => (hG.isBand j).periodic u t).exists_mem_Ico₀ Real.two_pi_pos w
    exact ⟨(w', t), ⟨Ico_subset_Icc_self hw', ht⟩, he.symm⟩

include hG hψ hg hεδ hηδ in
/-- The closure of the region is in the closed region. -/
theorem closure_bandSumRegion_subset_closed [T2Space S] :
    closure (bandSumRegion G j ψ g η) ⊆ closedRegion G j ψ g η :=
  closure_minimal (union_subset_union (image_mono fun _ hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩)
    (image_mono (Set.prod_mono_right Ioo_subset_Icc_self)))
    (isClosed_closedRegion hG hψ hg hεδ hηδ)

/-- The points of a band sum of width `g`: the core of `s` and the copy of `j`, both outside the
rectangle, and the two strands. -/
def bandSumSet (G : n → ℝ × ℝ → S) (s j : n) (ψ : ℝ × ℝ → S) (u₀ w₀ ε η : ℝ) (g : ℝ → ℝ) :
    Set S :=
  (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
    (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
    ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η))

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point of the rectangle at the width on the height of a strand is on the band sum. -/
theorem rect_mem_bandSumSet {X Y : ℝ} (hY : Y ∈ Icc 0 (1 - η))
    (hX : |X| = clampWidth g η Y) : ψ (X, Y) ∈ bandSumSet G s j ψ u₀ w₀ ε η g := by
  rw [clampWidth_of_mem hY] at hX
  rcases abs_choice X with h | h <;> rw [h] at hX
  · exact Or.inr (Or.inl ⟨Y, hY, by show ψ (g Y, Y) = _; rw [hX]⟩)
  · exact Or.inr (Or.inr ⟨Y, hY, by show ψ (-g Y, Y) = _; rw [← hX, neg_neg]⟩)

include hG hψ hg hεδ hη hηδ in
/-- **The closure of the region** adds the band sum, the copied core and the foot. -/
theorem closure_bandSumRegion_subset [T2Space S] :
    closure (bandSumRegion G j ψ g η) ⊆ bandSumRegion G j ψ g η ∪
      bandSumSet G s j ψ u₀ w₀ ε η g ∪ (range fun w => G j (w, 0)) ∪
      (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε := by
  refine (closure_bandSumRegion_subset_closed hG hψ hg hεδ hηδ).trans ?_
  rintro _ (⟨⟨X, Y⟩, ⟨hY, hX⟩, rfl⟩ | ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩)
  · have hXδ : |X| ≤ δ := hX.trans ((clampWidth_mem hψ hg hηδ Y).2.trans hεδ.le)
    rcases hY.1.eq_or_lt with h0 | h0
    · obtain rfl : Y = 0 := h0.symm
      rcases hX.eq_or_lt with he | he
      · exact Or.inl (Or.inl (Or.inr (rect_mem_bandSumSet
          (left_mem_Icc.2 (by linarith [hψ.lt])) he)))
      · refine Or.inr ⟨X, abs_lt.1 (he.trans_le (clampWidth_mem hψ hg hηδ _).2), ?_⟩
        exact (hψ.apply_start X 0 hXδ (by simpa using hψ.pos.le)).symm
    rcases hY.2.eq_or_lt with h1 | h1
    · obtain rfl : Y = 1 := h1
      refine Or.inl (Or.inr ⟨w₀ - X, ?_⟩)
      show G j (w₀ - X, 0) = ψ (X, 1)
      rw [← hψ.apply_end X 0 hXδ (by simpa using hψ.pos.le), sub_zero]
    rcases hX.eq_or_lt with he | he
    · rcases le_or_gt Y (1 - η) with hYη | hYη
      · exact Or.inl (Or.inl (Or.inr (rect_mem_bandSumSet ⟨hY.1, hYη⟩ he)))
      · have h := hψ.apply_end X (1 - Y) hXδ
          (abs_le.2 ⟨by linarith [hψ.pos], by linarith⟩)
        rw [sub_sub_cancel] at h
        exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨(w₀ - X, 1 - Y), ⟨mem_univ _, by linarith, by linarith⟩, h.symm⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(X, Y), ⟨⟨h0, h1⟩, he⟩, rfl⟩)))
  · rcases ht.1.eq_or_lt with h0 | h0
    · obtain rfl : t = 0 := h0.symm
      exact Or.inl (Or.inr ⟨w, rfl⟩)
    rcases ht.2.eq_or_lt with h1 | h1
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(w, t), ⟨mem_univ _, h0, h1⟩, rfl⟩)))
    obtain rfl : t = η := h1
    set k := toIcoDiv Real.two_pi_pos (w₀ - ε) w
    have hk := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos (w₀ - ε) w
    set w' := w - k • (2 * π) with hw'
    have he : G j (w, t) = G j (w', t) := by
      conv_lhs => rw [show w = w' + k * (2 * π) by rw [hw', zsmul_eq_mul]; ring]
      exact (hG.isBand j).periodic_int k w' t
    rw [he]
    rcases hk.1.eq_or_lt with h | h
    · refine Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨w₀ - ε + 2 * π, ⟨?_, ?_⟩, ?_⟩))))
      · linarith [hψ.lt, Real.pi_gt_three, (clampWidth_mem hψ hg hηδ 0).1,
          (clampWidth_mem hψ hg hηδ 0).2]
      · linarith
      · show G j (w₀ - ε + 2 * π, t) = G j (w', t)
        rw [(hG.isBand j).periodic, ← h]
    rcases lt_or_ge w' (w₀ + ε) with h2 | h2
    · have hX : |w₀ - w'| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
      refine Or.inl (Or.inl (Or.inl (Or.inl ⟨(w₀ - w', 1 - t),
        ⟨⟨by linarith [hψ.lt], by linarith⟩, ?_⟩, ?_⟩)))
      · rwa [clampWidth_of_ge hψ hg hηδ le_rfl]
      · rw [hψ.apply_end _ t (hX.le.trans hεδ.le) (by rw [abs_of_pos hη]; exact hηδ.le),
          sub_sub_cancel]
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨w', ⟨h2, by linarith [hk.2]⟩, rfl⟩))))

end FloerTheory.BorderedUniqueness.Lower

end
