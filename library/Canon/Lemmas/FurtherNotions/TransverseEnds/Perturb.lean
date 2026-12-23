/-
Small perturbations of the rectangles of a relative framed link.
-/
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Wall.GermSlice
import Canon.Lemmas.Skein.Wall.Reparam
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# Small perturbations of the rectangles of a relative framed link

Let `b u`, `a u`, `u ∈ [0, 1]`, be a smooth family of parametrised relative framed links of a
region `N`, and let the rectangles be members `a u = A 0 u` of a smooth family `A w u` with a
second parameter `w`.  If the rectangles `A w u` lie in `N`, meet the boundary of `N` in their ends
only, and have the same ends for all `w`, then for all small `w` the annuli `b u` and the
rectangles `A w u` parametrise relative framed links, uniformly in `u`: injectivity of the
differentials, embeddedness and disjointness are open conditions on a compact set of parameters.

## Main results

* `FurtherNotions.TransverseEnds.exists_pos_forall_isRelLinkParam`: the openness statement.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {n m : ℕ}

/-- **Immersion is an open condition.**  If the rectangles `A 0 u j` are immersed for `u` in
`[0, 1]`, then so are the rectangles `A w u j` for all small `w`. -/
theorem exists_pos_forall_injective_mfderivWithin {A : ℝ → ℝ → Fin m → ℝ × ℝ → W}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => A x.1.1 x.1.2 j x.2) (univ ×ˢ bandRect))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A 0 u j) bandRect p)) :
    ∃ ε > 0, ∀ w ∈ Icc 0 ε, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A w u j) bandRect p) := by
  have hj : ∀ j : Fin m, ∃ ε > 0, ∀ w ∈ Icc 0 ε, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A w u j) bandRect p) := by
    intro j
    set K : Set ((ℝ × ℝ) × (ℝ × ℝ)) := ({0} ×ˢ Icc 0 1) ×ˢ bandRect with hK
    have hKc : IsCompact K :=
      (isCompact_singleton.prod isCompact_Icc).prod isCompact_bandRect
    set Q : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => A x.1.1 x.1.2 j q) bandRect x.2)} with hQ
    have hnhds : ∀ x ∈ K, Q ∈ 𝓝[univ ×ˢ bandRect] x := by
      rintro ⟨⟨w, u⟩, p⟩ ⟨⟨hw, hu⟩, hp⟩
      obtain rfl : w = 0 := hw
      exact KRel.eventually_injective_mfderivWithin_slice_prod HalfPlaneBand.uniqueDiffOn_bandRect
        (hA j) (x₀ := ((0, u), p)) ⟨mem_univ _, hp⟩ (h u hu j p hp)
    obtain ⟨δ, hδ, hδQ⟩ := KRel.exists_pos_forall_mem_of_mem_nhdsWithin hKc hnhds
    refine ⟨δ / 2, by positivity, fun w hw u hu p hp => ?_⟩
    refine hδQ ((w, u), p) ⟨mem_univ _, hp⟩ ((0, u), p) ⟨⟨rfl, hu⟩, hp⟩ ?_
    have hd : dist (((w, u), p) : (ℝ × ℝ) × (ℝ × ℝ)) ((0, u), p) = |w| := by
      simp [Prod.dist_eq]
    rw [hd, abs_of_nonneg hw.1]
    linarith [hw.2]
  choose ε hε hεi using hj
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun w hw u hu j p hp => hεi j w ⟨hw.1, hw.2.trans (hδi j)⟩ u hu p hp⟩

/-- **Embeddedness is an open condition.**  If the rectangles `A 0 u j` are immersed, embedded and
pairwise disjoint for `u` in `[0, 1]`, then the rectangles `A w u j` are embedded and pairwise
disjoint for all small `w`. -/
theorem exists_pos_forall_injective [T2Space W] {A : ℝ → ℝ → Fin m → ℝ × ℝ → W}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => A x.1.1 x.1.2 j x.2) (univ ×ˢ bandRect))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A 0 u j) bandRect p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect,
      A 0 u j p = A 0 u j' p' → j = j' ∧ p = p') :
    ∃ ε > 0, ∀ w ∈ Icc 0 ε, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect,
      A w u j p = A w u j' p' → j = j' ∧ p = p' := by
  set D : Set ((ℝ × ℝ) × (ℝ × ℝ)) := univ ×ˢ bandRect with hD
  have hDc : IsClosed D := isClosed_univ.prod isCompact_bandRect.isClosed
  set Ψ : Fin m → D → (ℝ × ℝ) × W := fun j x => (x.1.1, A x.1.1.1 x.1.1.2 j x.1.2) with hΨ
  have hΨc : ∀ j, Continuous (Ψ j) := fun j =>
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_domRestrict.1 (hA j).continuousOn)
  set K : Set D := Subtype.val ⁻¹' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ bandRect) with hKdef
  have hK : IsCompact K := hDc.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_bandRect)
  set l : D → ℝ := fun x => |x.1.1.1| with hl
  have hlc : Continuous l :=
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).abs
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, l x ≤ 0 → l y ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (_ : ℤ) (U : Set D), IsOpen U ∧ InjOn (Ψ i) U ∧ x ∈ U ∧ y ∈ U := by
    rintro i j ⟨⟨⟨w, u⟩, p⟩, hxD⟩ ⟨⟨-, hu⟩, hp⟩ ⟨⟨⟨w', u'⟩, p'⟩, hyD⟩ ⟨-, hp'⟩ hw hw' heq
    obtain rfl : w = 0 := abs_nonpos_iff.1 hw
    obtain rfl : w' = 0 := abs_nonpos_iff.1 hw'
    simp only [hΨ, Prod.mk.injEq] at heq
    obtain ⟨⟨-, rfl⟩, hpp⟩ := heq
    obtain ⟨rfl, rfl⟩ := hinj u hu i j p hp p' hp' hpp
    obtain ⟨U₀, hU₀, hU₀inj⟩ := KRel.exists_nhds_injOn_prodMk_of_injective_mfderivWithin_slice_prod
      HalfPlaneBand.uniqueDiffOn_bandRect HalfPlaneBand.convex_bandRect (hA i)
      (x₀ := ((0, u), p)) ⟨mem_univ _, hp⟩ (h u hu i p hp)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨rfl, 0, Subtype.val ⁻¹' U, hUo.preimage continuous_subtype_val, ?_, hU, hU⟩
    intro p hp q hq hpq
    exact Subtype.ext (hU₀inj ⟨hUU₀ hp, p.2⟩ ⟨hUU₀ hq, q.2⟩ hpq)
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc
    (τ := fun _ x => x) (fun _ => continuous_id) hK hlc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun w hw u hu j j' p hp p' hp' heq => ?_⟩
  have hwε₀ : |w| ≤ ε₀ := by
    rw [abs_of_nonneg hw.1]
    exact hw.2.trans (min_le_left _ _)
  have hw1 : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
  obtain ⟨rfl, -, U, -, hUinj, hxU, hyU⟩ := hmain j j' ⟨((w, u), p), mem_univ _, hp⟩
    ⟨⟨hw1, hu⟩, hp⟩ ⟨((w, u), p'), mem_univ _, hp'⟩ ⟨⟨hw1, hu⟩, hp'⟩ hwε₀ hwε₀
    (by simp only [hΨ, Prod.mk.injEq, true_and]; exact heq)
  have hpair := hUinj hxU hyU (by simp only [hΨ, Prod.mk.injEq, true_and]; exact heq)
  exact ⟨rfl, (Prod.mk.inj (congrArg Subtype.val hpair)).2⟩

/-- **Disjointness from the annuli is an open condition.**  If the annuli `b u i` do not meet the
rectangles `A 0 u j` for `u` in `[0, 1]`, then they do not meet the rectangles `A w u j` for all
small `w`. -/
theorem exists_pos_forall_band_ne [T2Space W] {b : ℝ → Fin n → ℝ × ℝ → W}
    {A : ℝ → ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, b u i (s + 1, t) = b u i (s, t))
    (hA : ∀ j, ContinuousOn (fun x : (ℝ × ℝ) × (ℝ × ℝ) => A x.1.1 x.1.2 j x.2)
      (univ ×ˢ bandRect))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, |t| ≤ 1 → ∀ p ∈ bandRect, b u i (s, t) ≠ A 0 u j p) :
    ∃ ε > 0, ∀ w ∈ Icc 0 ε, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, |t| ≤ 1 → ∀ p ∈ bandRect,
      b u i (s, t) ≠ A w u j p := by
  have hij : ∀ x : Fin n × Fin m, ∃ ε > 0, ∀ w ∈ Icc 0 ε, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ bandRect, ∀ p ∈ bandRect, b u x.1 q ≠ A w u x.2 p := by
    rintro ⟨i, j⟩
    set D : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) := (univ ×ˢ bandRect) ×ˢ bandRect with hD
    have hDc : IsClosed D := (isClosed_univ.prod isCompact_bandRect.isClosed).prod
      isCompact_bandRect.isClosed
    have hF : Continuous fun x : D => b x.1.1.1.2 i x.1.2 :=
      (hb i).comp ((continuous_snd.comp (continuous_fst.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val))
    have hG : Continuous fun x : D => A x.1.1.1.1 x.1.1.1.2 j x.1.1.2 :=
      (hA j).comp_continuous (continuous_fst.comp continuous_subtype_val) fun x => x.2.1
    set K : Set D := Subtype.val ⁻¹' (((Icc 0 1 ×ˢ Icc 0 1) ×ˢ bandRect) ×ˢ bandRect) ∩
      {x | b x.1.1.1.2 i x.1.2 = A x.1.1.1.1 x.1.1.1.2 j x.1.1.2} with hK
    have hKc : IsCompact K := (hDc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (((isCompact_Icc.prod isCompact_Icc).prod isCompact_bandRect).prod
        isCompact_bandRect)).inter_right (isClosed_eq hF hG)
    obtain ⟨ε, hε, hle⟩ := KRel.exists_pos_forall_le_of_isCompact hKc
      (h := fun x : D => |x.1.1.1.1|)
      ((continuous_fst.comp (continuous_fst.comp
        (continuous_fst.comp continuous_subtype_val))).abs.continuousOn) (by
        rintro ⟨⟨⟨⟨w, u⟩, p⟩, q⟩, hx⟩ ⟨⟨⟨⟨-, hu⟩, hp⟩, hq⟩, he⟩
        rw [abs_pos]
        rintro rfl
        exact hne u hu i j q.1 q.2 (abs_le.2 hq.2) p hp he)
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, fun w hw u hu q hq p hp he => ?_⟩
    have h1 := hle ⟨(((w, u), p), q), ⟨mem_univ _, hp⟩, hq⟩
      ⟨⟨⟨⟨⟨hw.1, hw.2.trans (min_le_right _ _)⟩, hu⟩, hp⟩, hq⟩, he⟩
    have h2 := hw.2.trans (min_le_left (ε / 2) 1)
    simp only [abs_of_nonneg hw.1] at h1
    linarith
  choose ε hε hεi using hij
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  refine ⟨δ, hδ, fun w hw u hu i j s t ht p hp he => ?_⟩
  have hs := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
  rw [zero_add] at hs
  refine hεi (i, j) w ⟨hw.1, hw.2.trans (hδi _)⟩ u hu (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, t)
    ⟨⟨hs.1, hs.2.le⟩, abs_le.1 ht⟩ p hp ?_
  rw [← he]
  exact NormalBand.periodic_toIcoMod (c := fun s => b u i (s, t)) (fun s => hper u hu i s t)
    one_pos s

/-- **Small perturbations of the rectangles of a relative framed link.**  Let `b u` and `A 0 u`
parametrise relative framed links of the region `N`, for `u` in `[0, 1]`, and let the rectangles
`A w u` depend smoothly on all variables, have the same ends for all `w`, lie in `N` and meet the
boundary of `N` in their ends only.  Then `b u` and `A w u` parametrise relative framed links for
all small `w`. -/
theorem exists_pos_forall_isRelLinkParam [T2Space W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
    {b : ℝ → Fin n → ℝ × ℝ → W} {A : ℝ → ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => A x.1.1 x.1.2 j x.2) (univ ×ˢ bandRect))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (A 0 u))
    (hend : ∀ w u j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → A w u j p = A 0 u j p)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hN : ∀ w ∈ Ioc 0 w₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect,
      A w u j p ∈ N ∧ (A w u j p ∈ regionBoundary I N → p.1 = 0 ∨ p.1 = 1)) :
    ∃ ε > 0, ∀ w ∈ Icc 0 ε, ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (A w u) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_forall_injective_mfderivWithin hA
    fun u hu => (h u hu).2.2.2.1
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_injective hA (fun u hu => (h u hu).2.2.2.1)
    fun u hu => (h u hu).2.2.2.2.1
  obtain ⟨ε₃, hε₃, h3⟩ := exists_pos_forall_band_ne (fun i => (hb i).continuous)
    (fun u hu => (h u hu).1.2.1) (fun j => (hA j).continuousOn)
    fun u hu => (h u hu).2.2.2.2.2.1
  have hmem : ∀ {s : ℝ}, s = 0 ∨ s = 1 → ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 →
      ((s, t) : ℝ × ℝ) ∈ bandRect := by
    rintro s (rfl | rfl) t ht
    · exact ⟨left_mem_Icc.2 zero_le_one, ht⟩
    · exact ⟨right_mem_Icc.2 zero_le_one, ht⟩
  refine ⟨min (min ε₁ ε₂) (min ε₃ w₀), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hw₀),
    fun w hw u hu => ?_⟩
  have hw1 : w ∈ Icc 0 ε₁ := ⟨hw.1, hw.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hw2 : w ∈ Icc 0 ε₂ := ⟨hw.1, hw.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hw3 : w ∈ Icc 0 ε₃ := ⟨hw.1, hw.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hw4 : w ≤ w₀ := hw.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases hw.1.eq_or_lt with rfl | hw0
  · exact h u hu
  refine ⟨(h u hu).1, (h u hu).2.1, fun j => KRel.contMDiffOn_slice_prod (hA j) (w, u),
    h1 w hw1 u hu, h2 w hw2 u hu, h3 w hw3 u hu, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · obtain ⟨hpN, hpb⟩ := hN w ⟨hw0, hw4⟩ u hu j p hp
    refine ⟨hpN, hpb, fun hp1 => ?_⟩
    rw [hend w u j p hp hp1]
    exact ((h u hu).2.2.2.2.2.2.1 j p hp).2.2 hp1
  · obtain ⟨i, i', hi⟩ := (h u hu).2.2.2.2.2.2.2.1 j
    refine ⟨i, i', fun t ht => ?_⟩
    rw [hend w u j _ (hmem (Or.inl rfl) ht) (Or.inl rfl),
      hend w u j _ (hmem (Or.inr rfl) ht) (Or.inr rfl)]
    exact hi t ht
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨j, hj⟩ := (h u hu).2.2.2.2.2.2.2.2 i
    refine ⟨j, ?_⟩
    rw [hend w u j _ (hmem (Or.inl rfl) h0) (Or.inl rfl),
      hend w u j _ (hmem (Or.inr rfl) h0) (Or.inr rfl)]
    exact hj

end Open

end FurtherNotions.TransverseEnds
