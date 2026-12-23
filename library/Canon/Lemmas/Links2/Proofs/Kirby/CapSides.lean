/-
The caps of a band sum that follow each side of the band in one piece.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Cap

/-!
# Caps that follow each side of a band in one piece

A cap `Canon.IsBandCap` of a band sum begins on one side of the band and ends on the other, and it
may meet the two sides again in between.  If it follows each side in one piece, it stays inside a
smooth band below the middle line whose edges are the parts of the two sides that it leaves free.

## Main definitions

* `Published2.Links.Kirby.FollowsSides`: the condition.

## Main results

* `Published2.Links.Kirby.FollowsSides.exists_edge`: the lower edge of the band.
-/

noncomputable section

open Set Filter Real Canon
open scoped ContDiff Topology

namespace Published2.Links.Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the plane of a band. -/
def planePoint (x y : ℝ) : E3 := !₂[x, y, 0]

theorem planePoint_apply (x y : ℝ) :
    planePoint x y 0 = x ∧ planePoint x y 1 = y ∧ planePoint x y 2 = 0 := by
  simp [planePoint]

theorem eq_planePoint {q : E3} (h : q 2 = 0) : q = planePoint (q 0) (q 1) := by
  ext k
  fin_cases k <;> simp [planePoint, h]

theorem planePoint_inj {x y x' y' : ℝ} : planePoint x y = planePoint x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1 ▸ h.2 ▸ rfl⟩
  · simpa [planePoint] using congrArg (fun q : E3 => q 0) h
  · simpa [planePoint] using congrArg (fun q : E3 => q 1) h

/-- A cap follows each side of the band in one piece: the times that it spends on the side are an
interval. -/
def FollowsSides (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  {u ∈ Icc (0 : ℝ) (1 / 16) | c u 0 = -1}.OrdConnected ∧
    {u ∈ Icc (0 : ℝ) (1 / 16) | c u 0 = 1}.OrdConnected

variable {c : ℝ → E3}

/-- A cap that never turns back follows each side of the band in one piece. -/
theorem FollowsSides.of_monotone (h : Monotone fun u => c u 0) : FollowsSides c :=
  ⟨ordConnected_Icc.inter (ordConnected_singleton.preimage_mono h),
    ordConnected_Icc.inter (ordConnected_singleton.preimage_mono h)⟩

/-- The standard cap follows each side of the band in one piece. -/
theorem followsSides_bandCap : FollowsSides bandCap :=
  .of_monotone fun u v h => by
    have := smoothTransition.monotone (show 64 * u - 3 / 2 ≤ 64 * v - 3 / 2 by linarith)
    simpa [bandCap, capShare] using this

section Cap

variable (hc : IsBandCap c)
include hc

theorem cap_zero : c 0 = planePoint (-1) (-1) := by
  rw [hc.eq_of_le 0 (by norm_num)]
  simp [planePoint]

theorem cap_end : c (1 / 16) = planePoint 1 (-1) := by
  rw [hc.eq_of_ge (1 / 16) (by norm_num)]
  norm_num [planePoint]

theorem continuous_cap (k : Fin 3) : Continuous fun u => c u k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hc.contDiff.continuous

theorem hasDerivAt_cap (k : Fin 3) (u : ℝ) : HasDerivAt (fun u => c u k) (deriv c u k) u := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u
    (hc.contDiff.differentiable (by simp) u).hasDerivAt

theorem cap_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 16)) : -1 ≤ c u 1 ∧ c u 1 ≤ -(1 / 2) := by
  rcases hu.2.eq_or_lt with rfl | h
  · rw [cap_end hc, (planePoint_apply _ _).2.1]
    norm_num
  · exact ⟨(hc.bounds u ⟨hu.1, h⟩).2.1, (hc.bounds u ⟨hu.1, h⟩).2.2.1⟩

/-- The end of a cap is no point of the rest of it. -/
theorem injOn_cap : InjOn c (Icc (0 : ℝ) (1 / 16)) := by
  have h : ∀ u ∈ Ico (0 : ℝ) (1 / 16), c u ≠ c (1 / 16) := fun u hu e => by
    rw [cap_end hc] at e
    have h0 := (hc.bounds u hu).2.2.2 (by rw [e, (planePoint_apply _ _).2.1])
    rw [e, (planePoint_apply _ _).1] at h0
    norm_num at h0
  intro u hu v hv e
  rcases hu.2.eq_or_lt with rfl | hu'
  · rcases hv.2.eq_or_lt with rfl | hv'
    · rfl
    · exact absurd e.symm (h v ⟨hv.1, hv'⟩)
  · rcases hv.2.eq_or_lt with rfl | hv'
    · exact absurd e (h u ⟨hu.1, hu'⟩)
    · exact hc.injOn ⟨hu.1, hu'⟩ ⟨hv.1, hv'⟩ e

/-- A cap that follows the side `x = -1` in one piece covers there the part below some height, and
near the side it runs above this height afterwards. -/
theorem exists_exit (h : {u ∈ Icc (0 : ℝ) (1 / 16) | c u 0 = -1}.OrdConnected) :
    ∃ y₀ ∈ Icc (-1 : ℝ) (-(1 / 2)), ∃ δ > 0,
      (∀ y, (∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint (-1) y) ↔ y ∈ Icc (-1) y₀) ∧
      ∀ u ∈ Icc (0 : ℝ) (1 / 16), c u 0 ≠ -1 → -1 < c u 0 ∧ (c u 0 < -1 + δ → y₀ ≤ c u 1) := by
  set A := {u ∈ Icc (0 : ℝ) (1 / 16) | c u 0 = -1} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right
    (isClosed_eq (continuous_cap hc 0) continuous_const)
  have h0 : (0 : ℝ) ∈ A := ⟨by norm_num, by rw [cap_zero hc, (planePoint_apply _ _).1]⟩
  have h3 : (3 / 128 : ℝ) ∈ A := ⟨by norm_num, by rw [hc.eq_of_le _ le_rfl]; simp⟩
  have hmem := hAc.sSup_mem ⟨0, h0⟩
  set v := sSup A with hv
  have hle : ∀ u ∈ A, u ≤ v := fun u hu => le_csSup hAc.bddAbove hu
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) (hle _ h3)
  have hv1 : v < 1 / 16 := lt_of_le_of_ne hmem.1.2 fun e => by
    have := hmem.2
    rw [e, cap_end hc, (planePoint_apply _ _).1] at this
    norm_num at this
  have hsub : Icc 0 v ⊆ A := h.out h0 hmem
  -- on the side the cap rises
  have hinj : InjOn (fun u => c u 1) (Icc 0 v) := fun u hu w hw e => injOn_cap hc (hsub hu).1
    (hsub hw).1 (by
      rw [eq_planePoint (hc.apply_two u), eq_planePoint (hc.apply_two w), (hsub hu).2, (hsub hw).2]
      exact congrArg _ e)
  have hmono : StrictMonoOn (fun u => c u 1) (Icc 0 v) := by
    refine ((continuous_cap hc 1).continuousOn.strictMonoOn_of_injOn_Icc' hv0.le hinj).resolve_right
      fun ha => ?_
    have := ha ⟨le_rfl, hv0.le⟩ ⟨by norm_num, hle _ h3⟩ (by norm_num : (0 : ℝ) < 3 / 128)
    simp only [cap_zero hc, hc.eq_of_le _ le_rfl] at this
    norm_num [planePoint] at this
  refine ⟨c v 1, cap_bounds hc hmem.1, ?_⟩
  -- right after the side the cap still rises
  have hd0 : deriv c v 0 = 0 := by
    have h1 := (hasDerivAt_cap hc 0 v).hasDerivWithinAt (s := Icc 0 v)
    have h2 : HasDerivWithinAt (fun u => c u 0) 0 (Icc 0 v) v :=
      (hasDerivWithinAt_const v (Icc 0 v) (-1 : ℝ)).congr (fun u hu => (hsub hu).2) hmem.2
    exact (uniqueDiffOn_Icc hv0 v ⟨hv0.le, le_rfl⟩).eq_deriv _ h1 h2
  have hd2 : deriv c v 2 = 0 :=
    (hasDerivAt_cap hc 2 v).unique (by simpa [hc.apply_two] using hasDerivAt_const v (0 : ℝ))
  have hd1 : 0 < deriv c v 1 := by
    refine lt_of_le_of_ne ?_ fun e => hc.deriv_ne_zero v ?_
    · rw [← ((hasDerivAt_cap hc 1 v).hasDerivWithinAt (s := Icc 0 v)).derivWithin
        (uniqueDiffOn_Icc hv0 v ⟨hv0.le, le_rfl⟩)]
      exact hmono.monotoneOn.derivWithin_nonneg
    · ext k
      fin_cases k
      exacts [hd0, e.symm, hd2]
  have hrise : ∀ᶠ u in 𝓝[>] v, c v 1 ≤ c u 1 := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_cap hc 1 v)).mono_left
      (nhdsGT_le_nhdsNE v)).eventually_const_lt hd1
    filter_upwards [h1, self_mem_nhdsWithin] with u hu huv
    rw [slope_def_field] at hu
    have := (div_pos_iff_of_pos_right (sub_pos.2 huv)).1 hu
    linarith
  obtain ⟨w, ⟨hw, hw1⟩, hw'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hv1).1 hrise
  -- it does not go beyond the side afterwards
  have hpos : ∀ u ∈ Icc (0 : ℝ) (1 / 16), v < u → -1 < c u 0 := fun u hu huv => by
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hu.2 (continuous_cap hc 0).continuousOn
      (show (-1 : ℝ) ∈ Icc (c u 0) (c (1 / 16) 0) from
        ⟨not_lt.1 hn, by rw [cap_end hc, (planePoint_apply _ _).1]; norm_num⟩)
    exact (hle x ⟨⟨hu.1.trans hx.1, hx.2⟩, hx'⟩).not_gt (huv.trans_le hx.1)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hw1)
    (continuous_cap hc 0).continuousOn
  refine ⟨c m 0 + 1, by linarith [hpos m ⟨by linarith [hm.1], hm.2⟩ (hw.trans_le hm.1)],
    fun y => ⟨?_, fun hy => ?_⟩, fun u hu hne => ?_⟩
  · rintro ⟨u, hu, e⟩
    have hu' : u ∈ A := ⟨hu, by rw [e, (planePoint_apply _ _).1]⟩
    rw [← (planePoint_apply (-1) y).2.1, ← e]
    exact ⟨(cap_bounds hc hu).1, hmono.monotoneOn ⟨hu.1, hle u hu'⟩ ⟨hv0.le, le_rfl⟩ (hle u hu')⟩
  · obtain ⟨u, hu, e⟩ := intermediate_value_Icc hv0.le (continuous_cap hc 1).continuousOn
      (show y ∈ Icc (c 0 1) (c v 1) by rwa [cap_zero hc, (planePoint_apply _ _).2.1])
    exact ⟨u, (hsub hu).1, by rw [eq_planePoint (hc.apply_two u), (hsub hu).2, ← e]⟩
  · have huv : v < u := not_le.1 fun h => hne (hsub ⟨hu.1, h⟩).2
    refine ⟨hpos u hu huv, fun hlt => hw' ⟨huv, not_le.1 fun h => ?_⟩⟩
    have := hmin ⟨h, hu.2⟩
    simp only [mem_ofPred_eq] at this
    linarith

theorem contDiff_reflect :
    ContDiff ℝ ∞ fun u => planePoint (-(c (1 / 16 - u) 0)) (c (1 / 16 - u) 1) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun u => c (1 / 16 - u) k := fun k =>
    (contDiff_euclidean.1 hc.contDiff k).comp (contDiff_const.sub contDiff_id)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [(h 0).neg, h 1, contDiff_const]

/-- A cap run through backwards and reflected in the middle of the band is a cap. -/
theorem isBandCap_reflect :
    IsBandCap fun u => planePoint (-(c (1 / 16 - u) 0)) (c (1 / 16 - u) 1) where
  contDiff := contDiff_reflect hc
  deriv_ne_zero u e := by
    have hf := ((contDiff_reflect hc).differentiable (by simp) u).hasDerivAt
    rw [e] at hf
    have hk : ∀ k : Fin 3, HasDerivAt
        (fun u => planePoint (-(c (1 / 16 - u) 0)) (c (1 / 16 - u) 1) k) 0 u := fun k => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u hf
    have h : ∀ k : Fin 3, HasDerivAt (fun u => c (1 / 16 - u) k) (deriv c (1 / 16 - u) k * -1) u :=
      fun k => (hasDerivAt_cap hc k (1 / 16 - u)).comp u ((hasDerivAt_id u).const_sub _)
    refine hc.deriv_ne_zero (1 / 16 - u) ?_
    ext k
    fin_cases k
    · change deriv c (1 / 16 - u) 0 = 0
      linarith [(h 0).fun_neg.unique (by simpa only [planePoint_apply] using hk 0)]
    · change deriv c (1 / 16 - u) 1 = 0
      linarith [(h 1).unique (by simpa only [planePoint_apply] using hk 1)]
    · exact (hasDerivAt_cap hc 2 _).unique
        (by simpa [hc.apply_two] using hasDerivAt_const (1 / 16 - u) (0 : ℝ))
  eq_of_le u hu := by
    rw [hc.eq_of_ge (1 / 16 - u) (by linarith)]
    simp [planePoint]
    ring
  eq_of_ge u hu := by
    rw [hc.eq_of_le (1 / 16 - u) (by linarith)]
    simp [planePoint]
    ring
  apply_two u := (planePoint_apply _ _).2.2
  bounds u hu := by
    have hu' : 1 / 16 - u ∈ Icc (0 : ℝ) (1 / 16) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [planePoint_apply]
    refine ⟨?_, (cap_bounds hc hu').1, (cap_bounds hc hu').2, fun h => ?_⟩
    · rcases hu'.2.eq_or_lt with e | hlt
      · rw [e, cap_end hc, (planePoint_apply _ _).1]
        norm_num
      · rw [abs_neg]
        exact (hc.bounds _ ⟨hu'.1, hlt⟩).1
    · rcases hu'.2.eq_or_lt with e | hlt
      · rw [e, cap_end hc, (planePoint_apply _ _).1]
      · have h0 := (hc.bounds _ ⟨hu'.1, hlt⟩).2.2.2 h
        have := injOn_cap hc hu' (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 16) by norm_num) (by
          rw [eq_planePoint (hc.apply_two _), h0, h, cap_zero hc])
        linarith [hu.2]
  injOn u hu v hv e := by
    obtain ⟨e0, e1⟩ := planePoint_inj.1 e
    have := injOn_cap hc (show 1 / 16 - u ∈ Icc (0 : ℝ) (1 / 16) from
      ⟨by linarith [hu.2], by linarith [hu.1]⟩) (show 1 / 16 - v ∈ Icc (0 : ℝ) (1 / 16) from
      ⟨by linarith [hv.2], by linarith [hv.1]⟩) (by
        rw [eq_planePoint (hc.apply_two _), eq_planePoint (hc.apply_two (1 / 16 - v)), e1,
          neg_injective e0])
    linarith

end Cap

/-- If the heights at which a cap meets each side of the band are intervals, then the cap follows
each side in one piece. -/
theorem followsSides_of_ordConnected (hc : IsBandCap c)
    (h : ∀ x : ℝ, |x| = 1 →
      {y | ∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint x y}.OrdConnected) : FollowsSides c := by
  have key : ∀ x : ℝ, |x| = 1 →
      {u ∈ Icc (0 : ℝ) (1 / 16) | c u 0 = x}.OrdConnected := fun x hx => by
    set A := {u ∈ Icc (0 : ℝ) (1 / 16) | c u 0 = x}
    have hA : IsCompact A := isCompact_Icc.inter_right
      (isClosed_eq (continuous_cap hc 0) continuous_const)
    have := isCompact_iff_compactSpace.1 hA
    have hg : Topology.IsClosedEmbedding fun u : A => c u 1 :=
      ((continuous_cap hc 1).comp continuous_subtype_val).isClosedEmbedding fun u v e =>
        Subtype.ext (injOn_cap hc u.2.1 v.2.1 (by
          rw [eq_planePoint (hc.apply_two u), eq_planePoint (hc.apply_two v), u.2.2, v.2.2]
          exact congrArg _ e))
    have hr : range (fun u : A => c u 1) =
        {y | ∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint x y} := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, u.2.1, by rw [← u.2.2]; exact eq_planePoint (hc.apply_two u)⟩
      · rintro ⟨u, hu, e⟩
        exact ⟨⟨u, hu, by rw [e, (planePoint_apply _ _).1]⟩, by simp [e, planePoint_apply]⟩
    have hp := (h x hx).isPreconnected
    rw [← hr, ← image_univ, hg.isInducing.isPreconnected_image] at hp
    exact (isPreconnected_iff_preconnectedSpace.2 ⟨hp⟩).ordConnected
  exact ⟨key (-1) (by simp), key 1 (by simp)⟩

/-- **The lower edge of the band.**  A cap that follows each side of the band in one piece runs
between the sides above the graph of a smooth function, whose values at the sides are the heights at
which the cap leaves them. -/
theorem FollowsSides.exists_edge (h : FollowsSides c) (hc : IsBandCap c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, f s ∈ Icc (-1 : ℝ) (-(1 / 2))) ∧
      (∀ y, (∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint (-1) y) ↔ y ∈ Icc (-1) (f 0)) ∧
      (∀ y, (∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint 1 y) ↔ y ∈ Icc (-1) (f 1)) ∧
      ∀ u ∈ Icc (0 : ℝ) (1 / 16), |c u 0| ≤ 1 ∧ (|c u 0| < 1 → f ((c u 0 + 1) / 2) ≤ c u 1) := by
  obtain ⟨y₀, hy₀, δ₀, hδ₀, hl, hl'⟩ := exists_exit hc h.1
  obtain ⟨y₁, hy₁, δ₁, hδ₁, hr, hr'⟩ := exists_exit (isBandCap_reflect hc) (by
    convert h.2.preimage_anti (f := fun u : ℝ => 1 / 16 - u) (fun u v huv => sub_le_sub_left huv _)
      using 1
    ext u
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, planePoint_apply, neg_inj]
    constructor <;> rintro ⟨⟨h0, h1⟩, h2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h2⟩)
  have hsymm : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) (1 / 16) → 1 / 16 - u ∈ Icc (0 : ℝ) (1 / 16) :=
    fun hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  set δ := min (min δ₀ δ₁) 1 / 2 with hδ
  have hδp : 0 < δ := half_pos (lt_min (lt_min hδ₀ hδ₁) one_pos)
  have hδ1 : δ ≤ 1 / 2 := by linarith [min_le_right (min δ₀ δ₁) 1]
  have hδ2 : 2 * δ ≤ δ₀ ∧ 2 * δ ≤ δ₁ := by
    have := min_le_left (min δ₀ δ₁) 1
    exact ⟨by linarith [min_le_left δ₀ δ₁], by linarith [min_le_right δ₀ δ₁]⟩
  set f : ℝ → ℝ := fun s => -1 + (y₀ + 1) * (1 - smoothTransition (s / δ)) +
    (y₁ + 1) * (1 - smoothTransition ((1 - s) / δ)) with hf
  -- the two steps of the function do not overlap
  have hstep : ∀ s, δ ≤ s → smoothTransition (s / δ) = 1 := fun s hs =>
    smoothTransition.one_of_one_le ((one_le_div hδp).2 hs)
  have hmul : ∀ {a t : ℝ}, 0 ≤ a →
      0 ≤ a * (1 - smoothTransition t) ∧ a * (1 - smoothTransition t) ≤ a :=
    fun {a t} ha => ⟨mul_nonneg ha (by linarith [smoothTransition.le_one t]),
      mul_le_of_le_one_right ha (by linarith [smoothTransition.nonneg t])⟩
  have hle : ∀ s, s ≤ 1 - δ → -1 ≤ f s ∧ f s ≤ y₀ := fun s hs => by
    have := hmul (t := s / δ) (show 0 ≤ y₀ + 1 by linarith [hy₀.1])
    simp only [hf, hstep (1 - s) (by linarith)]
    constructor <;> linarith
  have hle' : ∀ s, δ ≤ s → -1 ≤ f s ∧ f s ≤ y₁ := fun s hs => by
    have := hmul (t := (1 - s) / δ) (show 0 ≤ y₁ + 1 by linarith [hy₁.1])
    simp only [hf, hstep s hs]
    constructor <;> linarith
  have hf0 : f 0 = y₀ := by
    simp only [hf, hstep (1 - 0) (by linarith), zero_div, smoothTransition.zero]
    ring
  have hf1 : f 1 = y₁ := by
    simp only [hf, hstep 1 (by linarith), sub_self, zero_div, smoothTransition.zero]
    ring
  refine ⟨f, ?_, fun s => ?_, by rwa [hf0], fun y => ?_, fun u hu => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_const.sub
      (smoothTransition.contDiff.comp (contDiff_id.div_const _))))).add (contDiff_const.mul
        (contDiff_const.sub (smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const _))))
  · rcases le_total s (1 / 2) with hs | hs
    · exact ⟨(hle s (by linarith)).1, (hle s (by linarith)).2.trans hy₀.2⟩
    · exact ⟨(hle' s (by linarith)).1, (hle' s (by linarith)).2.trans hy₁.2⟩
  · rw [hf1, ← hr]
    constructor
    · rintro ⟨u, hu, e⟩
      exact ⟨1 / 16 - u, hsymm hu, by simp [e, planePoint_apply]⟩
    · rintro ⟨u, hu, e⟩
      obtain ⟨e0, e1⟩ := planePoint_inj.1 e
      exact ⟨1 / 16 - u, hsymm hu, by
        rw [eq_planePoint (hc.apply_two _), neg_injective e0, e1]⟩
  · have h0 : c u 0 ≠ -1 → -1 < c u 0 ∧ (c u 0 < -1 + δ₀ → y₀ ≤ c u 1) := hl' u hu
    have h1 : c u 0 ≠ 1 → c u 0 < 1 ∧ (1 - δ₁ < c u 0 → y₁ ≤ c u 1) := fun hne => by
      have := hr' (1 / 16 - u) (hsymm hu)
      simp only [planePoint_apply, sub_sub_cancel, ne_eq, neg_inj] at this
      exact ⟨by linarith [(this hne).1], fun h => (this hne).2 (by linarith)⟩
    refine ⟨abs_le.2 ⟨?_, ?_⟩, fun hlt => ?_⟩
    · by_cases e : c u 0 = -1
      exacts [e.ge, (h0 e).1.le]
    · by_cases e : c u 0 = 1
      exacts [e.le, (h1 e).1.le]
    · obtain ⟨l, r⟩ := abs_lt.1 hlt
      rcases lt_or_ge ((c u 0 + 1) / 2) δ with hs | hs
      · exact (hle _ (by linarith)).2.trans ((h0 l.ne').2 (by linarith))
      rcases lt_or_ge (1 - δ) ((c u 0 + 1) / 2) with hs' | hs'
      · exact (hle' _ hs).2.trans ((h1 r.ne).2 (by linarith))
      · have : f ((c u 0 + 1) / 2) = -1 := by
          simp only [hf, hstep _ hs, hstep (1 - (c u 0 + 1) / 2) (by linarith)]
          ring
        rw [this]
        exact (cap_bounds hc hu).1

end Published2.Links.Kirby

end
