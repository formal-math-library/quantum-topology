/-
A saddle with the way back is a tube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddlePlane
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillTubes

/-!
# A saddle and the way back

A saddle joins two strands of a link, and the way back separates them again.  The surface of both is
isotopic to that of a tube.  So the map of a saddle, followed by that of the way back, is the map of
a tube, up to sign.

## Main results

* `FurtherProofs.SingularCube.IsSurface.between`: the part of a surface between two times.
* `FurtherProofs.SingularCube.LinkGroups.exists_apply_eq_tube`: a saddle and the way back.
-/

open Set Filter Function Manifold Metric
open InstantonFloer.CubeExample
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Plane

variable {e : ℂ → ℝ × ℝ}

/-- The part of the plane in which a saddle changes is compact. -/
private theorem isCompact_core (he : IsSaddlePlane e) :
    IsCompact {z | 3 * ((e z).1 ^ 2 + (e z).2 ^ 2) ≤ 7 / 4} := by
  have h1 : IsOpenMap e := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun z => .ofBijective (fderiv ℝ e z) (LinearMap.ker_eq_bot.2 (he.bijective_fderiv z).1)
      (LinearMap.range_eq_top.2 (he.bijective_fderiv z).2)) fun z =>
        he.contDiff.contDiffAt.hasStrictFDerivAt (by simp)
  have h2 : IsCompact {p : ℝ × ℝ | 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4} := by
    refine (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
    rw [mem_ofPred_eq] at hp
    have h3 := abs_le.1 (abs_le_of_sq_le_sq (a := p.1) (b := 1) (by nlinarith [sq_nonneg p.2])
      zero_le_one)
    have h4 := abs_le.1 (abs_le_of_sq_le_sq (a := p.2) (b := 1) (by nlinarith [sq_nonneg p.1])
      zero_le_one)
    exact ⟨⟨h3.1, h4.1⟩, h3.2, h4.2⟩
  exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he.contDiff.continuous
    he.injective h1).isInducing.isCompact_preimage' h2 fun p hp => he.mem_range hp

/-- The functions of a tube and of a saddle with the way back vanish on two lines, except for a
compact set. -/
private theorem tubeFamily_eq_zero_iff (he : IsSaddlePlane e) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : ℝ × ℂ} (hx : x ∉ Icc (-2 : ℝ) 2 ×ˢ
      (bandCore ∪ {z | 3 * ((e z).1 ^ 2 + (e z).2 ^ 2) ≤ 7 / 4})) :
    tubeFamily e s x = 0 ↔ x.2.re = 0 ∨ x.2.re = 1 := by
  obtain ⟨t, z⟩ := x
  set m := z.re * (z.re - 1) with hm
  have hm0 : m = 0 ↔ z.re = 0 ∨ z.re = 1 := by rw [hm, mul_eq_zero, sub_eq_zero]
  have ht : t ∉ Icc (-2) 2 → 4 - t ^ 2 ≤ 0 := fun ht => by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht <;> nlinarith
  have h1 : t ∉ Icc (-2 : ℝ) 2 ∨ z ∉ bandCore ∧ ¬3 * ((e z).1 ^ 2 + (e z).2 ^ 2) ≤ 7 / 4 := by
    by_contra! h1
    exact hx ⟨h1.1, or_iff_not_imp_left.2 h1.2⟩
  -- the band
  set r := 2 * Real.smoothTransition (4 - t ^ 2) * (Real.smoothTransition
    (2 - (2 * z.re - 1) ^ 2 * (1 + z.im ^ 2)) * Real.smoothTransition (9 - z.im ^ 2)) with hr
  have hr0 : 0 ≤ r := mul_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  have hB : bandEquation (Real.smoothTransition (4 - t ^ 2)) z = 4 * m * (1 + z.im ^ 2) + r := by
    rw [bandEquation, hm]
    ring
  have h2 : r = 0 ∨ 0 < m := by
    rcases h1 with h1 | ⟨h1, -⟩
    · exact .inl (by rw [hr, Real.smoothTransition.zero_of_nonpos (ht h1)]; ring)
    rw [bandCore, Complex.mem_reProdIm, not_and_or, mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with (h1 | h1) | h1
    · exact .inr (mul_pos_of_neg_of_neg h1 (by linarith))
    · exact .inr (mul_pos (by linarith) (by linarith))
    · refine .inl ?_
      rw [hr, Real.smoothTransition.zero_of_nonpos (x := 9 - z.im ^ 2), mul_zero, mul_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at h1
      rcases h1 with h1 | h1 <;> nlinarith
  -- the saddle
  have h3 : chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (e z) =
      chartLevel (-1) (e z) := by
    rcases h1 with h1 | ⟨-, h1⟩
    · rw [saddleTime_of_le (by linarith [ht h1])]
    · rw [chartLevel, chartLevel, bend_of_le (by linarith), mul_zero, mul_zero]
  rw [tubeFamily, h3, hB, ← hm0]
  have h4 := he.nonneg z
  have h5 := he.chartLevel_eq_zero_iff z
  rw [← hm] at h4
  rw [← hm0] at h5
  constructor
  · refine fun h6 => by_contra fun h7 => ?_
    have h8 : 0 < m * (4 * m * (1 + z.im ^ 2) + r) := by
      have h9 : 0 < m ^ 2 * (1 + z.im ^ 2) := by positivity
      have h10 : 0 ≤ m * r := h2.elim (fun h => by rw [h, mul_zero]) fun h => mul_nonneg h.le hr0
      linarith
    have h9 := convex_Ioi (0 : ℝ) (mem_Ioi.2 h8)
      (mem_Ioi.2 (h4.lt_of_ne' (mul_ne_zero h7 (h5.not.2 h7)))) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel _ _)
    refine (mem_Ioi.1 h9).ne' ?_
    simp only [smul_eq_mul]
    linear_combination m * h6
  · intro h6
    rw [h5.2 h6, h2.resolve_right (by rw [h6]; exact lt_irrefl _), h6]
    ring

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L L' : Set Y} {D : Set (ℝ × Y)} {a b : ℝ}

/-- A surface is closed between its times. -/
private theorem IsSurface.isClosed_inter (h : IsSurface U L₀ D a b L L') :
    IsClosed (D ∩ Icc a b ×ˢ univ) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  have hpI : p ∈ Icc a b ×ˢ (univ : Set Y) :=
    closure_minimal inter_subset_right (isClosed_Icc.prod isClosed_univ) hp
  refine ⟨by_contra fun hpD => ?_, hpI⟩
  obtain ⟨g, hg, -⟩ := h.isSubmanifoldAt hpI.1
  refine mem_closure_iff_frequently.1 hp ?_
  filter_upwards [hg, hg.self_of_nhds.1.continuousAt.eventually_ne fun h0 =>
    hpD (hg.self_of_nhds.2.2 h0)] with q hq hq' using fun h => hq' (hq.2.1 h.1)

/-- **The part of a surface** between two times at which it stands still. -/
theorem IsSurface.between (h : IsSurface U L₀ D a b L L') {c d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) {M M' : Set Y} (hc : ∀ᶠ t in 𝓝 c, ∀ y, (t, y) ∈ D ↔ y ∈ M)
    (hd : ∀ᶠ t in 𝓝 d, ∀ y, (t, y) ∈ D ↔ y ∈ M') : IsSurface U L₀ D c d M M' where
  lt := hcd
  isSubmanifoldAt hp := h.isSubmanifoldAt ⟨hac.trans hp.1, hp.2.trans hdb⟩
  mem_iff hp := h.mem_iff ⟨hac.trans hp.1, hp.2.trans hdb⟩
  eventually_left := hc
  eventually_right := hd
  eq_empty {A} hA hA' hAD := by
    refine h.eq_empty hA ?_ fun p hp => ⟨(hAD hp).1, ⟨hac.trans_lt (hAD hp).2.1.1,
      (hAD hp).2.1.2.trans_le hdb⟩, trivial⟩
    have h1 : (D ∩ Icc a b ×ˢ univ) \ A = (D ∩ Icc c d ×ˢ univ) \ A ∪
        (D ∩ Icc a b ×ˢ univ) ∩ (Iic c ∪ Ici d) ×ˢ univ := by
      ext p
      have h2 : p ∈ A → p.1 ∈ Ioo c d := fun hp => (hAD hp).2.1
      simp only [Set.mem_sdiff, mem_inter_iff, mem_prod, mem_union, mem_univ, and_true, mem_Icc,
        mem_Iic, mem_Ici]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        by_cases h6 : c ≤ p.1 ∧ p.1 ≤ d
        · exact .inl ⟨⟨h3, h6⟩, h5⟩
        · exact .inr ⟨⟨h3, h4⟩, (not_and_or.1 h6).imp (fun h => (not_le.1 h).le)
            fun h => (not_le.1 h).le⟩
      · rintro (⟨⟨h3, h4⟩, h5⟩ | ⟨⟨h3, h4⟩, h5⟩)
        · exact ⟨⟨h3, hac.trans h4.1, h4.2.trans hdb⟩, h5⟩
        · exact ⟨⟨h3, h4⟩, fun h6 => h5.elim (h2 h6).1.not_ge (h2 h6).2.not_ge⟩
    rw [h1]
    exact hA'.union (h.isClosed_inter.inter ((isClosed_Iic.union isClosed_Ici).prod isClosed_univ))


variable [T2Space Y] {H : Set Y} {T : LinkGroups U L₀} {e : ℂ → ℝ × ℝ} {β : ℂ × ℝ → Y}

/-- The speed of a saddle does not matter, forwards and backwards. -/
private theorem exists_isGrowth (hβ : IsChartOff U β) {σ : ℝ} (hσ : σ * σ = 1)
    (h : IsChange β (fun z => chartLevel (-σ) (e z)) (fun z => chartLevel σ (e z)) L H) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (hlm : Monotone fun t => σ * l t)
    (hl1 : ∀ t, deriv l t = 0 → l t = -σ ∨ l t = σ) {s s' : ℝ} (has : a < s) (hsb : s' < b)
    (hls : ∀ t ≤ s, l t = -σ) (hls' : ∀ t, s' ≤ t → l t = σ)
    (hD : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, β q) ∈ D ↔ chartLevel (l t) (e q.1) = 0 ∧ q.2 = 0)
    (hD' : ∀ t ∈ Icc a b, ∀ y ∉ range β, (t, y) ∈ D ↔ y ∈ L) {m : T.Group L →+ T.Group H}
    (hm : T.IsMap D a b L H m) : ∃ n, T.IsGrowth β L H n ∧ ∃ s : ℤˣ, ∀ x, m x = s • n x := by
  have h0 (z : ℂ) : chartLevel σ (e z) - chartLevel (-σ) (e z) =
      2 * σ * bend (2 - 3 * ((e z).1 ^ 2 + (e z).2 ^ 2)) := by
    simp only [chartLevel]
    ring
  have h1 : (fun z => chartLevel (-σ) (e z)) ≤ (fun z => chartLevel σ (e z)) ∨
      (fun z => chartLevel σ (e z)) ≤ fun z => chartLevel (-σ) (e z) := by
    rcases le_total 0 σ with h1 | h1
    · exact .inl fun z => sub_nonneg.1 (by
        rw [h0]
        exact mul_nonneg (by linarith) (bend_nonneg _))
    · exact .inr fun z => sub_nonpos.1 (by
        rw [h0]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (bend_nonneg _))
  refine hm.exists_isGrowth hβ h h1 (c := fun t => (σ * l t + 1) / 2) (by fun_prop)
    (fun s t hst => ?_) (fun t ht => ?_) has hsb (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht q => (hD t ht q).trans (and_congr_left fun _ => Eq.congr_left ?_)) hD'
  · have h1 : σ * l s ≤ σ * l t := hlm hst
    show (σ * l s + 1) / 2 ≤ (σ * l t + 1) / 2
    linarith
  · have h2 : HasDerivAt (fun t => (σ * l t + 1) / 2) (σ * deriv l t / 2) t :=
      (((hl.differentiable (by simp) t).hasDerivAt.const_mul σ).add_const 1).div_const 2
    have h3 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have h4 : deriv l t = 0 := by
      have h5 := h2.deriv.symm.trans ht
      exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h5).resolve_right two_ne_zero)).resolve_left h3
    exact (hl1 t h4).imp (fun h => by rw [h]; linear_combination -(1 / 2 : ℝ) * hσ)
      fun h => by rw [h]; linear_combination (1 / 2 : ℝ) * hσ
  · rw [hls t ht]
    linear_combination -(1 / 2 : ℝ) * hσ
  · rw [hls' t ht]
    linear_combination (1 / 2 : ℝ) * hσ
  · simp only [chartLevel]
    linear_combination -(l t * bend (2 - 3 * ((e q.1).1 ^ 2 + (e q.1).2 ^ 2))) * hσ

/-- **A saddle and the way back are a tube.** -/
theorem LinkGroups.exists_apply_eq_tube (T : LinkGroups U L₀) (he : IsSaddlePlane e)
    (hβ : IsChartOff U β) (hL : ∀ p : ℂ × ℝ, β p ∈ L ↔ (p.1.re = 0 ∨ p.1.re = 1) ∧ p.2 = 0)
    (ha : a < 1 / 8) (hb : 7 / 8 < b) {m : T.Group L →+ T.Group H} (hm : T.IsMap D a b L H m)
    (hD : ∀ t ∈ Icc a b, ∀ p : ℂ × ℝ,
      (t, β p) ∈ D ↔ chartLevel (saddleTime t) (e p.1) = 0 ∧ p.2 = 0)
    (hD' : ∀ t ∈ Icc a b, ∀ y ∉ range β, (t, y) ∈ D ↔ y ∈ L) {θ : T.Group L →+ T.Group L}
    (hθ : T.IsMap (tubeSurface β L) (-3) 3 L L θ) :
    ∃ m', T.IsGrowth β H L m' ∧ ∃ s : ℤˣ, ∀ x, m' (m x) = s • θ x := by
  have he1 (t : ℝ) (z : ℂ) : tubeFamily e 1 (t, z) =
      chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (e z) := by
    rw [tubeFamily, sub_self, zero_mul, zero_add, one_mul]
  have hec := he.contDiff
  have hbc := contDiff_bend
  have hlc (c : ℝ) : ContDiff ℝ ∞ fun z => chartLevel c (e z) := by
    unfold chartLevel
    fun_prop
  have hf {c t : ℝ} (hc : ∀ᶠ r in 𝓝 t, saddleTime (1 / 8 + 3 / 4 * (4 - r ^ 2)) = c) (z : ℂ)
      (hz : chartLevel c (e z) = 0) : fderiv ℝ (fun z => chartLevel c (e z)) z ≠ 0 := fun h0 => by
    refine he.fderiv_ne_zero (s := 1) (right_mem_Icc.2 zero_le_one) (x := (t, z))
      (by rw [he1, hc.self_of_nhds, hz]) ?_
    have h1 : tubeFamily e 1 =ᶠ[𝓝 (t, z)] fun x => chartLevel c (e x.2) := by
      filter_upwards [continuousAt_fst.eventually hc] with x hx
      rw [← hx]
      exact he1 x.1 x.2
    have h2 : HasFDerivAt (fun z => chartLevel c (e z)) (0 : ℂ →L[ℝ] ℝ) z :=
      h0 ▸ ((hlc c).differentiable (by simp) z).hasFDerivAt
    rw [h1.fderiv_eq]
    exact (h2.comp (f := Prod.snd) (t, z) hasFDerivAt_snd).fderiv.trans
      (ContinuousLinearMap.zero_comp _)
  have hl {t : ℝ} (ht : 4 ≤ t ^ 2) : saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) = -1 :=
    saddleTime_of_le (by linarith)
  have hl' {t : ℝ} (ht : t ^ 2 ≤ 3) : saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) = 1 :=
    saddleTime_of_ge (by linarith)
  have hbD : b ∈ Icc a b := right_mem_Icc.2 (T.isSurface hm).lt.le
  have hDH := (T.isSurface hm).eventually_right.self_of_nhds
  have hch : IsChange β (fun z => chartLevel (-1) (e z)) (fun z => chartLevel 1 (e z)) L H :=
  { contDiff := hlc _
    contDiff' := hlc _
    fderiv_ne_zero := hf (t := 3) (by
      filter_upwards [lt_mem_nhds (by norm_num : (2 : ℝ) < 3)] with r hr using hl (by nlinarith)) _
    fderiv_ne_zero' := hf (t := 0) (by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with r hr
        using hl' (by nlinarith [hr.1, hr.2])) _
    eventuallyEq := by
      filter_upwards [(isCompact_core he).compl_mem_cocompact] with z hz
      have h1 : ¬3 * ((e z).1 ^ 2 + (e z).2 ^ 2) ≤ 7 / 4 := hz
      rw [chartLevel, chartLevel, bend_of_le (by linarith), mul_zero, mul_zero]
    mem_iff := fun p => (hL p).trans (and_congr_left fun _ => (he.chartLevel_eq_zero_iff _).symm)
    mem_iff' := fun p => by rw [← hDH, hD b hbD, saddleTime_of_ge hb.le]
    mem_iff_mem := fun {y} hy => (hD' b hbD y hy).symm.trans (hDH y) }
  -- the saddle with the way back
  let A : Set (ℝ × Y) :=
    {p | p.2 ∈ L \ range β ∨ ∃ z, β (z, 0) = p.2 ∧ tubeFamily e 1 (p.1, z) = 0}
  have hA (t : ℝ) (q : ℂ × ℝ) : (t, β q) ∈ A ↔ tubeFamily e 1 (t, q.1) = 0 ∧ q.2 = 0 := by
    constructor
    · rintro (h1 | ⟨z, hz, h1⟩)
      · exact (h1.2 (mem_range_self q)).elim
      · obtain rfl := hβ.injective hz
        exact ⟨h1, rfl⟩
    · exact fun h1 => .inr ⟨q.1, congrArg β (Prod.ext rfl h1.2.symm), h1.1⟩
  have hA' (t : ℝ) {y : Y} (hy : y ∉ range β) : (t, y) ∈ A ↔ y ∈ L :=
    ⟨fun h => h.elim And.left fun ⟨_, hz, _⟩ => (hy ⟨_, hz⟩).elim, fun h => .inl ⟨h, hy⟩⟩
  have hAL {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 2) (y : Y) : (t, y) ∈ A ↔ y ∈ L := by
    by_cases hy : y ∈ range β
    · obtain ⟨q, rfl⟩ := hy
      rw [hA, hL, tubeFamily_eq_zero_iff he (right_mem_Icc.2 zero_le_one) fun h => ht h.1]
    · exact hA' t hy
  have hAH {t : ℝ} (ht : t ^ 2 ≤ 3) (y : Y) : (t, y) ∈ A ↔ y ∈ H := by
    by_cases hy : y ∈ range β
    · obtain ⟨q, rfl⟩ := hy
      rw [hA, he1, hl' ht, hch.mem_iff']
    · exact (hA' t hy).trans (hch.mem_iff_mem hy)
  -- the tube
  have hbr : bandCore ⊆ bandRegion := fun z hz =>
    ⟨Icc_subset_Ioo (by norm_num) (by norm_num) hz.1,
      Icc_subset_Ioo (by norm_num) (by norm_num) hz.2⟩
  have he0 (t : ℝ) (z : ℂ) :
      tubeFamily e 0 (t, z) = bandEquation (Real.smoothTransition (4 - t ^ 2)) z := by
    rw [tubeFamily, sub_zero, one_mul, zero_mul, add_zero]
  have hB (t : ℝ) (q : ℂ × ℝ) :
      (t, β q) ∈ tubeSurface β L ↔ tubeFamily e 0 (t, q.1) = 0 ∧ q.2 = 0 := by
    have h1 (hq : q.1 ∉ bandRegion) := bandEquation_eq_zero_iff
      (Real.smoothTransition.nonneg (4 - t ^ 2)) fun h => hq (hbr h)
    rw [he0]
    constructor
    · rintro (⟨h2, h3⟩ | ⟨z, -, hz, h2⟩)
      · obtain ⟨h4, h5⟩ := (hL q).1 h2
        exact ⟨(h1 fun h6 => h3 ⟨q, ⟨h6, h5⟩, rfl⟩).2 h4, h5⟩
      · obtain rfl := hβ.injective hz
        exact ⟨h2, rfl⟩
    · rintro ⟨h2, h3⟩
      by_cases h4 : q.1 ∈ bandRegion
      · exact .inr ⟨q.1, h4, congrArg β (Prod.ext rfl h3.symm), h2⟩
      · exact .inl ⟨(hL q).2 ⟨(h1 h4).1 h2, h3⟩, fun ⟨p, hp, hpq⟩ =>
          h4 (hβ.injective hpq ▸ hp.1)⟩
  have hB' (t : ℝ) {y : Y} (hy : y ∉ range β) : (t, y) ∈ tubeSurface β L ↔ y ∈ L :=
    ⟨fun h => h.elim And.left fun ⟨_, _, hz, _⟩ => (hy ⟨_, hz⟩).elim,
      fun h => .inl ⟨h, fun ⟨_, _, hz⟩ => hy ⟨_, hz⟩⟩⟩
  obtain ⟨j, hj, hjA⟩ := exists_diffeomorph_of_family hβ (a := -3) (b := 3) (by norm_num)
    (contDiff_tubeFamily hec) (fun s hs x _ hx => he.fderiv_ne_zero hs hx)
    (isCompact_Icc.prod ((isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_core he)))
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _))
    (fun s hs x hx => (tubeFamily_eq_zero_iff he hs hx).trans
      (tubeFamily_eq_zero_iff he (left_mem_Icc.2 zero_le_one) hx).symm) (fun t _ => hB t)
    (fun t _ => hA t) fun t _ y hy => (hB' t hy).trans (hA' t hy).symm
  have hl3 : ∀ᶠ t in 𝓝 (-3 : ℝ), ∀ y, (t, y) ∈ A ↔ y ∈ L := by
    filter_upwards [gt_mem_nhds (by norm_num : (-3 : ℝ) < -2)] with t ht using
      hAL fun h => h.1.not_gt ht
  have hr3 : ∀ᶠ t in 𝓝 (3 : ℝ), ∀ y, (t, y) ∈ A ↔ y ∈ L := by
    filter_upwards [lt_mem_nhds (by norm_num : (2 : ℝ) < 3)] with t ht using
      hAL fun h => h.2.not_gt ht
  have hm0 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, (t, y) ∈ A ↔ y ∈ H := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht
      using hAH (by nlinarith [ht.1, ht.2])
  have hAs := (T.isSurface hθ).of_diffeomorph hl3 hr3 j hj hjA
  obtain ⟨k, hk⟩ := T.exists_isMap hAs
  obtain ⟨k₁, hk₁⟩ := T.exists_isMap (hAs.between le_rfl (by norm_num) (by norm_num) hl3 hm0)
  obtain ⟨k₂, hk₂⟩ := T.exists_isMap (hAs.between (by norm_num) (by norm_num) le_rfl hm0 hr3)
  obtain ⟨s₁, hs₁⟩ := T.exists_eq_of_diffeomorph j hθ hk hj hjA
  obtain ⟨s₂, hs₂⟩ := T.exists_apply_eq hk₁ hk₂ hk
  -- the speeds of the two halves
  let l (t : ℝ) : ℝ := saddleTime (1 / 8 + 3 / 4 * (4 - min t 0 ^ 2))
  have hl1 {t : ℝ} (ht : -1 ≤ t) : l t = 1 :=
    hl' (by nlinarith [le_min ht (by norm_num : (-1 : ℝ) ≤ 0), min_le_right t 0])
  have hl2 {t : ℝ} (ht : t < 0) : l =ᶠ[𝓝 t] fun t => saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) := by
    filter_upwards [gt_mem_nhds ht] with r hr
    simp only [l, min_eq_left hr.le]
  have hl3 {t : ℝ} (ht : t ≤ -2) : l t = -1 := hl (by rw [min_eq_left (by linarith)]; nlinarith)
  have hst := contDiff_saddleTime
  have hlc : ContDiff ℝ ∞ l := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_or_ge t 0 with ht | ht
    · exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) (hl2 ht)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by linarith : -1 < t)] with r hr using hl1 hr.le
  have hlm : Monotone l := fun s t hst => monotone_saddleTime (by
    have h1 := min_le_min_right 0 hst
    nlinarith [min_le_right s 0, min_le_right t 0])
  have hld (t : ℝ) (ht : deriv l t = 0) : l t = -1 ∨ l t = 1 := by
    rcases lt_or_ge t 0 with h1 | h1
    · have h2 : HasDerivAt (fun t : ℝ => 1 / 8 + 3 / 4 * (4 - t ^ 2)) (3 / 4 * -(2 * t)) t := by
        simpa using (((hasDerivAt_pow 2 t).const_sub 4).const_mul (3 / 4)).const_add (1 / 8)
      have h3 := ((hst.differentiable (by simp) _).hasDerivAt.comp t h2).deriv
      rw [(hl2 h1).self_of_nhds]
      rw [(hl2 h1).deriv_eq] at ht
      exact saddleTime_eq_neg_one_or_one
        ((mul_eq_zero.1 (h3.symm.trans ht)).resolve_right (by linarith))
    · exact .inr (hl1 (by linarith))
  -- the first half
  obtain ⟨n, hn, s₃, hs₃⟩ := exists_isGrowth hβ (one_mul 1) hch hst
    (fun s t h => by simpa using monotone_saddleTime h) (fun t => saddleTime_eq_neg_one_or_one)
    ha hb (fun t => saddleTime_of_le) (fun t => saddleTime_of_ge) hD hD' hm
  obtain ⟨n₁, hn₁, s₄, hs₄⟩ := exists_isGrowth hβ (one_mul 1) hch hlc
    (fun s t h => by simpa using hlm h) hld (s := -2) (s' := -1) (by norm_num) (by norm_num)
    (fun t => hl3) (fun t => hl1) (fun t ht q => by rw [hA, he1]; simp only [l, min_eq_left ht.2])
    (fun t _ y => hA' t) hk₁
  obtain ⟨s₅, hs₅⟩ := hn.exists_eq_smul hβ hn₁
  -- the second half
  obtain ⟨n₂, hn₂, s₆, hs₆⟩ := exists_isGrowth hβ (σ := -1) (by norm_num)
    (by rw [neg_neg]; exact hch.symm) (l := fun t => l (-t)) (hlc.comp contDiff_neg)
    (fun s t h => by simpa using hlm (neg_le_neg h))
    (fun t ht => by
      rw [deriv_comp_neg, neg_eq_zero] at ht
      rw [neg_neg]
      exact (hld _ ht).symm)
    (s := 1) (s' := 2) (by norm_num) (by norm_num) (fun t ht => by rw [hl1 (by linarith), neg_neg])
    (fun t ht => hl3 (by linarith))
    (fun t ht q => by
      rw [hA, he1]
      simp only [l, min_eq_left (neg_nonpos.2 ht.1), neg_sq])
    (fun t _ y hy => (hA' t hy).trans (hch.mem_iff_mem hy)) hk₂
  refine ⟨n₂, hn₂, s₃ * s₅ * s₄ * s₆ * s₂ * s₁, fun x => ?_⟩
  have h1 : m x = (s₃ * s₅ * s₄) • k₁ x := by
    rw [hs₄, hs₅, smul_smul, smul_smul, mul_assoc (s₃ * s₅), Int.units_mul_self, mul_one, mul_assoc,
      Int.units_mul_self, mul_one, hs₃]
  have h2 (y) : n₂ y = s₆ • k₂ y := by rw [hs₆, smul_smul, Int.units_mul_self, one_smul]
  rw [h1, Units.smul_def, map_zsmul, ← Units.smul_def, h2, hs₂, hs₁, smul_smul, smul_smul,
    smul_smul]

end FurtherProofs.SingularCube
