/-
Thin ribbons about loops that cross two families of circles once are free pages.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.DualFamily
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.FreePage
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.Proofs.RibbonStrip
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage

/-!
# Thin ribbons are free pages

Some loops at a point of a closed surface cross the circles of two families once each, at their
middles.  Then each thin ribbon about the loops is a free page of the surface with these circles,
whose strips are the ones about the middles.

## Main results

* `FurtherProofs.ContactClass.IsLoopSystem.eventually_isFreePage`: ribbons are free pages.
-/

open Set Function Filter Topology FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {κ : Type*} {d : ℕ} {g : κ → ℝ → S}
  {w : S} {χ : ℂ → S} {r : κ × Bool → ℂ} {T : κ → ℝ × ℝ → S} {j : κ → Fin d} {c : κ → ℝ}
  {a b : Fin d → Circle → S} {V : Set S} {ε ρ : ℝ} {f : S → ℝ}

namespace IsLoopSystem

variable (h : IsLoopSystem (E := ℂ) g w χ r T)

include h in
/-- **The way to the edge.**  Beside two sets that cross the loops at their middles only, the vertex
reaches the edge of each thin ribbon. -/
theorem eventually_exists_joinedIn [T2Space S] [Nonempty κ] {m n : κ → ℝ} {A B : Set S}
    (hA : IsLoopCut g T m A) (hB : IsLoopCut g T n B)
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) V ε ρ f) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p ∈ closure {x ∈ V | f x ≤ t}ᶜ,
      JoinedIn ({x ∈ V | f x ≤ t} \ (A ∪ B)) w p := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨q, hq, hqk⟩ := h.exists_apply_half k
  obtain ⟨Φ, hΦ, hΦT⟩ := h.isLocalDiffeomorphAt_strip k
  have h1 : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), (T k p ∈ A ↔ p.2 = m k * (p.1 - 1 / 2)) ∧
      (T k p ∈ B ↔ p.2 = n k * (p.1 - 1 / 2)) ∧ p ∈ Φ.source ∧ T k p ∈ V ∧
      f (T k p) = |p.1 - 1 / 2| := by
    filter_upwards [hA.eventually_mem_iff k, hB.eventually_mem_iff k,
      Φ.open_source.mem_nhds hΦ, prod_mem_nhds (Icc_mem_nhds (show 1 / 2 - ρ < 1 / 2 from
          sub_lt_self _ hρ)
        (show 1 / 2 < 1 / 2 + ρ from lt_add_of_pos_right _ hρ))
            (Icc_mem_nhds (neg_lt_zero.2 hρ) hρ)]
      with p h1 h2 h3 h4 using ⟨h1, h2, h3, hf.apply_square k p h4⟩
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 h1
  -- a point of the leg before the middle
  obtain ⟨u, s, hu, hu0, hs, hsδ⟩ : ∃ u s : ℝ, g k (1 / 2 + u) = T k (1 / 2, s) ∧
      u ∈ Ioo (-(1 / 2)) 0 ∧ 0 < |s| ∧ |s| < δ := by
    have h2 : ∀ᶠ u in 𝓝[<] (0 : ℝ), g k (1 / 2 + u) = T k (1 / 2, q * u) ∧ |q * u| < δ :=
      nhdsWithin_le_nhds (hqk.and ((by fun_prop : Continuous fun u : ℝ =>
        |q * u|).continuousAt.eventually_lt_const (by simpa)))
    obtain ⟨u, hu, hu0⟩ := (h2.and (Ioo_mem_nhdsLT (by norm_num : -(1 / 2 : ℝ) < 0))).exists
    exact ⟨u, q * u, hu.1, hu0, abs_pos.2 (mul_neg_of_pos_of_neg hq hu0.2).ne, hu.2⟩
  -- a point beside it
  obtain ⟨x, hx, hxδ, hxm, hxn⟩ : ∃ x > 0, x < δ ∧ |m k| * x < |s| ∧ |n k| * x < |s| := by
    have h2 : ∀ a : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), a * x < |s| := fun a =>
      (by fun_prop : Continuous fun x : ℝ => a * x).continuousAt.eventually_lt_const
        (by simpa only [mul_zero] using hs)
    exact (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((gt_mem_nhds hδ).and
      ((h2 |m k|).and (h2 |n k|))))).exists (f := 𝓝[>] (0 : ℝ))
  have hline : ∀ τ ∈ Icc (0 : ℝ) 1, T k (1 / 2 + τ * x, s) ∉ A ∪ B ∧
      (1 / 2 + τ * x, s) ∈ Φ.source ∧ T k (1 / 2 + τ * x, s) ∈ V ∧
      f (T k (1 / 2 + τ * x, s)) = τ * x := by
    intro τ hτ
    have h0 := mul_nonneg hτ.1 hx.le
    have h2 : τ * x ≤ x := mul_le_of_le_one_left hx.le hτ.2
    have h3 : ∀ a : ℝ, |a| * x < |s| → s ≠ a * (τ * x) := fun a ha he => by
      have h4 := congrArg abs he
      rw [abs_mul, abs_of_nonneg h0] at h4
      exact ((mul_le_mul_of_nonneg_left h2 (abs_nonneg a)).trans_lt ha).ne' h4
    obtain ⟨hA', hB', h4, h5, h6⟩ := hδp (y := (1 / 2 + τ * x, s)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, add_sub_cancel_left,
        abs_of_nonneg h0]
      exact ⟨h2.trans_lt hxδ, hsδ⟩)
    rw [add_sub_cancel_left] at hA' hB' h6
    exact ⟨fun h7 => h7.elim (fun h7 => h3 _ hxm (hA'.1 h7)) fun h7 => h3 _ hxn (hB'.1 h7), h4, h5,
      h6.trans (abs_of_nonneg h0)⟩
  have hj : JoinedIn (A ∪ B)ᶜ w (T k (1 / 2 + x, s)) := by
    refine JoinedIn.trans (y := g k (1 / 2 + u)) (JoinedIn.ofLine
      (f := fun τ => g k (τ * (1 / 2 + u))) ((h.contMDiff k).continuous.comp
        (by fun_prop)).continuousOn (by simp [h.apply_zero]) (by simp) ?_)
      (JoinedIn.ofLine (f := fun τ => T k (1 / 2 + τ * x, s)) ?_ (by rw [hu]; simp) (by simp) ?_)
    · rintro _ ⟨τ, hτ, rfl⟩ hτ'
      have h2 : τ * (1 / 2 + u) ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [hτ.1, hτ.2, hu0.1, hu0.2]
      have h3 := hτ'.elim (hA.eq_half k _ h2) (hB.eq_half k _ h2)
      nlinarith [hτ.1, hτ.2, hu0.1, hu0.2]
    · exact (Φ.toOpenPartialHomeomorph.continuousOn.congr hΦT).comp (by fun_prop)
        fun τ hτ => (hline τ hτ).2.1
    · rintro _ ⟨τ, hτ, rfl⟩
      exact (hline τ hτ).1
  have hwΓ : w ∈ ⋃ k, g k '' Icc 0 1 := mem_iUnion.2 ⟨k, 0, by simp, h.apply_zero k⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hx hε)] with t ht
  have hx1 := hline 1 (by simp)
  rw [one_mul] at hx1
  exact exists_joinedIn_of_notMem (hf.isClosed_le (ht.2.le.trans (min_le_right _ _))) hj
    ⟨hf.subset hwΓ, ((hf.eq_zero_iff w (hf.subset hwΓ)).2 hwΓ).trans_le ht.1.le⟩
    fun h2 => (hx1.2.2.2.symm.trans_le h2.2).not_gt (ht.2.trans_le (min_le_left _ _))

/-- **Thin ribbons are free pages** for two families of circles that cross the loops once. -/
theorem eventually_isFreePage [RiemannSurface S] [CompactSpace S] [Finite κ] [Nonempty κ]
    (h : IsLoopSystem (E := ℂ) g w χ r T)
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) V ε ρ f) (hρ : 0 < ρ) (hε : 0 < ε)
    (ha : IsDualFamily g T j c a) (hb : IsDualFamily g T j 0 b) (hc : ∀ k, 0 < c k)
    (hT : ∀ k, HasLocalDegree (fun z : ℂ => T k (z.re, z.im)) (1 / 2) 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ G : Fin d → ℂ → S, (∀ k, G (j k) = ribbonStrip (T k) (c k) t) →
      IsFreePage a b w (range j) {x ∈ V | f x < t} G := by
  obtain ⟨φ, R, hφ, hφT, -⟩ := h.exists_isCrossing hf hρ hε (hb.isLoopCut h)
  replace hφT : ∀ k, ∀ p ∈ middleSquare R, φ k p = T k p := fun k p hp => by
    simpa using hφT k p hp
  have hw : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T k p ≠ w := fun k =>
    (h.isLocalDiffeomorphAt_strip k).contMDiffAt.continuousAt.eventually_ne
      (h.apply_half k ▸ h.apply_ne (by norm_num))
  obtain ⟨δ, hδw, hδR⟩ := ((eventually_all.2 fun k => eventually_middleSquare_subset (hw k)).and
    (Ioo_mem_nhdsGT hφ.pos)).exists
  have hcδ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, c k * t < δ := eventually_all.2 fun k =>
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ =>
      c k * t).continuousAt.eventually_lt_const (by simpa using hδR.1))
  filter_upwards [hcδ, ha.eventually_inter_eq h hf hρ hε, hb.eventually_inter_eq h hf hρ hε,
    ha.eventually_not_subset hf, hb.eventually_not_subset hf,
    h.eventually_isPreconnected_diff hf hρ hε (hb.isLoopCut h),
    h.eventually_isPreconnected_compl hf hρ hε (ha.isLoopCut h) ha.isPreconnected_compl
      (ha.isPreconnected_compl_union h),
    h.eventually_isPreconnected_compl hf hρ hε (hb.isLoopCut h) hb.isPreconnected_compl
      (hb.isPreconnected_compl_union h),
    h.eventually_exists_joinedIn (ha.isLoopCut h) (hb.isLoopCut h) hf hρ hε,
    Ioo_mem_nhdsGT (lt_min hδR.1 hε)] with t hcδ hat hbt has hbs hQ haK hbK hj ht G hG
  have hclo : closure {x ∈ V | f x < t} = {x ∈ V | f x ≤ t} :=
    hf.closure_eq ht.1 (ht.2.le.trans (min_le_right _ _))
  -- the strips
  have hqδ : ∀ k, ∀ z ∈ closedStrip,
      (1 / 2 + t * (2 * z.re - 1), c k * t * z.im) ∈ middleSquare δ := fun k z hz => by
    have h1 : |2 * z.re - 1| ≤ 1 := abs_le.2 ⟨by linarith [hz.1.1], sub_le_iff_le_add.2
        ((two_mul _).trans_le (add_le_add hz.1.2 hz.1.2))⟩
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right ht.1.le h1).trans (ht.2.le.trans (min_le_left _ _))
    · rw [abs_mul, abs_of_pos (mul_pos (hc k) ht.1)]
      exact (mul_le_of_le_one_right (mul_pos (hc k) ht.1).le (abs_le.2 hz.2)).trans (hcδ k).le
  have hq : ∀ k, ∀ z ∈ closedStrip,
      (1 / 2 + t * (2 * z.re - 1), c k * t * z.im) ∈ middleSquare R := fun k z hz =>
    (hqδ k z hz).imp (fun h1 => h1.trans hδR.2.le) fun h1 => h1.trans hδR.2.le
  have hGφ : ∀ k, ∀ z ∈ closedStrip, G (j k) z =
      φ k (1 / 2 + t * (2 * z.re - 1), c k * t * z.im) := fun k z hz => by
    rw [hφT k _ (hq k z hz), hG]
    rfl
  have hGeq : ∀ k l, ∀ z ∈ closedStrip, ∀ z' ∈ closedStrip, G (j k) z = G (j l) z' →
      k = l ∧ z = z' := fun k l z hz z' hz' he => by
    rw [hGφ k z hz, hGφ l z' hz'] at he
    obtain ⟨rfl, h1⟩ := hφ.eq_of_eq k l _ (hq k z hz) _ (hq l z' hz') he
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    have h4 := mul_left_cancel₀ ht.1.ne' (add_left_cancel h2)
    exact ⟨rfl, Complex.ext (by linarith) (mul_left_cancel₀ (mul_pos (hc k) ht.1).ne' h3)⟩
  have hGQ : ∀ k, ∀ z ∈ closedStrip, G (j k) z ∈ V ∧ f (G (j k) z) = t * |2 * z.re - 1| :=
    fun k z hz => by
    have h1 := hφ.apply_square k _ (hq k z hz)
    rw [hGφ k z hz]
    refine ⟨h1.1, h1.2.trans ?_⟩
    simp [abs_mul, abs_of_pos ht.1]
  have hQK : {x ∈ V | f x < t} ⊆ {x ∈ V | f x ≤ t} := fun x hx => ⟨hx.1, hx.2.le⟩
  -- the circles in the ribbon
  have hline : ∀ {m : κ → ℝ} {a : Fin d → Circle → S} {μ : ℝ}, μ ∈ Icc (0 : ℝ) 1 →
      (∀ k, m k = c k * μ) → (∀ k, range (a (j k)) ∩ {x ∈ V | f x ≤ t} =
        (fun s => T k (1 / 2 + s, m k * s)) '' Icc (-t) t) →
      ∀ k, range (a (j k)) ∩ {x ∈ V | f x < t} =
        G (j k) '' {z ∈ closedStrip | z.im = μ * (2 * z.re - 1)} ∩ {x ∈ V | f x < t} := by
    intro m a μ hμ hm h1 k
    have h2 : range (a (j k)) ∩ {x ∈ V | f x < t} =
        range (a (j k)) ∩ {x ∈ V | f x ≤ t} ∩ {x ∈ V | f x < t} := by
      rw [inter_assoc, inter_eq_right.2 hQK]
    rw [h2, h1, hG, ribbonStrip_image_line _ _ ht.1 hμ, ← hm]
  have hinter : ∀ {a : Fin d → Circle → S} {μ : ℝ}, μ ∈ Icc (0 : ℝ) 1 →
      (∀ k, range (a (j k)) ∩ {x ∈ V | f x ≤ t} =
        (fun s => T k (1 / 2 + s, c k * μ * s)) '' Icc (-t) t) →
      (∀ i ∉ range j, Disjoint (range (a i)) {x ∈ V | f x ≤ t}) → ∀ i,
      range (a i) ∩ closure {x ∈ V | f x < t} ⊆ closure (range (a i) ∩ {x ∈ V | f x < t}) := by
    intro a μ hμ h1 h2 i
    rw [hclo]
    by_cases hi : i ∈ range j
    · obtain ⟨k, rfl⟩ := hi
      have hsq : ∀ s ∈ Icc (-t) t, (1 / 2 + s, c k * μ * s) ∈ middleSquare R := fun s hs => by
        have h3 : |s| ≤ t := abs_le.2 hs
        refine ⟨?_, ?_⟩
        · rw [add_sub_cancel_left]
          exact h3.trans ((ht.2.le.trans (min_le_left _ _)).trans hδR.2.le)
        · rw [abs_mul, abs_mul, abs_of_pos (hc k), abs_of_nonneg hμ.1]
          exact (mul_le_mul (mul_le_of_le_one_right (hc k).le hμ.2) h3 (abs_nonneg s)
            (hc k).le).trans ((hcδ k).le.trans hδR.2.le)
      have hcont : ContinuousOn (fun s => T k (1 / 2 + s, c k * μ * s)) (closure (Ioo (-t) t)) := by
        rw [closure_Ioo ((neg_lt_self ht.1).ne)]
        exact (((φ k).continuousOn.mono (hφ.subset_source k)).comp (by fun_prop) hsq).congr
          fun s hs => (hφT k _ (hsq s hs)).symm
      rw [h1, ← closure_Ioo ((neg_lt_self ht.1).ne)]
      refine hcont.image_closure.trans (closure_mono ?_)
      rintro _ ⟨s, hs, rfl⟩
      have h3 := hsq s (Ioo_subset_Icc_self hs)
      have h4 := hφ.apply_square k _ h3
      rw [hφT k _ h3, add_sub_cancel_left] at h4
      exact ⟨((h1 k).ge ⟨s, Ioo_subset_Icc_self hs, rfl⟩).1, h4.1, h4.2.trans_lt (abs_lt.2 hs)⟩
    · rw [(h2 i hi).inter_eq]
      exact empty_subset _
  have hat' : ∀ k, range (a (j k)) ∩ {x ∈ V | f x ≤ t} =
      (fun s => T k (1 / 2 + s, c k * 1 * s)) '' Icc (-t) t := by simpa using hat.1
  have hbt' : ∀ k, range (b (j k)) ∩ {x ∈ V | f x ≤ t} =
      (fun s => T k (1 / 2 + s, c k * 0 * s)) '' Icc (-t) t := by simpa using hbt.1
  have hmid : ∀ k, range (b (j k)) ∩ {x ∈ V | f x < t} =
      G (j k) '' midLine ∩ {x ∈ V | f x < t} := by
    have h1 := hline (m := fun k => c k * 0) (left_mem_Icc.2 zero_le_one) (fun k => rfl) hbt'
    simp only [zero_mul] at h1
    exact h1
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hwΓ : w ∈ ⋃ k, g k '' Icc 0 1 := mem_iUnion.2 ⟨k₀, 0, by simp, h.apply_zero k₀⟩
  refine
  { isOpen := hf.isOpen.inter (isOpen_Iio.preimage hf.continuous : IsOpen (f ⁻¹' Iio t))
    continuousOn := ?_
    injOn := ?_
    disjoint := ?_
    mem_iff := ?_
    hasLocalDegree := ?_
    isPreconnected := ?_
    lower := ?_
    upper := ?_
    other := fun i hi => disjoint_union_left.2
      ⟨(hat.2 i hi).mono_right hQK, (hbt.2 i hi).mono_right hQK⟩
    basepoint_mem := ⟨hf.subset hwΓ, ((hf.eq_zero_iff w (hf.subset hwΓ)).2 hwΓ).trans_lt ht.1⟩
    basepoint_notMem := ?_
    lower_inter := hinter (right_mem_Icc.2 zero_le_one) hat' hat.2
    upper_inter := hinter (left_mem_Icc.2 zero_le_one) hbt' hbt.2
    isPreconnected_lower := hclo ▸ haK
    isPreconnected_upper := hclo ▸ hbK
    lower_notSubset := hclo ▸ has
    upper_notSubset := hclo ▸ hbs
    exists_joinedIn := hclo ▸ hj }
  · rintro _ ⟨k, rfl⟩
    exact (((φ k).continuousOn.mono (hφ.subset_source k)).comp (by fun_prop) (hq k)).congr
      fun z hz => hGφ k z hz
  · rintro _ ⟨k, rfl⟩ z hz z' hz' he
    exact (hGeq k k z hz z' hz' he).2
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact hkl (congrArg j (hGeq l k z' hz' z hz he).1.symm)
  · rintro _ ⟨k, rfl⟩ z hz
    obtain ⟨h1, h2⟩ := hGQ k z hz
    refine ⟨fun h3 => ?_, fun h3 => ⟨h1, ?_⟩⟩
    · have h4 := abs_lt.1 ((mul_lt_iff_lt_one_right ht.1).1 (h2.symm.trans_lt h3.2))
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · rw [h2]
      exact (mul_lt_iff_lt_one_right ht.1).2
        (abs_lt.2 ⟨by linarith [h3.1], sub_lt_iff_lt_add.2
            ((two_mul _).trans_lt (add_lt_add h3.2 h3.2))⟩)
  · rintro _ ⟨k, rfl⟩
    rw [hG]
    have hsub : {p : ℝ × ℝ | |p.1 - 1 / 2| < R ∧ |p.2| < R} ⊆ middleSquare R :=
      fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    refine hasLocalDegree_ribbonStrip (U := {p | |p.1 - 1 / 2| < R ∧ |p.2| < R})
      ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - 1 / 2|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const))
      (by simpa using hφ.pos) (((φ k).continuousOn.mono (hsub.trans (hφ.subset_source k))).congr
        fun p hp => (hφT k p (hsub hp)).symm) (fun p hp q hq' he => ?_) (hT k) (hc k) ht.1
    rw [← hφT k p (hsub hp), ← hφT k q (hsub hq')] at he
    exact (hφ.eq_of_eq k k p (hsub hp) q (hsub hq') he).2
  · convert hQ using 1
    ext x
    refine and_congr_right fun hx => not_congr ?_
    simp only [biUnion_range, mem_iUnion]
    refine ⟨fun ⟨k, hk⟩ => ⟨j k, ((hmid k).ge ⟨hk, hx⟩).1⟩, fun ⟨i, hi⟩ => ?_⟩
    by_cases hij : i ∈ range j
    · obtain ⟨k, rfl⟩ := hij
      exact ⟨k, ((hmid k).le ⟨hi, hx⟩).1⟩
    · exact absurd (hQK hx) (disjoint_left.1 (hbt.2 i hij) hi)
  · rintro _ ⟨k, rfl⟩
    simpa only [one_mul] using hline (m := fun k => c k * 1) (right_mem_Icc.2 zero_le_one)
      (fun k => rfl) hat' k
  · rintro _ ⟨k, rfl⟩
    exact hmid k
  · rintro _ ⟨k, rfl⟩ ⟨z, hz, he⟩
    rw [hG] at he
    exact hδw k (hqδ k z hz) he

end IsLoopSystem

end FurtherProofs.ContactClass
