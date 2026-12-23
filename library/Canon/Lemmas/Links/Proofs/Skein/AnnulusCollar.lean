import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CoboundIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip

/-!
# An embedded closed annulus lies in an open annulus

In a Hausdorff surface, given by its plane charts and not assumed to be orientable, every
embedding of the closed annulus `Circle × [0, 1]` extends to an open embedding of `Circle × ℝ`.
A strip about a boundary circle, twisted or not, meets the annulus on one of its two sides only.
So the strip is not twisted, and its other side continues the annulus.

## Main results

* `Published.Links.AnnulusCollar.exists_outer_band`
* `Published.Links.AnnulusCollar.exists_isOpenEmbedding_extension`
-/

noncomputable section

open Set Function Topology Canon
open scoped unitInterval

namespace Published.Links.AnnulusCollar

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
/-- The interior of an embedded closed annulus is open. -/
theorem isOpen_image_interior (hY : HasPlaneCharts Y) {f : Circle × I → Y} (hf : IsEmbedding f) :
    IsOpen (f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}) := by
  let g : Circle × ℝ → Y := fun q => f (q.1, projIcc 0 1 zero_le_one q.2)
  have hg : ContinuousOn g (univ ×ˢ Ioo 0 1) := (hf.continuous.comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).continuousOn
  have hgi : InjOn g (univ ×ˢ Ioo 0 1) := by
    rintro ⟨a, s⟩ ⟨-, hs⟩ ⟨c, t⟩ ⟨-, ht⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
    refine Prod.ext h1 ?_
    simpa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs),
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)] using h2
  convert isOpen_image_of_planeCharts hasPlaneCharts_circleProdReal hY
    (isOpen_univ.prod isOpen_Ioo) hg hgi using 1
  ext y
  constructor
  · rintro ⟨⟨u, t⟩, ⟨h0, h1⟩, rfl⟩
    exact ⟨(u, t), ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 h0,
      unitInterval.lt_one_iff_ne_one.2 h1⟩, by simp [g]⟩
  · rintro ⟨⟨u, t⟩, ⟨-, h0, h1⟩, rfl⟩
    refine ⟨(u, ⟨t, h0.le, h1.le⟩), ⟨fun h => h0.ne' (congrArg Subtype.val h),
      fun h => h1.ne (congrArg Subtype.val h)⟩, ?_⟩
    simp [g, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ⟨h0, h1⟩)]

/-- Every point of the circle is `exp (2πix)` for some `x` between `-1` and `1`. -/
theorem exists_exp_eq (z : Circle) :
    ∃ x ∈ Icc (-1 : ℝ) 1, Circle.exp (2 * Real.pi * x) = z := by
  have hpi := Real.pi_pos
  refine ⟨Complex.arg z / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith [Complex.neg_pi_lt_arg (z : ℂ)]
  · rw [div_le_one (by positivity)]
    linarith [Complex.arg_le_pi (z : ℂ)]
  · rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- **The outer side of a boundary circle.** About a boundary circle of an embedded closed annulus
there is an open annulus one side of which misses the closed annulus. -/
theorem exists_outer_band (hY : HasPlaneCharts Y) {f : Circle × I → Y} (hf : IsEmbedding f)
    {W : Set Y} (hW : IsOpen W) (hfW : ∀ z, f (z, 0) ∈ W) :
    ∃ b : Circle × ℝ → Y, Continuous b ∧ Injective b ∧ range b ⊆ W ∧
      (∀ z, b (z, 0) = f (z, 0)) ∧ ∀ q, q.2 < 0 → b q ∉ range f := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hexp : ∀ {s t : ℝ}, Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) →
      ∃ n : ℤ, t = s + n := fun {s t} h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    refine ⟨-m, mul_left_cancel₀ hpi ?_⟩
    push_cast
    linarith
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := exists_curveStrip hY
    (γ := fun t => f (Circle.exp (2 * Real.pi * t), 0)) (hf.continuous.comp (by fun_prop))
    (fun t => by simp only [mul_add, mul_one, Circle.periodic_exp _])
    fun s t h => hexp (congrArg Prod.fst (hf.injective h))
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  -- a thin part of the strip
  obtain ⟨μ, hμ, hμ1, hμW⟩ : ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y, |y| ≤ μ →
      Θ (x, y) ∈ W ∧ ∀ z, Θ (x, y) ≠ f (z, 1) := by
    have h1 : IsClosed (f '' {p | p.2 = 1}) :=
      ((isClosed_singleton.preimage continuous_snd).isCompact.image hf.continuous).isClosed
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ))) ((hW.inter h1.isOpen_compl).preimage hΘ) (by
        rintro ⟨x, y⟩ ⟨-, rfl : y = 0⟩
        rw [mem_preimage, hΘ0]
        refine ⟨hfW _, ?_⟩
        rintro ⟨p, hp, h⟩
        have := congrArg Prod.snd (hf.injective h)
        exact one_ne_zero ((show p.2 = 1 from hp).symm.trans this))
    obtain ⟨μ, hμ, hμv⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hv.mem_nhds (h0 (mem_singleton 0)))
    refine ⟨min μ 1, lt_min hμ one_pos, min_le_right _ _, fun x hx y hy => ?_⟩
    have h := huv (show (x, y) ∈ u ×ˢ v from
      ⟨hu hx, hμv (mem_closedBall_zero_iff.2 (hy.trans (min_le_left _ _)))⟩)
    exact ⟨h.1, fun z hz => h.2 ⟨(z, 1), rfl, hz.symm⟩⟩
  -- each side of the strip lies in the annulus or misses it
  let side : ℝ → Set Y := fun s => (fun p : ℝ × ℝ => Θ (p.1, s * p.2)) '' (Icc (-1) 1 ×ˢ Ioc 0 μ)
  let P : Set Y := f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}
  have hcase : ∀ s : ℝ, |s| = 1 → side s ⊆ P ∨ side s ⊆ (range f)ᶜ := fun s hs => by
    refine IsPreconnected.subset_or_subset (isOpen_image_interior hY hf) hK.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range _ _)) ?_
      ((isPreconnected_Icc.prod isPreconnected_Ioc).image _ (by fun_prop))
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy0, hy⟩, rfl⟩
    have hsy : |s * y| ≤ μ := by rwa [abs_mul, hs, one_mul, abs_of_pos hy0]
    by_cases h : Θ (x, s * y) ∈ range f
    · obtain ⟨⟨z, t⟩, h⟩ := h
      refine .inl ⟨(z, t), ⟨?_, ?_⟩, h⟩
      · rintro rfl
        obtain ⟨r, -, rfl⟩ := exists_exp_eq z
        obtain ⟨n, hn⟩ := hΘi (r, 0) (x, s * y) (by simp) (hsy.trans hμ1) ((hΘ0 r).trans h)
        have h2 : s * y = 0 := by simpa using congrArg Prod.snd hn
        rcases mul_eq_zero.1 h2 with rfl | rfl
        · simp at hs
        · exact lt_irrefl _ hy0
      · rintro rfl
        exact (hμW x hx _ hsy).2 z h.symm
    · exact .inr h
  -- a small piece of the strip
  let V : Set (ℝ × ℝ) := Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-μ) μ
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hV0 : ((0 : ℝ), (0 : ℝ)) ∈ V := ⟨by norm_num, by simpa using hμ⟩
  have hΘV : InjOn Θ V := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
    obtain ⟨n, hn⟩ := hΘi _ _ ((abs_lt.2 hy).le.trans hμ1) ((abs_lt.2 hy').le.trans hμ1) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    simp only at h1 h2 hx hx'
    have hn0 : n = 0 := by
      have h3 : (n : ℝ) < 1 := by linarith [hx.1, hx'.2]
      have h4 : (-1 : ℝ) < n := by linarith [hx.2, hx'.1]
      have h3' : n < 1 := by exact_mod_cast h3
      have h4' : -1 < n := by exact_mod_cast h4
      omega
    simp only [hn0, Int.cast_zero, add_zero, zpow_zero, one_mul] at h1 h2
    rw [h1, h2]
  have hVside : ∀ x y, (x, y) ∈ V → y ≠ 0 → Θ (x, y) ∈ side 1 ∪ side (-1) := fun x y hxy hy => by
    have hx : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hxy.1.1], by linarith [hxy.1.2]⟩
    rcases hy.lt_or_gt with h | h
    · exact .inr ⟨(x, -y), ⟨hx, by simpa using h, by linarith [hxy.2.1]⟩, by simp⟩
    · exact .inl ⟨(x, y), ⟨hx, h, hxy.2.2.le⟩, by simp⟩
  have hR : HasPlaneCharts (ℝ × ℝ) := fun x =>
    ⟨Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph, mem_univ x⟩
  have hcore : ∀ x, Θ (x, 0) ∈ range f := fun x => hΘ0 x ▸ mem_range_self _
  -- not both sides lie in the annulus
  have hin : ¬ (side 1 ⊆ P ∧ side (-1) ⊆ P) := by
    rintro ⟨h1, h2⟩
    let g : ℝ × ℝ → Circle × I := fun p => invFun f (Θ p)
    have hg : ∀ p ∈ V, f (g p) = Θ p := fun ⟨x, y⟩ hp => invFun_eq (by
      rcases eq_or_ne y 0 with rfl | hy
      · exact hcore x
      · exact image_subset_range _ _ ((hVside x y hp hy).elim (fun h => h1 h) fun h => h2 h))
    have hgc : ContinuousOn g V := hf.isInducing.continuousOn_iff.2 (hΘ.continuousOn.congr hg)
    have hopen := isOpen_image_of_planeCharts hR hasPlaneCharts_circleProdReal hV
      (f := fun p => ((g p).1, ((g p).2 : ℝ)))
      (hgc.fst.prodMk (continuous_subtype_val.comp_continuousOn hgc.snd)) fun p hp q hq h => by
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
        refine hΘV hp hq ?_
        rw [← hg p hp, ← hg q hq, show g p = g q from Prod.ext h3 (Subtype.ext h4)]
    have h0 : g (0, 0) = (Circle.exp (2 * Real.pi * 0), 0) :=
      hf.injective ((hg _ hV0).trans (hΘ0 0))
    have h5 : (0 : ℝ) ∈ interior (Ici 0) := by
      refine mem_interior.2 ⟨_, ?_, hopen.preimage
        (Continuous.prodMk_right (Circle.exp (2 * Real.pi * 0))), ⟨(0, 0), hV0, by simp [h0]⟩⟩
      rintro t ⟨p, -, hp⟩
      exact (congrArg Prod.snd hp).subst (motive := fun t : ℝ => 0 ≤ t) (g p).2.2.1
    rw [interior_Ici] at h5
    exact lt_irrefl (0 : ℝ) h5
  -- not both sides miss it
  have hout : ¬ (side 1 ⊆ (range f)ᶜ ∧ side (-1) ⊆ (range f)ᶜ) := by
    rintro ⟨h1, h2⟩
    have hopen := isOpen_image_of_planeCharts hR hY hV hΘ.continuousOn hΘV
    let c : ℝ → Y := fun t => f (Circle.exp (2 * Real.pi * 0), projIcc 0 1 zero_le_one t)
    have hc : Continuous c := hf.continuous.comp (continuous_const.prodMk continuous_projIcc)
    have hc0 : c 0 = Θ (0, 0) := by simp [c, hΘ0]
    obtain ⟨t, ⟨⟨x, y⟩, hp, hpt⟩, ht⟩ := ((hc.continuousAt.eventually_mem
      (hopen.mem_nhds (hc0 ▸ mem_image_of_mem Θ hV0))).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
    rcases eq_or_ne y 0 with rfl | hy
    · have := congrArg Prod.snd (hf.injective ((hΘ0 x).symm.trans hpt))
      exact (show (0 : ℝ) < t from ht).not_ge
        ((projIcc_eq_left zero_lt_one).1 this.symm)
    · have h3 : Θ (x, y) ∈ range f := hpt ▸ mem_range_self _
      exact (hVside x y hp hy).elim (fun h => h1 h h3) fun h => h2 h h3
  -- so the strip is not twisted, and one side misses the annulus
  obtain ⟨s, hs, hsf, rfl⟩ : ∃ s : ℝ, |s| = 1 ∧ side s ⊆ (range f)ᶜ ∧ ε = 1 := by
    have htwist : ∀ s : ℝ, |s| = 1 → side s ⊆ P → side (-s) ⊆ (range f)ᶜ → ε = 1 := by
      intro s hs h1 h2
      refine hε.resolve_right fun h => ?_
      have h3 : Θ (0 + 1, s * μ) ∈ side s := ⟨(0 + 1, μ), ⟨by norm_num, hμ, le_rfl⟩, rfl⟩
      refine h2 ⟨(0, μ), ⟨by norm_num, hμ, le_rfl⟩, ?_⟩ (image_subset_range _ _ (h1 h3))
      rw [hΘp, h, neg_one_mul, ← neg_mul]
    rcases hcase 1 (by simp) with h1 | h1 <;> rcases hcase (-1) (by simp) with h2 | h2
    · exact absurd ⟨h1, h2⟩ hin
    · exact ⟨-1, by simp, h2, htwist 1 (by simp) h1 h2⟩
    · exact ⟨1, by simp, h1, htwist (-1) (by simp) h2 (by simpa using h1)⟩
    · exact absurd ⟨h1, h2⟩ hout
  simp only [one_mul, one_zpow] at hΘp hΘi
  have hper : ∀ (n : ℤ) x y, Θ (x + n, y) = Θ (x, y) := fun n x y => by
    simpa using Function.Periodic.int_mul (f := fun x => Θ (x, y)) (fun x => hΘp x y) n x
  -- the strip, closed up to an annulus
  let ρ := orderIsoIooNegOneOne ℝ
  have hρ0 : ρ 0 = ⟨0, by norm_num⟩ := Subtype.ext (by simp [ρ, orderIsoIooNegOneOne, codRestrict])
  have hρ : ∀ t, |-s * (μ * (ρ t : ℝ))| ≤ μ := fun t => by
    rw [abs_mul, abs_neg, hs, one_mul, abs_mul, abs_of_pos hμ]
    exact mul_le_of_le_one_right hμ.le (abs_lt.2 (ρ t).2).le
  let e : C(ℝ × ℝ, Circle × ℝ) := ⟨fun p => (Circle.exp (2 * Real.pi * p.1), p.2), by fun_prop⟩
  have he : IsQuotientMap e :=
    ((Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.comp
      (Homeomorph.mulLeft₀ _ hpi).isOpenQuotientMap).prodMap .id).isQuotientMap
  let B : C(ℝ × ℝ, Y) := ⟨fun p => Θ (p.1, -s * (μ * (ρ p.2 : ℝ))), hΘ.comp
    (continuous_fst.prodMk (continuous_const.mul (continuous_const.mul
      (continuous_subtype_val.comp (ρ.toHomeomorph.continuous.comp continuous_snd)))))⟩
  have hB : FactorsThrough B e := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨n, hn⟩ := hexp h1
    show Θ (p.1, -s * (μ * (ρ p.2 : ℝ))) = Θ (q.1, -s * (μ * (ρ q.2 : ℝ)))
    rw [hn, hper, show p.2 = q.2 from h2]
  have hb : ∀ x t, he.lift B hB (Circle.exp (2 * Real.pi * x), t) =
      Θ (x, -s * (μ * (ρ t : ℝ))) := fun x t =>
    congrArg (fun φ : C(ℝ × ℝ, Y) => φ (x, t)) (he.lift_comp B hB)
  refine ⟨he.lift B hB, (he.lift B hB).continuous, ?_, ?_, fun z => ?_, ?_⟩
  · rintro ⟨z, t⟩ ⟨w, u⟩ h
    obtain ⟨x, -, rfl⟩ := exists_exp_eq z
    obtain ⟨y, -, rfl⟩ := exists_exp_eq w
    rw [hb, hb] at h
    obtain ⟨n, hn⟩ := hΘi _ _ ((hρ t).trans hμ1) ((hρ u).trans hμ1) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    have hs0 : -s ≠ 0 := fun h => by simp [neg_eq_zero.1 h] at hs
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-n, ?_⟩)
      (ρ.injective (Subtype.ext (mul_left_cancel₀ hμ.ne' (mul_left_cancel₀ hs0 h2.symm))))
    rw [show y = x + n from h1]
    push_cast
    ring
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_exp_eq z
    rw [hb]
    exact (hμW x hx _ (hρ t)).1
  · obtain ⟨x, -, rfl⟩ := exists_exp_eq z
    rw [hb, hρ0, mul_zero, mul_zero, hΘ0]
  · rintro ⟨z, t⟩ ht
    obtain ⟨x, hx, rfl⟩ := exists_exp_eq z
    rw [hb]
    have h1 : (ρ t : ℝ) < 0 := by
      have := ρ.strictMono (show t < 0 from ht)
      rwa [hρ0] at this
    refine hsf ⟨(x, μ * -(ρ t : ℝ)), ⟨hx, mul_pos hμ (neg_pos.2 h1),
      mul_le_of_le_one_right hμ.le (by linarith [(ρ t).2.1])⟩, ?_⟩
    simp only [mul_neg, neg_mul]

/-- **A closed annulus lies in an open one.** An embedding of the closed annulus into a surface
extends to an open embedding of `Circle × ℝ`. -/
theorem exists_isOpenEmbedding_extension (hY : HasPlaneCharts Y) {f : Circle × I → Y}
    (hf : IsEmbedding f) :
    ∃ J : Circle × ℝ → Y, IsOpenEmbedding J ∧ ∀ (z : Circle) (t : I), J (z, t) = f (z, t) := by
  have hend : ∀ s : I, IsCompact (range fun z => f (z, s)) := fun s =>
    isCompact_range (hf.continuous.comp (Continuous.prodMk_left s))
  obtain ⟨W₀, W₁, hW₀, hW₁, h₀, h₁, hd⟩ := SeparatedNhds.of_isCompact_isCompact (hend 0) (hend 1)
    (disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
      zero_ne_one (congrArg Prod.snd (hf.injective (hz.trans hw.symm))))
  obtain ⟨b₀, hb₀, hb₀i, hb₀W, hb₀f, hb₀o⟩ := exists_outer_band hY hf hW₀ fun z => h₀ ⟨z, rfl⟩
  let fr : Circle × I → Y := fun p => f (p.1, σ p.2)
  have hfr : IsEmbedding fr := hf.comp ((Homeomorph.refl Circle).prodCongr
    ⟨⟨σ, σ, unitInterval.symm_symm, unitInterval.symm_symm⟩,
      unitInterval.continuous_symm, unitInterval.continuous_symm⟩).isEmbedding
  obtain ⟨b₁, hb₁, hb₁i, hb₁W, hb₁f, hb₁o⟩ := exists_outer_band hY hfr hW₁ fun z =>
    h₁ ⟨z, by simp [fr]⟩
  have hfrf : ∀ y ∈ range f, y ∈ range fr := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(p.1, σ p.2), by simp [fr]⟩
  let J : Circle × ℝ → Y := fun q =>
    if q.2 ≤ 0 then b₀ q else
      if q.2 ≤ 1 then f (q.1, projIcc 0 1 zero_le_one q.2) else b₁ (q.1, 1 - q.2)
  have hJc : Continuous J := by
    refine Continuous.if_le hb₀
      (Continuous.if_le (hf.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp continuous_snd))) (hb₁.comp (by fun_prop))
        continuous_snd continuous_const fun q hq => ?_)
      continuous_snd continuous_const fun q hq => ?_
    · rw [hq, projIcc_right, sub_self, hb₁f]
      simp [fr]
    · rw [if_pos (hq.le.trans zero_le_one), hq, projIcc_left]
      exact (congrArg b₀ (Prod.ext rfl hq : q = (q.1, 0))).trans (hb₀f q.1)
  have hcase : ∀ q : Circle × ℝ, (q.2 < 0 ∧ J q = b₀ q) ∨
      (q.2 ∈ Icc (0 : ℝ) 1 ∧ J q = f (q.1, projIcc 0 1 zero_le_one q.2)) ∨
      (1 < q.2 ∧ J q = b₁ (q.1, 1 - q.2)) := by
    rintro ⟨z, t⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact .inl ⟨h, if_pos h.le⟩
    · exact .inr (.inl ⟨⟨le_rfl, zero_le_one⟩, by simp [J, hb₀f]⟩)
    · rcases le_or_gt t 1 with h1 | h1
      · exact .inr (.inl ⟨⟨h.le, h1⟩, by simp [J, h.not_ge, h1]⟩)
      · exact .inr (.inr ⟨h1, by simp [J, h.not_ge, h1.not_ge]⟩)
  have hb : ∀ a c, b₀ a ≠ b₁ c := fun a c h =>
    disjoint_left.1 hd (hb₀W ⟨a, rfl⟩) (hb₁W ⟨c, h.symm⟩)
  have hb₁o' : ∀ q : Circle × ℝ, 1 < q.2 → b₁ (q.1, 1 - q.2) ∉ range f := fun q hq h =>
    hb₁o (q.1, 1 - q.2) (by simpa using hq) (hfrf _ h)
  have hJi : Injective J := by
    intro a c h
    rcases hcase a with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ea⟩ <;>
      rcases hcase c with ⟨hc, ec⟩ | ⟨hc, ec⟩ | ⟨hc, ec⟩ <;> rw [ea, ec] at h
    · exact hb₀i h
    · exact absurd ⟨_, h.symm⟩ (hb₀o a ha)
    · exact absurd h (hb _ _)
    · exact absurd ⟨_, h⟩ (hb₀o c hc)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
      refine Prod.ext h1 ?_
      simpa [projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hc] using h2
    · exact absurd ⟨_, h⟩ (hb₁o' c hc)
    · exact absurd h.symm (hb _ _)
    · exact absurd ⟨_, h.symm⟩ (hb₁o' a ha)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb₁i h)
      exact Prod.ext h1 (sub_right_injective h2)
  refine ⟨J, isOpenEmbedding_of_injective_annulus hY hJc hJi, fun z t => ?_⟩
  rcases hcase (z, t) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd t.2.1 h.not_ge
  · rw [h, projIcc_val]
  · exact absurd t.2.2 h.not_ge

end Published.Links.AnnulusCollar
