import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenParts

/-!
# The parts of a winding do not depend on the translate

The generators of a winding are indexed whatever the translate, and two translates flat enough
move each crossing along its lower circle: a straight one vertically in the band of its circle, a
wound one along a radius of the dual band.  Near the radius in which the wound circle crosses its
dual band the band of the circle lies in the dual band, so in both cases a lift of a map to the
circle increases along the lower circle as along the band of the upper circle.  So two indices
are in one part for one translate exactly when they are for the other.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.eventually_exists_crossing_angles`:
  the angles of one crossing for two flat translates.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.eventually_mem_part_translate`:
  one part for one translate, one part for the other. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

/-- Two arguments of one map to the circle differ by a constant on a preconnected set. -/
theorem argument_sub_eq_sub {Y : Type*} [TopologicalSpace Y] {P Q : Y → ℝ} {K : Set Y}
    (hK : IsPreconnected K) (hP : ContinuousOn P K) (hQ : ContinuousOn Q K)
    (h : ∀ y ∈ K, Circle.exp (P y) = Circle.exp (Q y)) {a b : Y} (ha : a ∈ K) (hb : b ∈ K) :
    P b - Q b = P a - Q a := by
  have he : K.EqOn (Circle.exp ∘ fun y => P y - Q y) (Circle.exp ∘ fun _ => P a - Q a) :=
    fun y hy => by simp only [Function.comp_apply, Circle.exp_sub, h y hy, h a ha, div_self']
  exact Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₂ := fun _ => P a - Q a) hK (hP.sub hQ)
    continuousOn_const he ha rfl hb

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- **The angles of a crossing for two flat translates.**  From the angles of a crossing for one
translate there are angles for the other with equal increases of the lifts along the lower circle
and along the band of the upper circle. -/
theorem eventually_exists_crossing_angles :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (n : ℤ) (h h' : Fin d → ℝ → ℝ), F.IsSmallTranslate n h →
      F.IsSmallTranslate n h' → (∀ q s, |h q s| ≤ δ) → (∀ q s, |h' q s| ≤ δ) →
      ∀ (A : Finset (Fin k)) (q a : Fin d), ∀ c ∈ F.crossings A n q a, ∀ φ θ : ℝ,
      F.family A n h q (Circle.exp φ) = F.crossingPoint A n h q c →
      F.lower a (Circle.exp θ) = F.crossingPoint A n h q c →
      ∃ φ' θ' : ℝ, F.family A n h' q (Circle.exp φ') = F.crossingPoint A n h' q c ∧
        F.lower a (Circle.exp θ') = F.crossingPoint A n h' q c ∧
        ∀ (u : C(X, Circle)) (H : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ), IsCircleLift u (F.lower a) H →
          Continuous Φ → (∀ p, Circle.exp (Φ p) = u (F.windBand A n q p)) →
          H θ' - H θ = Φ (φ', h' q φ') - Φ (φ, h q φ) := by
  choose W Ψ hW hΨ hspec hax using F.exists_transition
  have hI : ∀ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200), |s| < 1 := fun s hs =>
    (abs_le.2 hs).trans_lt (by norm_num)
  filter_upwards [eventually_all.2 fun i => eventually_graph_bounds (a := 197 / 200) (hW i) (hΨ i)
      (fun s hs => (hax i s (hI s hs)).1)
      (fun s _ hs => (hax i s (hs.trans_lt (by norm_num))).2) F.gap_pos,
    eventually_all.2 F.eventually_mem_radius, self_mem_nhdsWithin]
    with δ hbd hnear hδ n h h' hh hh' hlt hlt' A q a c hc φ θ hφ hθ
  have hcl := (F.lower_isSmoothEmbedding a).isEmbedding
  have hinj := (hh.isCurveFamily A).injective q
  cases c with
  | straight s =>
    obtain ⟨-, hs⟩ := hc
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj (hφ.trans
      (F.family_exp A n (hh.periodic q) s).symm))
    have hper := (F.isBand_windBand A n q).periodic_int
    have hφs : φ ∈ F.straightLevel A q a := hm ▸ (F.add_mem_straightLevel_iff A q a s m).2 hs
    obtain ⟨θ', hθ', hθΦ⟩ := exists_angle_of_segment (G := F.windBand A n q) (t := h q φ)
      (t' := h' q φ) hcl (F.isBand_windBand A n q).contMDiff.continuous (fun r hr =>
        F.windBand_mem_lower hφs (_root_.abs_lt.2 (ordConnected_Ioo.uIcc_subset
          (_root_.abs_lt.1 (hh.abs_lt q φ)) (_root_.abs_lt.1 (hh'.abs_lt q φ)) hr)))
      (hθ.trans (by rw [crossingPoint, hm, (hh.periodic q).int_mul m s, hper]))
    refine ⟨φ, θ', ?_, hθ'.trans ?_, hθΦ⟩
    · rw [F.family_exp A n (hh'.periodic q), crossingPoint, hm, (hh'.periodic q).int_mul m s,
        hper]
    · rw [crossingPoint, hm, (hh'.periodic q).int_mul m s, hper]
  | wound i P x l =>
    obtain ⟨hi, rfl, hx, hxP, hl⟩ := hc
    obtain ⟨ht, hσ⟩ := hh.crossingHeight_spec hx hxP hl
    obtain ⟨ht', hσ'⟩ := hh'.crossingHeight_spec hx hxP hl
    set t := F.crossingHeight n h i P x l with ht_def
    set t' := F.crossingHeight n h' i P x l with ht'_def
    -- the point on the graph near the radius
    have hkey : ∀ g : Fin d → ℝ → ℝ, F.IsSmallTranslate n g → (∀ q r, |g q r| ≤ δ) → ∀ r : ℝ,
        r ∈ P.heights → F.windAngle n g i r = x + l * (2 * π) →
        ∃ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200),
          Ψ i (s, g (F.idx i) s) = (F.translateRadius g i r, r) ∧
          F.family A n g (F.idx i) (Circle.exp s) = F.dual i (x, r) := by
      intro g hg hgle r hr hσr
      have hr' : |r| < 39 / 40 := Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self hr)
      obtain ⟨hgap, v, hv⟩ := hg.radius_mem i r hr'
      obtain ⟨s, hs, he⟩ := hnear i (g (F.idx i)) (hgle _) v
        (F.translateRadius g i r, r) hr'.le hv
      rw [neg_div] at hs
      obtain ⟨hsW, hs₁, -⟩ := hbd i s hs _ 0 (hgle _ s) (by simpa using (le_of_lt hδ : (0 : ℝ) ≤ δ))
      obtain ⟨hs₂, hsΨ⟩ := hspec i _ hsW
      refine ⟨s, hs, (F.isBand_dual i).eq_of_abs_lt hs₂ (hr'.trans (by norm_num))
        (hsΨ.trans he) ?_, ?_⟩
      · have h₁ := _root_.abs_lt.1 hs₁
        have h₂ := _root_.abs_lt.1 hgap
        exact _root_.abs_lt.2 ⟨by simp only; linarith [F.gap_lt],
          by simp only; linarith [F.gap_lt]⟩
      · rw [F.family_exp A n (hg.periodic _), F.windBand_of_mem n hi, comp_apply, he,
          F.twist_dual n i (q := (F.translateRadius g i r, r)) (hr'.trans (by norm_num)),
          show F.translateRadius g i r + turnShift n r = x + l * (2 * π) from hσr,
          (F.isBand_dual i).periodic_int]
    obtain ⟨s, hs, hsΨ, hsf⟩ := hkey h hh hlt t ht hσ
    obtain ⟨s', hs', hs'Ψ, hs'f⟩ := hkey h' hh' hlt' t' ht' hσ'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj (hφ.trans hsf.symm))
    obtain ⟨θ', hθ', hθΦ⟩ := exists_angle_of_segment (G := F.dual i) (x := x) (t := t) (t' := t')
      hcl (F.isBand_dual i).contMDiff.continuous
      (fun r hr => (F.dual_mem_lower_iff (ordConnected_Ioo.uIcc_subset ht ht' hr)).2 hxP)
      hθ
    refine ⟨s' + m * (2 * π), θ', ?_, hθ', fun u H Φ hH hΦ hΦu => ?_⟩
    · rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hs'f]
      rfl
    -- lifts on the dual band and on the rectangle about the radius
    obtain ⟨Ξ₀, ⟨-, hΞ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (u.comp ⟨F.dual i, (F.isBand_dual i).contMDiff.continuous⟩) 0
      (Complex.arg (u (F.dual i 0) : ℂ)) (Circle.exp_arg _)
    have hΞu : ∀ p, Circle.exp (Ξ₀ p) = u (F.dual i p) := fun p => congrFun hΞ p
    have hRW : ∀ p ∈ Icc (-(197 / 200 : ℝ)) (197 / 200) ×ˢ Icc (-δ) δ, p ∈ W i := fun p hp =>
      (hbd i p.1 hp.1 p.2 0 (abs_le.2 hp.2)
        (by simpa using (le_of_lt hδ : (0 : ℝ) ≤ δ))).1
    have hwind : ∀ p ∈ W i, F.windBand A n (F.idx i) p =
        F.dual i ((Ψ i p).1 + turnShift n (Ψ i p).2, (Ψ i p).2) := fun p hp => by
      rw [F.windBand_of_mem n hi, comp_apply, ← (hspec i p hp).2,
        F.twist_dual n i (hspec i p hp).1]
    have e₁ := argument_sub_eq_sub (P := fun p : ℝ × ℝ => Φ (p.1 + m * (2 * π), p.2))
      (Q := fun p => Ξ₀ ((Ψ i p).1 + turnShift n (Ψ i p).2, (Ψ i p).2))
      (isPreconnected_Icc.prod (isPreconnected_Icc (a := -δ) (b := δ)))
      (hΦ.comp (by fun_prop)).continuousOn
      (Ξ₀.continuous.comp_continuousOn (ContinuousOn.prodMk
        ((continuous_fst.comp_continuousOn ((hΨ i).continuousOn.mono hRW)).add
          ((contDiff_const.mul (contDiff_turns n)).continuous.comp_continuousOn
            (continuous_snd.comp_continuousOn ((hΨ i).continuousOn.mono hRW))))
        (continuous_snd.comp_continuousOn ((hΨ i).continuousOn.mono hRW))))
      (fun p hp => by
        rw [hΦu, hΞu, (F.isBand_windBand A n (F.idx i)).periodic_int, ← hwind p (hRW p hp)])
      (a := (s, h (F.idx i) s)) (b := (s', h' (F.idx i) s'))
      ⟨hs, abs_le.1 (hlt _ s)⟩ ⟨hs', abs_le.1 (hlt' _ s')⟩
    have e₂ := sub_eq_sub_of_exp_eq (P := fun r => Ξ₀ (x + l * (2 * π), r))
      (Q := fun r => Ξ₀ (x, r)) isPreconnected_univ
      (Ξ₀.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (Ξ₀.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun r _ => by rw [hΞu, hΞu, (F.isBand_dual i).periodic_int])
      (mem_univ t) (mem_univ t')
    have e₃ := hθΦ u H Ξ₀ hH Ξ₀.continuous hΞu
    simp only [hsΨ, hs'Ψ] at e₁
    rw [show F.translateRadius h i t + turnShift n t = x + l * (2 * π) from hσ,
      show F.translateRadius h' i t' + turnShift n t' = x + l * (2 * π) from hσ'] at e₁
    rw [hm, (hh.periodic _).int_mul m s, (hh'.periodic _).int_mul m s']
    linarith

/-- **The parts do not depend on the translate.**  For translates flat enough two indices of a
winding are in one part for the one when they are for the other. -/
theorem eventually_mem_part_translate :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (n : ℤ) (h h' : Fin d → ℝ → ℝ), IsFlatTranslate δ h →
      IsFlatTranslate δ h' → ∀ (hw : F.IsWinding n h) (hw' : F.IsWinding n h') (hd : 0 < d)
        (A : Finset (Fin k)) (c e : F.GeneratorIndex A n),
      hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) e ∈
        part _ (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z
          (hw.z_notMem A) c) →
      hw'.isSmallTranslate.generatorEquiv hd A (hw'.isPreconnected A) F.z (hw'.z_notMem A) e ∈
        part _ (hw'.isSmallTranslate.generatorEquiv hd A (hw'.isPreconnected A) F.z
          (hw'.z_notMem A) c) := by
  filter_upwards [F.eventually_exists_crossing_angles]
    with δ hang n h h' hf hf' hw hw' hd A c e hpart
  obtain ⟨sa, ea, sb, eb, hsa, hea, hsb, heb, hsum⟩ := (hw.mem_part_iff_angles hd c e).1 hpart
  have hh := hw.isSmallTranslate
  have hh' := hw'.isSmallTranslate
  have hcr := fun q => hang n h h' hh hh' (fun q s => ((hf q).2.2 s).1)
    (fun q s => ((hf' q).2.2 s).1) A q
  choose eb' sa' heb' hsa' hC using fun q =>
    hcr q _ _ (c.2 q) (eb q) (sa (c.1.1 q)) (heb q) (hsa q)
  choose sb' ea' hsb' hea' hE using fun q =>
    hcr q _ _ (e.2 q) (sb q) (ea (e.1.1 q)) (hsb q) (hea q)
  refine (hw'.mem_part_iff_angles hd c e).2 ⟨fun a => sa' (c.1.1.symm a),
    fun a => ea' (e.1.1.symm a), sb', eb', fun q => by simpa using hsa' q,
    fun q => by simpa using hea' q, hsb', heb', fun u Ha Hb hHa hHb => ?_⟩
  -- lifts on the bands give lifts on both translates
  have hΦ : ∀ q, ∃ Φ : ℝ × ℝ → ℝ, Continuous Φ ∧
      ∀ p, Circle.exp (Φ p) = u (F.windBand A n q p) := fun q => by
    obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (u.comp ⟨F.windBand A n q, (F.isBand_windBand A n q).contMDiff.continuous⟩) 0
      (Complex.arg (u (F.windBand A n q 0) : ℂ)) (Circle.exp_arg _)
    exact ⟨Φ, Φ.continuous, congrFun hΦ⟩
  choose Φ hΦc hΦu using hΦ
  have hold := hsum u Ha (fun q s => Φ q (s, h q s)) hHa fun q =>
    ⟨(hΦc q).comp (continuous_id.prodMk (hh.contDiff q).continuous),
      fun s => by rw [hΦu, F.family_exp A n (hh.periodic q)]⟩
  have hb : ∀ q, Hb q (eb' q) - Hb q (sb' q) =
      Φ q (eb' q, h' q (eb' q)) - Φ q (sb' q, h' q (sb' q)) := fun q => by
    have := sub_eq_sub_of_exp_eq (P := Hb q) (Q := fun s => Φ q (s, h' q s)) isPreconnected_univ
      (hHb q).1.continuousOn
      ((hΦc q).comp (continuous_id.prodMk (hh'.contDiff q).continuous)).continuousOn
      (fun s _ => by rw [(hHb q).2, hΦu, F.family_exp A n (hh'.periodic q)])
      (mem_univ (sb' q)) (mem_univ (eb' q))
    linarith
  have hc' : ∑ a, (Ha a (sa' (c.1.1.symm a)) - Ha a (sa a)) =
      ∑ q, (Φ q (eb' q, h' q (eb' q)) - Φ q (eb q, h q (eb q))) := by
    rw [← Equiv.sum_comp c.1.1]
    exact Finset.sum_congr rfl fun q _ => by
      simpa using hC q u _ (Φ q) (hHa _) (hΦc q) (hΦu q)
  have he' : ∑ a, (Ha a (ea' (e.1.1.symm a)) - Ha a (ea a)) =
      ∑ q, (Φ q (sb' q, h' q (sb' q)) - Φ q (sb q, h q (sb q))) := by
    rw [← Equiv.sum_comp e.1.1]
    exact Finset.sum_congr rfl fun q _ => by
      simpa using hE q u _ (Φ q) (hHa _) (hΦc q) (hΦu q)
  simp only [hb, Finset.sum_sub_distrib] at hold hc' he' ⊢
  linarith

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
