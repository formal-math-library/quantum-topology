/-
The two crossings of a finger.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartCoefficients
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.OrderRegions

/-!
# The crossings of a finger

The β-circles of a finger cross the line of the α-curves in two points, on the left and on the right
of the small bigon.  In a positive chart at one of them the four quarters are the four parts of the
disc, and the small bigon is the first quarter on the left and the second one on the right.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc.corner`: the two crossings.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.exists_cornerChart`: positive charts there.
* `BorderedFloer.Isotopy.BirthDisc.IsFinger.exists_quarterSums`: the sums over their quarters.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} (D : BirthDisc H)

/-- The crossing at `s + i`. -/
def corner (s : ℝ) : H.Surface := D.chart.symm (s + Complex.I)

variable {D}

/-- The coordinates of the chart at a point in those of the disc keep the orientation. -/
theorem planeDet_change_pos {p : H.Surface} (hp : p ∈ D.chart.source) :
    0 < CPT.planeDet (fderiv ℝ (chartAt ℂ p ∘ D.chart.symm) (D.chart p)) := by
  set c := D.chart
  set φ := chartAt ℂ p
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p
  have one : ∀ {e : OpenPartialHomeomorph H.Surface ℂ},
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface → p ∈ e.source →
      CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e p)) *
        CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p) = 1 := fun he hpe =>
    (CPT.planeDet_comp _ _).symm.trans ((congrArg CPT.planeDet
      (ContinuousLinearMap.ext (mfderiv_symm_apply_mfderiv he hpe))).trans CPT.planeDet_id)
  have h1 := one D.chart_mem hp
  have h2 := one hφ (mem_chart_source ℂ p)
  have h3 := pos_of_mul_pos_left (h1 ▸ one_pos) (D.planeDet_pos p hp).le
  have h4 := (CurveBootstrap.planeDet_mfderiv_chartAt_nonneg (mem_chart_source ℂ p)).lt_of_ne'
    (right_ne_zero_of_mul (h2 ▸ one_ne_zero))
  have hcp : c.symm (c p) = p := c.left_inv hp
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c p) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas D.chart_mem).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hp))).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c.symm (c p)) := by
    rw [hcp]
    exact ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds (mem_chart_source ℂ p))).mdifferentiableAt (by simp)
  have h5 := mfderiv_comp (c p) hd' hd
  rw [mfderiv_eq_fderiv] at h5
  rw [h5]
  exact (mul_pos ((congrArg (fun b => CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ b)) hcp) ▸ h4)
    h3).trans_eq (CPT.planeDet_comp _ _).symm

/-- A smooth curve of the disc in the chart at its point. -/
private theorem curve_spec {p : H.Surface} (hp : p ∈ D.chart.source) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (h0 : g 0 = D.chart p) {v : ℂ} (hv : HasDerivAt g v 0) :
    (∀ᶠ u in 𝓝 (0 : ℝ), D.chart.symm (g u) ∈ (chartAt ℂ p).source ∧
      ContDiffAt ℝ (1 : ℕ∞) (chartAt ℂ p ∘ fun u => D.chart.symm (g u)) u) ∧
      HasDerivAt (chartAt ℂ p ∘ fun u => D.chart.symm (g u))
        (fderiv ℝ (chartAt ℂ p ∘ D.chart.symm) (D.chart p) v) 0 := by
  have hG := contDiffOn_chartChange D.chart_mem
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p)
  have hop := isOpen_chartOverlap D.chart (chartAt ℂ p)
  have hm : D.chart p ∈ chartOverlap D.chart (chartAt ℂ p) :=
    ⟨D.chart.map_source hp, by
      rw [mem_preimage, D.chart.left_inv hp]
      exact mem_chart_source ℂ p⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
      (hop.mem_nhds (h0.symm ▸ hm))] with u hu
    exact ⟨hu.2, ((hG.contDiffAt (hop.mem_nhds hu)).comp u hg.contDiffAt).of_le
      (by exact_mod_cast le_top)⟩
  · exact (((hG.contDiffAt (hop.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hv h0.symm)

/-- A continuous function on the disc that vanishes on a line only has there the sign of the
coordinate transversal to the line, if it has this sign at one point on each side. -/
private theorem mul_nonneg_of_halves {h : ℂ → ℝ} (hc : ContinuousOn h (ball 0 1)) (L : ℂ →L[ℝ] ℝ)
    (h0 : ∀ w ∈ ball (0 : ℂ) 1, L w ≠ 0 → h w ≠ 0) {v v' : ℂ} (hv : v ∈ ball (0 : ℂ) 1)
    (hv' : v' ∈ ball (0 : ℂ) 1) (hLv : 0 < L v) (hLv' : L v' < 0) (hhv : 0 < h v) (hhv' : h v' < 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ L w * h w := by
  have half : ∀ e : ℝ, ∀ {a b : ℂ}, a ∈ ball (0 : ℂ) 1 → b ∈ ball (0 : ℂ) 1 → 0 < e * L a →
      0 < e * L b → 0 < h a * h b := fun e {a b} ha hb hea heb =>
    CornerChart.mul_pos_of_isPreconnected (G := ball 0 1 ∩ {z | 0 < e * L z})
      ((convex_ball 0 1).inter (convex_halfSpace_gt (e • L).toLinearMap.isLinear 0)).isPreconnected
      (hc.mono inter_subset_left) (fun z hz => h0 z hz.1 (right_ne_zero_of_mul (ne_of_gt hz.2)))
      ⟨ha, hea⟩ ⟨hb, heb⟩
  rcases lt_trichotomy (L w) 0 with h1 | h1 | h1
  · exact mul_nonneg_of_nonpos_of_nonpos h1.le
      (neg_of_mul_pos_left (half (-1) hw hv' (by linarith) (by linarith)) hhv'.le).le
  · rw [h1, zero_mul]
  · exact mul_nonneg h1.le
      (pos_of_mul_pos_left (half 1 hw hv (by linarith) (by linarith)) hhv.le).le

/-- **A positive chart at a crossing.**  Its upper half is above the α-curves; its right half is
below the β-circles on the left of the small bigon and above them on the right. -/
theorem IsFinger.exists_cornerChart (hD : D.IsFinger) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ, IsStraightening 1 (D.corner s) Ψ ∧
      (∀ a ∈ Ψ.source, (a ∈ H.alphaSet ↔ (Ψ a).im = 0) ∧ (a ∈ H.betaSet ↔ (Ψ a).re = 0)) ∧
      ∀ a ∈ Ψ.source, (a ∈ D.chart.source ∧ 0 < s * (D.chart a).re) ∧
        0 ≤ (Ψ a).im * ((D.chart a).im - 1) ∧
        0 ≤ (Ψ a).re * (s * ((D.chart a).im - D.profile (D.chart a).re)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set c := D.chart
  set p := D.corner s with hp
  have hpc : c p = s + Complex.I := c.right_inv (D.mem_target _)
  have hps : p ∈ c.source := c.map_target (D.mem_target _)
  set g₁ : ℝ → ℂ := fun u => ((s + u : ℝ) : ℂ) + Complex.I with hg₁
  set g₂ : ℝ → ℂ := fun u =>
    ((s - s * u : ℝ) : ℂ) + ((2 - (s - s * u) ^ 2 : ℝ) : ℂ) * Complex.I with hg₂
  have h01 : g₁ 0 = c p := by simp [hg₁, hpc]
  have h02 : g₂ 0 = c p := by
    simp only [hg₂, hpc, mul_zero, sub_zero, hs2]
    norm_num
  have hc₁ : ContDiff ℝ ∞ g₁ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).add contDiff_const
  have hl : ContDiff ℝ ∞ fun u : ℝ => s - s * u :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hc₂ : ContDiff ℝ ∞ g₂ := (Complex.ofRealCLM.contDiff.comp hl).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hl.pow 2))).mul contDiff_const)
  have hd₁ : HasDerivAt g₁ 1 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add s).ofReal_comp.add_const Complex.I).congr_deriv (by simp)
  have hd₂ : HasDerivAt g₂ (-s + 2 * Complex.I) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => s - s * u) (-s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_sub s
    refine (h1.ofReal_comp.add (((h1.pow 2).const_sub 2).ofReal_comp.mul_const _)).congr_deriv ?_
    have h2 : -(((2 : ℕ) : ℝ) * (s - s * 0) ^ (2 - 1) * -s) = 2 := by
      norm_num
      nlinarith
    rw [h2]
    push_cast
    ring
  obtain ⟨e₁, d₁⟩ := curve_spec hps hc₁ h01 hd₁
  obtain ⟨e₂, d₂⟩ := curve_spec hps hc₂ h02 hd₂
  have hpos : 0 < (conj (fderiv ℝ (chartAt ℂ p ∘ c.symm) (c p) 1) *
      fderiv ℝ (chartAt ℂ p ∘ c.symm) (c p) (-s + 2 * Complex.I)).im := by
    have h := planeDet_change_pos hps
    rw [CPT.apply_eq_re_im _ (-s + 2 * Complex.I : ℂ)]
    simp only [CPT.planeDet, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat] at h ⊢
    linarith
  have hnear : ∀ ρ : ℝ, 0 < ρ → c.symm '' {z | |z.re - s| < min ρ (1 / 10)} ∈ 𝓝 p := fun ρ hρ => by
    have ho : IsOpen {z : ℂ | |z.re - s| < min ρ (1 / 10)} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (c.isOpen_image_symm_of_subset_target ho fun z _ => D.mem_target z).mem_nhds
      ⟨c p, by simpa [hpc] using hρ, c.left_inv hps⟩
  obtain ⟨r, ρ, hr, hrρ, hρ, Ψ, hΨ, hU, ha₁, ha₂, hax⟩ := exists_straightening_pair one_ne_zero
    (γ₁ := fun u => c.symm (g₁ u)) (γ₂ := fun u => c.symm (g₂ u)) (p := p)
    (by rw [h01, c.left_inv hps]) (by rw [h02, c.left_inv hps]) e₁ e₂ d₁ d₂ hpos hnear
    (δ := 1 / 10) (by norm_num)
  have hr1 : r ≤ 1 / 10 := hrρ.trans hρ
  -- the coordinates of the disc at a point of the chart
  have hsrc : ∀ a ∈ Ψ.source, a ∈ c.source ∧ |(c a).re - s| < min ρ (1 / 10) := fun a ha => by
    obtain ⟨z, hz, rfl⟩ := hU ha
    exact ⟨c.map_target (D.mem_target z), by rwa [c.right_inv (D.mem_target z)]⟩
  have hprof : ∀ x : ℝ, |x - s| < 1 / 10 → D.profile x = 2 - x ^ 2 := fun x hx => by
    refine hD.profile_eq x ?_
    have h1 := abs_lt.1 hx
    rcases hs with rfl | rfl <;> nlinarith
  have hnorm : ∀ a ∈ Ψ.source, ‖Ψ a‖ < 1 := fun a ha =>
    mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source ha)
  have hcg : ∀ z, c (c.symm z) = z := fun z => c.right_inv (D.mem_target z)
  have hg₁' : ∀ u, (g₁ u).re = s + u ∧ (g₁ u).im = 1 := fun u => by
    simp only [hg₁, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add, and_self]
  have hg₂' : ∀ u, (g₂ u).re = s - s * u ∧ (g₂ u).im = 2 - (s - s * u) ^ 2 := fun u => by
    simp only [hg₂, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add, and_self]
  have hα : ∀ a ∈ Ψ.source, a ∈ H.alphaSet ↔ (Ψ a).im = 0 := fun a ha => by
    obtain ⟨h1, h2⟩ := hsrc a ha
    rw [D.mem_alphaSet_iff a h1]
    refine ⟨fun h => (hax a ha ((c a).re - s) (h2.trans_le (min_le_left _ _))).1 ?_, fun h => ?_⟩
    · rw [show g₁ ((c a).re - s) = c a from Complex.ext (by rw [(hg₁' _).1]; ring)
        (by rw [(hg₁' _).2, h]), c.left_inv h1]
    · have h3 := ha₁ (Ψ a).re ((Complex.abs_re_le_norm _).trans_lt (hnorm a ha))
      rw [show ((Ψ a).re : ℂ) = Ψ a from Complex.ext rfl (by simp [h]), Ψ.left_inv ha] at h3
      rw [h3, hcg, (hg₁' _).2]
  have hβ : ∀ a ∈ Ψ.source, a ∈ H.betaSet ↔ (Ψ a).re = 0 := fun a ha => by
    obtain ⟨h1, h2⟩ := hsrc a ha
    rw [D.mem_betaSet_iff a h1, hprof _ (h2.trans_le (min_le_right _ _))]
    refine ⟨fun h => (hax a ha (1 - s * (c a).re) ?_).2 ?_, fun h => ?_⟩
    · have h3 : 1 - s * (c a).re = -(s * ((c a).re - s)) := by linear_combination -hs2
      rw [h3, abs_neg, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
      exact h2.trans_le (min_le_left _ _)
    · have h3 : s - s * (1 - s * (c a).re) = (c a).re := by linear_combination (c a).re * hs2
      rw [show g₂ (1 - s * (c a).re) = c a from Complex.ext (by rw [(hg₂' _).1, h3])
        (by rw [(hg₂' _).2, h3, h]), c.left_inv h1]
    · have h3 := ha₂ (Ψ a).im ((Complex.abs_im_le_norm _).trans_lt (hnorm a ha))
      rw [show ((Ψ a).im : ℂ) * Complex.I = Ψ a from Complex.ext (by simp [h]) (by simp),
        Ψ.left_inv ha] at h3
      rw [h3, hcg, (hg₂' _).1, (hg₂' _).2]
  have hball : ∀ w ∈ ball (0 : ℂ) 1, Ψ.symm w ∈ Ψ.source ∧ Ψ (Ψ.symm w) = w := fun w hw =>
    ⟨Ψ.map_target (hΨ.target_eq ▸ hw), Ψ.right_inv (hΨ.target_eq ▸ hw)⟩
  have hcont : ContinuousOn (fun w => c (Ψ.symm w)) (ball 0 1) :=
    c.continuousOn.comp (hΨ.target_eq ▸ Ψ.continuousOn_symm) fun w hw => (hsrc _ (hball w hw).1).1
  have half : ∀ e : ℝ, |e| = 1 → |e / 2| < 1 := fun e he => by rw [abs_div, he]; norm_num
  have hre : ∀ e : ℝ, |e| = 1 → ((e / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun e he => by
    rw [mem_ball_zero_iff, Complex.norm_real]
    exact half e he
  have him : ∀ e : ℝ, |e| = 1 → ((e / 2 : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 := fun e he => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact half e he
  have hsq : ∀ x : ℝ, (s - s * x) ^ 2 = (1 - x) ^ 2 := fun x => by
    linear_combination (1 - x) ^ 2 * hs2
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨Ψ, hΨ, fun a ha => ⟨hα a ha, hβ a ha⟩, fun a ha => ⟨⟨(hsrc a ha).1, ?_⟩, ?_, ?_⟩⟩
  · have h2 := abs_lt.1 ((hsrc a ha).2.trans_le (min_le_right _ _))
    rcases hs with rfl | rfl <;> linarith
  · have key := mul_nonneg_of_halves (h := fun w => (c (Ψ.symm w)).im - 1)
      ((Complex.continuous_im.comp_continuousOn hcont).sub continuousOn_const) Complex.imCLM
      (fun w hw hne h => hne ?_) (him 1 h1) (him (-1) h1') (by simp) (by simp; norm_num) ?_ ?_
      (hΨ.target_eq ▸ Ψ.map_source ha)
    · rwa [Ψ.left_inv ha] at key
    · have h2 := (hα _ (hball w hw).1).1 ((D.mem_alphaSet_iff _ (hsrc _ (hball w hw).1).1).2
        (sub_eq_zero.1 h))
      rwa [(hball w hw).2] at h2
    · simp only [ha₂ _ (half 1 h1), hcg, (hg₂' _).2, hsq]
      nlinarith
    · simp only [ha₂ _ (half (-1) h1'), hcg, (hg₂' _).2, hsq]
      nlinarith
  · have key := mul_nonneg_of_halves
      (h := fun w => s * ((c (Ψ.symm w)).im - D.profile (c (Ψ.symm w)).re))
      (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hcont).sub
        ((D.contDiff_profile.continuous.comp Complex.continuous_re).comp_continuousOn hcont)))
      Complex.reCLM (fun w hw hne h => hne ?_) (hre 1 h1) (hre (-1) h1') (by simp)
      (by simp; norm_num) ?_ ?_ (hΨ.target_eq ▸ Ψ.map_source ha)
    · rwa [Ψ.left_inv ha] at key
    · have h2 := (hβ _ (hball w hw).1).1 ((D.mem_betaSet_iff _ (hsrc _ (hball w hw).1).1).2
        (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by rintro rfl; norm_num at hs2))))
      rwa [(hball w hw).2] at h2
    · simp only [ha₁ _ (half 1 h1), hcg, (hg₁' _).1, (hg₁' _).2]
      rw [hprof _ (by rw [add_sub_cancel_left, abs_lt]; constructor <;> linarith)]
      rcases hs with rfl | rfl <;> nlinarith
    · simp only [ha₁ _ (half (-1) h1'), hcg, (hg₁' _).1, (hg₁' _).2]
      rw [hprof _ (by rw [add_sub_cancel_left, abs_lt]; constructor <;> linarith)]
      rcases hs with rfl | rfl <;> nlinarith

/-- **The sums over the quarters at a crossing**, on the left of the small bigon and on the
right. -/
theorem IsFinger.exists_quarterSums (hD : D.IsFinger) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ, IsStraightening 1 (D.corner s) Ψ ∧
      (∀ a ∈ Ψ.source, (a ∈ H.alphaSet ↔ (Ψ a).im = 0) ∧ (a ∈ H.betaSet ↔ (Ψ a).re = 0)) ∧
      ∀ n : H.Surface → ℤ, (∀ a ∉ H.alphaSet ∪ H.betaSet,
          ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) →
        ∑ j, n (quadrantPoint (CornerChart.onUniv Ψ) j) =
            n D.above + n D.below + n D.inside + n (D.beside s) ∧
          CornerChart.alternatingSum n (CornerChart.onUniv Ψ) =
            s * (n D.above + n D.below - n D.inside - n (D.beside s)) := by
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by exact_mod_cast hs
  obtain ⟨Ψ, hΨ, hax, hsign⟩ := hD.exists_cornerChart hs'
  refine ⟨Ψ, hΨ, hax, fun n hn => ?_⟩
  -- a quarter
  have key : ∀ j : ZMod 4, ∃ z : ℂ, quadrantPoint (CornerChart.onUniv Ψ) j = D.chart.symm z ∧
      0 < (s : ℝ) * z.re ∧ 0 < (-1 : ℝ) ^ (j.val / 2) * (z.im - 1) ∧
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * (s * (z.im - D.profile z.re)) := by
    intro j
    set w : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val
    obtain ⟨hw1, hw2, hw3⟩ := (Manifold3.mem_sector_iff j w).1 (CornerChart.middle_mem_sector j)
    have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_zero_iff.2 hw1
    have ha := Ψ.map_target hwt
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsign _ ha
    have h5 := hax _ ha
    rw [D.mem_alphaSet_iff _ h1, D.mem_betaSet_iff _ h1, Ψ.right_inv hwt] at h5
    rw [Ψ.right_inv hwt] at h3 h4
    have pos : ∀ (m : ℕ) {x y : ℝ}, 0 < (-1 : ℝ) ^ m * x → 0 ≤ x * y → y ≠ 0 →
        0 < (-1 : ℝ) ^ m * y := fun m {x y} hx hxy hy => by
      have h6 : x ≠ 0 := right_ne_zero_of_mul hx.ne'
      have h7 := hxy.lt_of_ne' (mul_ne_zero h6 hy)
      refine pos_of_mul_pos_right (a := (-1 : ℝ) ^ m * x) ?_ hx.le
      have h8 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc 0 < x * y := h7
        _ = (-1 : ℝ) ^ m * x * ((-1 : ℝ) ^ m * y) := by linear_combination (-(x * y)) * h8
    refine ⟨D.chart (Ψ.symm w), (D.chart.left_inv h1).symm, h2, pos _ hw3 h3 fun h => ?_,
      pos _ hw2 h4 (mul_ne_zero (by rcases hs' with h | h <;> rw [h] <;> norm_num) fun h => ?_)⟩
    · exact (right_ne_zero_of_mul hw3.ne') (h5.1.1 (sub_eq_zero.1 h))
    · exact (right_ne_zero_of_mul hw2.ne') (h5.2.1 (sub_eq_zero.1 h))
  obtain ⟨z₀, e₀, r₀, i₀, f₀⟩ := key 0
  obtain ⟨z₁, e₁, r₁, i₁, f₁⟩ := key 1
  obtain ⟨z₂, e₂, r₂, i₂, f₂⟩ := key 2
  obtain ⟨z₃, e₃, r₃, i₃, f₃⟩ := key 3
  rw [CornerChart.alternatingSum, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, e₀, e₁, e₂, e₃]
  simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl] at i₀ f₀ i₁ f₁ i₂ f₂ i₃ f₃
  norm_num at i₀ f₀ i₁ f₁ i₂ f₂ i₃ f₃
  rcases hs with rfl | rfl
  · norm_num at r₃ f₀ f₁ f₂ f₃
    rw [hD.apply_above hn ⟨i₀, f₀⟩, hD.apply_inside hn ⟨i₁, f₁⟩, hD.apply_below hn ⟨i₂, f₂⟩,
      hD.apply_beside hn hs' ⟨by simpa using r₃, f₃, i₃⟩]
    constructor <;> ring
  · norm_num at r₂ f₀ f₁ f₂ f₃
    rw [hD.apply_inside hn ⟨i₀, f₀⟩, hD.apply_above hn ⟨i₁, f₁⟩,
      hD.apply_beside hn hs' ⟨by simpa using r₂, f₂, i₂⟩, hD.apply_below hn ⟨i₃, f₃⟩]
    constructor <;> ring

end BorderedFloer.Isotopy.BirthDisc
