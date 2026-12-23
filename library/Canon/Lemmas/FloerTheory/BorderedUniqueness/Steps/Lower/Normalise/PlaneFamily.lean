/-
The isotopy of the plane model of a slide from the new curve to the band sum.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.BandSumLevel
import Canon.Lemmas.Manifold.ZeroSetFamily

/-!
# The isotopy from the new curve to the band sum

The band sum along a bridge is the zero set of `Y ^ 2 - f X`.  The means of `q` and `f` have
zero sets in the region of the model where the two differ, and one field crosses all of them: the
ordinate, together with a small abscissa pointing out of the curves at their crossings with the
axis.  The flow along the means carries the new curve onto the band sum.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsSlidePlane.eventually_exists_family`: the isotopy.
-/

open Set Filter Complex
open scoped ContDiff Topology

namespace FloerTheory.BorderedUniqueness.Lower

variable {a q f F : ℝ → ℝ} {m r r₁ k κ c γ ζ : ℝ}

/-- If `w` is positive at the zeros of `u` in a compact set, some positive multiple of `w` added to
`u` is positive wherever `u` is not negative there. -/
theorem exists_pos_forall_add_mul_pos {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {u w : α → ℝ} (hu : Continuous u) (hw : Continuous w)
    (h0 : ∀ p ∈ K, u p = 0 → 0 < w p) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ p ∈ K, 0 ≤ u p → 0 < u p + σ * w p := by
  have h : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ p ∈ K, 0 < σ → 0 ≤ u p → 0 < u p + σ * w p := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    rcases lt_trichotomy (u p) 0 with hlt | heq | hgt
    · filter_upwards [((hu.comp continuous_snd).tendsto ((0 : ℝ), p)).eventually
        (eventually_lt_nhds hlt)] with z hz _ h0'
      exact absurd h0' (not_le.2 hz)
    · filter_upwards [((hw.comp continuous_snd).tendsto ((0 : ℝ), p)).eventually
        (eventually_gt_nhds (h0 p hp heq))] with z hz hσ hz0
      exact add_pos_of_nonneg_of_pos hz0 (mul_pos hσ hz)
    · have hc : Continuous fun z : ℝ × α => u z.2 + z.1 * w z.2 := by fun_prop
      filter_upwards [(hc.tendsto ((0 : ℝ), p)).eventually
        (eventually_gt_nhds (show (0 : ℝ) < u p + 0 * w p by rwa [zero_mul, add_zero]))] with z hz
        _ _
      exact hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨δ / 2, half_pos hδ, fun p hp => hball _ ?_ p hp (half_pos hδ)⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

namespace IsSlidePlane

variable {O C : Set ℂ} (h : IsSlidePlane a q m r r₁ O C)
include h

/-- The new curve is above a positive height over the gap and a little before it. -/
theorem exists_pos_lt_new : ∃ ν : ℝ, 0 < ν ∧ ∀ X ∈ Icc (r₁ - ν) m, ν ≤ q X := by
  have hr := h.pos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (h.contDiff_new.continuous.continuousAt
    (x := r₁) |>.preimage_mem_nhds (Ioi_mem_nhds (h.new_pos r₁ ⟨le_rfl, by linarith [h.lt]⟩)))
  have hpos : ∀ X ∈ Icc (r₁ - δ / 2) m, 0 < q X := fun X hX => by
    rcases le_or_gt r₁ X with hle | hlt
    · exact h.new_pos X ⟨hle, by linarith [hX.2]⟩
    · refine hball (?_ : X ∈ Metric.ball r₁ δ)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hX.1]
  obtain ⟨μ, hμ, hμq⟩ := isCompact_Icc.exists_forall_le'
    h.contDiff_new.continuous.continuousOn hpos
  exact ⟨min (δ / 2) μ, lt_min (half_pos hδ) hμ, fun X hX => (min_le_right _ _).trans
    (hμq X ⟨by linarith [hX.1, min_le_left (δ / 2) μ], hX.2⟩)⟩

/-- A level near the circle is below the new curve or below the axis. -/
theorem eventually_level_lt_new : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ X, r₁ ≤ X →
    r ^ 2 + d - (X - m) ^ 2 < q X ∨ r ^ 2 + d - (X - m) ^ 2 < 0 := by
  have hr := h.pos
  have hcont : Continuous fun X => q X - (r ^ 2 - (X - m) ^ 2) :=
    h.contDiff_new.continuous.sub (by fun_prop)
  have hpos : ∀ X ∈ Icc r₁ (m + r), 0 < q X - (r ^ 2 - (X - m) ^ 2) := fun X hX => by
    rcases lt_or_ge X (m - r) with hlt | hge
    · nlinarith [h.new_pos X hX]
    · linarith [h.circle_lt_new X ⟨hge, hX.2⟩]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (hpos (m + r) ⟨by linarith [h.lt], le_rfl⟩)))
  obtain ⟨μ, hμ, hμq⟩ := (isCompact_Icc (a := r₁) (b := m + r + δ / 2)).exists_forall_le'
    hcont.continuousOn (a := 0) fun X hX => by
      rcases le_or_gt X (m + r) with hle | hlt
      · exact hpos X ⟨hX.1, hle⟩
      · refine hball (?_ : X ∈ Metric.ball (m + r) δ)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hX.2]
  filter_upwards [eventually_lt_nhds hμ,
    eventually_lt_nhds (show (0 : ℝ) < (r + δ / 2) ^ 2 - r ^ 2 by nlinarith)] with d hd hd' X hX
  rcases le_or_gt X (m + r + δ / 2) with hle | hlt
  · left
    linarith [hμq X ⟨hX, hle⟩]
  · right
    nlinarith

/-- **The flow from the new curve** to the zero set of `Y ^ 2 - f X`, for `f` the slid curve up to
`Xl`, low in between and a level about the circle from `Xr` on, fixing the circle. -/
theorem exists_family_of_level {Xl Xr d : ℝ} (hf : ContDiff ℝ ∞ f) (hd : 0 < d)
    (hXl : Xl < r₁) (hXr : Xr ∈ Ioo r₁ m) (hleft : ∀ X ≤ Xl, f X = a X)
    (hright : ∀ X, Xr ≤ X → f X = r ^ 2 + d - (X - m) ^ 2)
    (hmid : ∀ X ∈ Icc Xl Xr, 0 < f X ∧ f X < q X ∧ a X ≤ f X ∧ r ^ 2 - (X - m) ^ 2 < f X)
    (hlevel : ∀ X, r₁ ≤ X →
      r ^ 2 + d - (X - m) ^ 2 < q X ∨ r ^ 2 + d - (X - m) ^ 2 < 0) :
    ∃ Θ, Manifold.IsSupportedFamily (O \ Metric.sphere (m : ℂ) r) Θ ∧
      ∀ z : ℂ, z.im ^ 2 = q z.re ↔ (Θ 1 z).im ^ 2 = f (Θ 1 z).re := by
  have hr := h.pos
  set H : ℝ × ℝ → ℝ := fun p => (1 - p.1) * q p.2 + p.1 * f p.2 with hH
  set H' : ℝ × ℝ → ℝ := fun p => (1 - p.1) * deriv q p.2 + p.1 * deriv f p.2 with hH'
  -- past `Xl` a mean that is not negative lies between the curves
  have hbetween : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, Xl ≤ X → 0 ≤ H (t, X) →
      f X < q X ∧ f X ≤ H (t, X) ∧ H (t, X) ≤ q X ∧ a X ≤ H (t, X) ∧
        r ^ 2 - (X - m) ^ 2 < H (t, X) := fun t ht X hX h0 => by
    have hmean : f X ≤ q X → f X ≤ H (t, X) ∧ H (t, X) ≤ q X := fun hfq =>
      ⟨by simp only [hH]; nlinarith [ht.2], by simp only [hH]; nlinarith [ht.1]⟩
    rcases le_or_gt X Xr with hle | hlt
    · obtain ⟨-, h2, h3, h4⟩ := hmid X ⟨hX, hle⟩
      obtain ⟨h5, h6⟩ := hmean h2.le
      exact ⟨h2, h5, h6, h3.trans h5, h4.trans_le h5⟩
    · have hX' : r₁ < X := hXr.1.trans hlt
      have hfq : f X < q X := by
        have hfX := hright X hlt.le
        rcases hlevel X hX'.le with hq | hneg
        · linarith
        · by_contra hge
          simp only [hH] at h0
          nlinarith [ht.1, ht.2, not_lt.1 hge]
      obtain ⟨h5, h6⟩ := hmean hfq.le
      refine ⟨hfq, h5, h6, (h.left_neg X hX').le.trans h0, lt_of_lt_of_le ?_ h5⟩
      rw [hright X hlt.le]
      linarith
  -- the crossings with the axis
  have hroot : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → H p = 0 → p.2 < Xl ∨ m < p.2 := by
    rintro ⟨t, X⟩ ht h0
    by_contra hc
    obtain ⟨hX, hXm⟩ : Xl ≤ X ∧ X ≤ m := by simpa [not_or] using hc
    obtain ⟨-, h2, -⟩ := hbetween t ht X hX h0.ge
    have hfpos : 0 < f X := by
      rcases le_or_gt X Xr with hle | hlt
      · exact (hmid X ⟨hX, hle⟩).1
      · have := (hmid Xr ⟨by linarith [hXr.1], le_rfl⟩).1
        rw [hright X hlt.le]
        rw [hright Xr le_rfl] at this
        nlinarith
    linarith
  set φ : ℝ → ℝ := fun X => 2 * Real.smoothTransition ((X - r₁) / (m - r₁)) - 1
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).sub contDiff_const
  have hsign : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → H p = 0 → 0 < -(φ p.2 * H' p) := by
    rintro ⟨t, X⟩ ht h0
    have hgap : 0 < m - r₁ := by linarith [h.lt]
    rcases hroot _ ht h0 with hlt | hgt
    · have hd' : deriv f X = deriv a X := Filter.EventuallyEq.deriv_eq <| by
        filter_upwards [eventually_lt_nhds hlt] with u hu using hleft u hu.le
      have hpos := h.deriv_pos_of_root X (hlt.trans hXl) t ht
        (by rw [← hleft X hlt.le]; exact h0)
      simp only [φ, hH', hd', Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show X - r₁ ≤ 0 by linarith) hgap.le)]
      linarith
    · have hXr' : Xr < X := hXr.2.trans hgt
      have hd' : deriv f X = -(2 * (X - m)) := by
        rw [(show f =ᶠ[𝓝 X] fun u => r ^ 2 + d - (u - m) ^ 2 by
          filter_upwards [eventually_gt_nhds hXr'] with u hu using hright u hu.le).deriv_eq]
        simp
      have hneg := h.deriv_neg_of_root X hgt d hd.le t ht (by
        simp only [hH, hright X hXr'.le] at h0
        linarith)
      simp only [φ, hH', hd', Real.smoothTransition.one_of_one_le
        ((one_le_div hgap).2 (show m - r₁ ≤ X - r₁ by linarith))]
      linarith
  have hHc : Continuous H :=
    ((continuous_const.sub continuous_fst).mul (h.contDiff_new.continuous.comp continuous_snd)).add
      (continuous_fst.mul (hf.continuous.comp continuous_snd))
  have hH'c : Continuous H' := ((continuous_const.sub continuous_fst).mul
    ((h.contDiff_new.continuous_deriv (by simp)).comp continuous_snd)).add
      (continuous_fst.mul ((hf.continuous_deriv (by simp)).comp continuous_snd))
  obtain ⟨σ, -, hσ⟩ := exists_pos_forall_add_mul_pos
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h.isCompact.image Complex.continuous_re))
    (hHc.const_mul 2) ((hφ.continuous.comp continuous_snd).mul hH'c).neg
    fun p hp h0 => hsign p hp.1 (by simpa using h0)
  set G : ℝ → ℂ → ℝ := fun t z => z.im ^ 2 - H (t, z.re)
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 := by
    have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    exact ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2).sub
      (((contDiff_const.sub contDiff_fst).mul (h.contDiff_new.comp hre)).add
        (contDiff_fst.mul (hf.comp hre)))
  -- between the curves the means stay in the region
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, G t z = 0 → z ∈ C ∨ ∀ s, G s z = 0 := fun t ht z hz => by
    have hz' : z.im ^ 2 = H (t, z.re) := sub_eq_zero.1 hz
    have h0 : 0 ≤ H (t, z.re) := hz' ▸ sq_nonneg _
    by_cases hqf : q z.re = f z.re
    · right
      intro s
      have hsame : ∀ s, H (s, z.re) = q z.re := fun s => by simp only [hH, ← hqf]; ring
      show z.im ^ 2 - H (s, z.re) = 0
      rw [hz', hsame, hsame, sub_self]
    obtain ⟨h1, h2, h3, h4⟩ : a z.re ≤ H (t, z.re) ∧ r ^ 2 - (z.re - m) ^ 2 ≤ H (t, z.re) ∧
        H (t, z.re) ≤ q z.re ∧ q z.re ≠ a z.re := by
      rcases le_or_gt Xl z.re with hX | hX
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hbetween t ht _ hX h0
        refine ⟨h4, h5.le, h3, fun hqa => ?_⟩
        rcases le_or_gt z.re Xr with hle | hlt
        · linarith [(hmid z.re ⟨hX, hle⟩).2.2.1]
        · linarith [h.left_neg z.re (hXr.1.trans hlt)]
      · have hfa := hleft z.re hX.le
        have haq : a z.re ≤ q z.re := by
          by_contra hlt
          have ha : a z.re < 0 := lt_of_not_ge fun hge =>
            hlt (h.left_le_new _ (hX.trans hXl) hge)
          simp only [hH, hfa] at h0
          nlinarith [ht.1, ht.2, not_le.1 hlt]
        refine ⟨?_, le_trans ?_ h0, ?_, fun hqa => hqf (hqa.trans hfa.symm)⟩
        · simp only [hH, hfa]
          nlinarith [ht.2]
        · nlinarith [h.lt]
        · simp only [hH, hfa]
          nlinarith [ht.1]
    exact Or.inl ((h.mem_region z (hz'.symm ▸ h1) (hz'.symm ▸ h2)
      (hz'.symm ▸ h3)).resolve_right h4)
  -- one field crosses all the means
  set v : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm (σ * φ z.re, z.im)
  have hv : ContDiff ℝ ∞ v := Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (hφ.comp Complex.reCLM.contDiff)).prodMk Complex.imCLM.contDiff)
  have htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ C, G t z = 0 → fderiv ℝ (G t) z (v z) ≠ 0 :=
      fun t ht z hz h0 => by
    have hz' : z.im ^ 2 = H (t, z.re) := sub_eq_zero.1 h0
    have hdH : HasDerivAt (fun X => H (t, X)) (H' (t, z.re)) z.re :=
      (((h.contDiff_new.differentiable (by simp) z.re).hasDerivAt).const_mul (1 - t)).add
        (((hf.differentiable (by simp) z.re).hasDerivAt).const_mul t)
    have hD : HasFDerivAt (G t) _ z := (Complex.imCLM.hasFDerivAt.pow 2).sub
      (hdH.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
    rw [hD.fderiv]
    have hpos := hσ (t, z.re) ⟨ht, z, hz, rfl⟩ (by
      show 0 ≤ 2 * H (t, z.re)
      linarith [sq_nonneg z.im])
    refine ne_of_gt ?_
    simp only [v, sub_apply, smul_apply, Complex.imCLM_apply, Complex.reCLM_apply,
      Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.neg_apply, Pi.mul_apply,
      Function.comp_apply] at hpos ⊢
    nlinarith
  -- the means miss the circle
  set C' : Set ℂ := C ∩ Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ C) ∩ {p | G p.1 p.2 = 0})
  have hC' : IsCompact C' := h.isCompact.inter (((isCompact_Icc.prod h.isCompact).inter_right
    (isClosed_eq hG.continuous continuous_const)).image continuous_snd)
  have hCO : C' ⊆ O \ Metric.sphere (m : ℂ) r := by
    rintro _ ⟨hzC, ⟨t, z⟩, ⟨⟨ht, -⟩, h0⟩, rfl⟩
    refine ⟨h.subset hzC, fun hsph => ?_⟩
    have hz' : z.im ^ 2 = H (t, z.re) := sub_eq_zero.1 h0
    have hcirc : (z.re - m) ^ 2 + z.im ^ 2 = r ^ 2 := by
      rw [← mem_sphere_iff_norm.1 hsph, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rcases le_or_gt Xl z.re with hX | hX
    · linarith [(hbetween t ht _ hX (hz' ▸ sq_nonneg _)).2.2.2.2]
    · nlinarith [h.lt, sq_nonneg z.im]
  obtain ⟨Θ, hΘ, hiff⟩ := Manifold.exists_isSupportedFamily_zeroSet hG
    (h.isOpen.sdiff Metric.isClosed_sphere) hC' hCO
    (fun t ht z hz => (hfix t ht z hz).imp_left fun hC =>
      ⟨hC, (t, z), ⟨⟨ht, hC⟩, hz⟩, rfl⟩) hv fun t ht z hz => htr t ht z hz.1
  refine ⟨Θ, hΘ, fun z => ?_⟩
  have := (hiff 1 (right_mem_Icc.2 zero_le_one) z).symm
  simpa [G, hH, sub_eq_zero] using this

/-- **The isotopy of the plane from the new curve to the band sum.** -/
theorem eventually_exists_family (hB : IsBridge a F m r r₁ k κ c γ ζ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (g : ℝ → ℝ) (Θ : ℝ → ℂ → ℂ),
      ContinuousOn g (Icc 0 (1 - η)) ∧ g 0 = ε ∧ g (1 - η) = ε ∧
      (∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε) ∧
      (∀ y ∈ Ioo 0 (1 - η), DifferentiableAt ℝ g y) ∧
      Manifold.IsSupportedFamily (O \ Metric.sphere (m : ℂ) r) Θ ∧
      ∀ z : ℂ, z.im ^ 2 = q z.re ↔ Θ 1 z ∈ planeSumSet a F g c m r κ k ε η := by
  obtain ⟨ν, hν, hνq⟩ := h.exists_pos_lt_new
  have hlim : Tendsto (fun η => κ * Real.arctan η) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_arctan.tendsto 0).const_mul κ
  have hd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ X, r₁ ≤ X →
      r ^ 2 + κ * Real.arctan η - (X - m) ^ 2 < q X ∨
        r ^ 2 + κ * Real.arctan η - (X - m) ^ 2 < 0 :=
    nhdsWithin_le_nhds (hlim.eventually h.eventually_level_lt_new)
  filter_upwards [hB.eventually_exists_bandSum hν] with ε hε
  filter_upwards [hε, hd, self_mem_nhdsWithin] with η ⟨f, g, Xl, Xr, hf, hgc, hg0, hg1, hgε, hgd,
    hXl, hXr, hleft, hright, hmid, hset⟩ hlevel hη
  obtain ⟨Θ, hΘ, hiff⟩ := h.exists_family_of_level hf
    (mul_pos hB.spread_pos (Real.arctan_pos.2 (mem_Ioi.1 hη))) hXl.2
    ⟨by linarith [hB.gap, hB.shift_pos, hXr.1], hXr.2⟩ hleft hright
    (fun X hX => ⟨(hmid X hX).1, (hmid X hX).2.1.trans_le (hνq X ⟨hXl.1.le.trans hX.1,
      hX.2.trans hXr.2.le⟩), (hmid X hX).2.2⟩) hlevel
  exact ⟨g, Θ, hgc, hg0, hg1, hgε, hgd, hΘ, fun z => (hiff z).trans (hset _)⟩

end IsSlidePlane

end FloerTheory.BorderedUniqueness.Lower
