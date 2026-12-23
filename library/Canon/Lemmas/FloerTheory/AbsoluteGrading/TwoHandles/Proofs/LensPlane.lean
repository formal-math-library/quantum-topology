/-
Half disc coordinates on a plane region over a segment.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.HalfPlaneRegion

/-!
# Half disc coordinates on a plane region over a segment

A bounded plane region lies between a segment of the real line and an arc with the same ends that
misses a longer segment.  The double cover of the plane that is branched over the ends of the
longer segment unwinds the arc into the upper half plane, where it is straightened to a
semicircle.  So the closure of the region is the image of the closed half disc under a smooth
injective immersion of an open set, the diameter on the segment and the semicircle on the arc.

## Main results

* `FloerTheory.AbsoluteGrading.exists_halfDisc_coordinates`: the coordinates.
-/

open scoped ContDiff Topology
open Set Filter Metric Complex
open Canon.PlaneCurves (IsHalfPlaneArc semicircle)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The double cover of the plane branched over `-L` and `L`, reached at `0` and at infinity. -/
def branchedCover (L : ℝ) (w : ℂ) : ℂ := L - 2 * L / (w ^ 2 + 1)

/-- The square of a preimage under the branched cover. -/
def preimageSq (L : ℝ) (z : ℂ) : ℂ := 2 * L / (L - z) - 1

/-- The square root off the negative reals. -/
def rightRoot (z : ℂ) : ℂ := exp (log z / 2)

variable {L l : ℝ} {w v z : ℂ}

/-- The root squares to the number. -/
theorem rightRoot_sq (hz : z ≠ 0) : rightRoot z ^ 2 = z := by
  rw [rightRoot, ← Complex.exp_nat_mul]
  conv_rhs => rw [← exp_log hz]
  congr 1
  push_cast
  ring

/-- The root is in the right half plane. -/
theorem rightRoot_re_pos (hz : z ∈ slitPlane) : 0 < (rightRoot z).re := by
  rw [rightRoot, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := neg_pi_lt_arg z
  have h2 := (arg_le_pi z).lt_of_ne (mem_slitPlane_iff_arg.1 hz).1
  constructor <;> simp only [div_ofNat_im, log_im] <;> linarith

/-- The root is smooth off the negative reals. -/
theorem contDiffAt_rightRoot (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ rightRoot z :=
  (((contDiffAt_log hz).restrict_scalars ℝ).div_const 2).cexp

/-- A number with the square prescribed is a preimage. -/
theorem branchedCover_sq (hz : z ≠ L) (hL : L ≠ 0) (hw : w ^ 2 = preimageSq L z) :
    w ^ 2 + 1 ≠ 0 ∧ branchedCover L w = z := by
  have h1 : (L : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : (2 : ℂ) * L ≠ 0 := by simp [hL]
  have h3 : w ^ 2 + 1 = 2 * L / (L - z) := by rw [hw, preimageSq]; ring
  refine ⟨h3 ▸ div_ne_zero h2 h1, ?_⟩
  rw [branchedCover, h3, div_div_cancel₀ h2]
  ring

/-- The square of a preimage. -/
theorem sq_eq_of_branchedCover_eq (hL : L ≠ 0) (h : branchedCover L w = z) (hw : w ^ 2 + 1 ≠ 0) :
    z ≠ L ∧ w ^ 2 = preimageSq L z := by
  have h2 : (2 : ℂ) * L ≠ 0 := by simp [hL]
  have hne : z ≠ L := fun e => div_ne_zero h2 hw (sub_eq_self.1 (h.trans e))
  refine ⟨hne, ?_⟩
  rw [preimageSq, ← h, branchedCover, sub_sub_cancel, div_div_cancel₀ h2]
  ring

/-- The cover has two sheets, exchanged by the sign. -/
theorem eq_or_eq_neg_of_branchedCover_eq (hL : L ≠ 0) (hw : w ^ 2 + 1 ≠ 0)
    (hv : v ^ 2 + 1 ≠ 0) (h : branchedCover L w = branchedCover L v) : w = v ∨ w = -v :=
  sq_eq_sq_iff_eq_or_eq_neg.1 ((sq_eq_of_branchedCover_eq hL h hw).2.trans
    (sq_eq_of_branchedCover_eq hL rfl hv).2.symm)

/-- The cover is smooth off its poles. -/
theorem contDiffAt_branchedCover (hw : w ^ 2 + 1 ≠ 0) : ContDiffAt ℝ ∞ (branchedCover L) w :=
  contDiffAt_const.sub ((contDiffAt_const.mul
    (((contDiffAt_id.pow 2).add contDiffAt_const).inv hw)))

/-- The derivative of the cover. -/
theorem hasDerivAt_branchedCover (hw : w ^ 2 + 1 ≠ 0) :
    HasDerivAt (branchedCover L) (4 * L * w / (w ^ 2 + 1) ^ 2) w := by
  have h := (((hasDerivAt_pow 2 w).add_const (1 : ℂ)).inv hw).const_mul (2 * (L : ℂ))
    |>.const_sub (L : ℂ)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  · simp
    ring
  · simp [branchedCover, div_eq_mul_inv]

/-- The real derivative of the cover is a multiplication. -/
theorem fderiv_branchedCover (hw : w ^ 2 + 1 ≠ 0) (x : ℂ) :
    fderiv ℝ (branchedCover L) w x = 4 * L * w / (w ^ 2 + 1) ^ 2 * x := by
  rw [((hasDerivAt_branchedCover hw).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

/-- A real point short of `L` has the square of its preimages positive. -/
theorem preimageSq_ofReal {x : ℝ} (hx : |x| < L) :
    preimageSq L (x : ℂ) = (((L + x) / (L - x) : ℝ) : ℂ) ∧ 0 < (L + x) / (L - x) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  refine ⟨?_, div_pos (neg_lt_iff_pos_add'.1 h1) (by linarith)⟩
  have h3 : (L : ℂ) - x ≠ 0 := by rw [← ofReal_sub]; exact_mod_cast (sub_pos.2 h2).ne'
  push_cast
  rw [preimageSq, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
  ring

/-- The upper half plane has its squares in the upper half plane. -/
theorem preimageSq_im_pos (hL : 0 < L) (hz : 0 < z.im) : 0 < (preimageSq L z).im := by
  have h : 0 < normSq ((L : ℂ) - z) := normSq_pos.2 fun e => hz.ne' (by
    have := congrArg Complex.im e; simpa using this)
  simp only [preimageSq, sub_im, one_im, sub_zero, div_im]
  simp
  exact div_neg_of_neg_of_pos (by nlinarith) h

/-- Off the segment from `-L` to `L` the square of a preimage is not a nonnegative real. -/
theorem neg_preimageSq_mem_slitPlane (hL : 0 < L) (hz : z ∉ ofReal '' Icc (-L) L) :
    -preimageSq L z ∈ slitPlane := by
  by_contra h
  simp only [mem_slitPlane_iff, neg_re, neg_im, not_or, not_not, neg_eq_zero, neg_pos,
    not_lt] at h
  have hzL : z ≠ L := fun e => hz ⟨L, ⟨neg_le_self hL.le, le_rfl⟩, e.symm⟩
  set r := (preimageSq L z).re
  have hr : preimageSq L z = (r : ℂ) := Complex.ext rfl (by simp [h.2])
  have hwr : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = preimageSq L z := by
    rw [hr, ← ofReal_pow, Real.sq_sqrt h.1]
  obtain ⟨-, hc⟩ := branchedCover_sq hzL hL.ne' hwr
  have hpos : 0 < Real.sqrt r ^ 2 + 1 := by positivity
  refine hz ⟨L - 2 * L / (Real.sqrt r ^ 2 + 1), ⟨?_, ?_⟩, ?_⟩
  · have : 2 * L / (Real.sqrt r ^ 2 + 1) ≤ 2 * L :=
      div_le_self (mul_nonneg zero_le_two hL.le) (le_add_of_nonneg_left (sq_nonneg (Real.sqrt r)))
    linarith
  · linarith [div_nonneg (mul_nonneg zero_le_two hL.le : (0 : ℝ) ≤ 2 * L) hpos.le]
  · rw [← hc, branchedCover]
    push_cast
    rfl

/-- A number of the right half plane is determined by its square. -/
theorem eq_of_sq_eq_of_re_pos (h : w ^ 2 = v ^ 2) (hw : 0 < w.re) (hv : 0 < v.re) : w = v := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun e => ?_
  have := congrArg Complex.re e
  simp at this
  exact hw.not_ge (this.trans_le (neg_nonpos.2 hv.le))

/-- An arc over the segment is covered by an arc of the upper half plane. -/
theorem exists_arc_lift (hl : 0 < l) (hlL : l < L) {u₀ : ℝ → ℂ} {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    (hsub : Icc 0 1 ⊆ U₀) (hu₀ : ContDiffOn ℝ ∞ u₀ U₀)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv u₀ t ≠ 0) (hinj : InjOn u₀ (Icc 0 1))
    (he : ∀ t : ℝ, t = 0 ∨ t = 1 →
      u₀ t ∈ ({(l : ℂ), -(l : ℂ)} : Set ℂ) ∧ (deriv u₀ t).im ≠ 0 ∧
        ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 → 0 < (u₀ s).im)
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ∉ ofReal '' Icc (-L) L) :
    ∃ u : ℝ → ℂ, IsHalfPlaneArc u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u t ^ 2 + 1 ≠ 0 ∧ branchedCover L (u t) = u₀ t) ∧
      0 < (u 0).re ∧ 0 < (u 1).re := by
  classical
  have hL : 0 < L := hl.trans hlL
  set q : ℝ → ℂ := fun t => preimageSq L (u₀ t)
  set u : ℝ → ℂ := fun t =>
    if t ∈ Ioo (0 : ℝ) 1 then I * rightRoot (-q t) else rightRoot (q t)
  have hq : ∀ {t}, t ∈ U₀ → u₀ t ≠ L → ContDiffAt ℝ ∞ q t := fun {t} ht hne =>
    (contDiffAt_const.mul ((contDiffAt_const.sub (hu₀.contDiffAt (hU₀.mem_nhds ht))).inv
      (sub_ne_zero.2 hne.symm))).sub contDiffAt_const
  -- at the ends
  have hend : ∀ t : ℝ, t = 0 ∨ t = 1 → u₀ t ≠ L ∧
      ∃ r : ℝ, 0 < r ∧ q t = (r : ℂ) ∧ q t ∈ slitPlane := by
    intro t ht
    obtain ⟨x, hx, hxu⟩ : ∃ x : ℝ, |x| < L ∧ u₀ t = (x : ℂ) := by
      rcases (he t ht).1 with h | h
      exacts [⟨l, by rwa [abs_of_pos hl], h⟩,
        ⟨-l, by rwa [abs_neg, abs_of_pos hl], by simpa using h⟩]
    obtain ⟨h1, h2⟩ := preimageSq_ofReal hx
    refine ⟨?_, _, h2, by rw [show q t = preimageSq L (u₀ t) from rfl, hxu, h1], ?_⟩
    · rw [hxu, Ne, ofReal_inj]
      exact ((abs_lt.1 hx).2).ne
    · rw [show q t = preimageSq L (u₀ t) from rfl, hxu, h1]
      exact ofReal_mem_slitPlane.2 h2
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ≠ L ∧ -q t ∈ slitPlane := fun t ht =>
    ⟨fun e => hoff t ht ⟨L, ⟨neg_le_self (hl.le.trans hlL.le), le_rfl⟩, e.symm⟩,
      neg_preimageSq_mem_slitPlane hL (hoff t ht)⟩
  have hnear : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ᶠ s in 𝓝 t,
      ContDiffAt ℝ ∞ (fun r => rightRoot (q r)) s ∧ u s = rightRoot (q s) := by
    intro t ht
    have htU : t ∈ U₀ := hsub (by rcases ht with rfl | rfl <;> simp)
    obtain ⟨hne, r, -, -, hslit⟩ := hend t ht
    filter_upwards [(he t ht).2.2, hU₀.mem_nhds htU,
      ((hu₀.contDiffAt (hU₀.mem_nhds htU)).continuousAt).eventually_ne hne,
      (hq htU hne).continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hslit)]
      with s h1 h2 h3 h4
    refine ⟨(contDiffAt_rightRoot h4).comp s (hq h2 h3), ?_⟩
    simp only [u]
    split_ifs with hs
    · have h5 := (hin s hs).2
      refine eq_of_sq_eq_of_re_pos ?_ ?_ (rightRoot_re_pos h4)
      · rw [rightRoot_sq (slitPlane_ne_zero h4), mul_pow, I_sq, rightRoot_sq (slitPlane_ne_zero h5)]
        ring
      · rw [I_mul_re, neg_pos, rightRoot, exp_im]
        refine mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
        · simp only [div_ofNat_im, log_im]
          linarith [arg_neg_iff.2 (show (-q s).im < 0 by
            simpa using preimageSq_im_pos hL (h1 hs))]
        · simp only [div_ofNat_im, log_im]
          linarith [neg_pi_lt_arg (-q s), Real.pi_pos]
    · rfl
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, u t ^ 2 + 1 ≠ 0 ∧ branchedCover L (u t) = u₀ t := by
    intro t ht
    by_cases hs : t ∈ Ioo (0 : ℝ) 1
    · refine branchedCover_sq (hin t hs).1 hL.ne' ?_
      simp only [u, if_pos hs]
      rw [mul_pow, I_sq, rightRoot_sq (slitPlane_ne_zero (hin t hs).2)]
      simp [q]
    · have ht' : t = 0 ∨ t = 1 := by
        by_contra h
        push Not at h
        exact hs ⟨ht.1.lt_of_ne h.1.symm, ht.2.lt_of_ne h.2⟩
      obtain ⟨hne, r, -, -, hslit⟩ := hend t ht'
      refine branchedCover_sq hne hL.ne' ?_
      simp only [u, if_neg hs]
      exact rightRoot_sq (slitPlane_ne_zero hslit)
  have hreal : ∀ t : ℝ, t = 0 ∨ t = 1 → (u t).im = 0 ∧ 0 < (u t).re := by
    intro t ht
    obtain ⟨-, r, hr, hqr, hslit⟩ := hend t ht
    have hu : u t = rightRoot (q t) := (hnear t ht).self_of_nhds.2
    rw [hu]
    refine ⟨?_, rightRoot_re_pos hslit⟩
    rw [rightRoot, hqr, exp_im, div_ofNat_im, log_im, arg_ofReal_of_nonneg hr.le]
    simp
  obtain ⟨N₀, hN₀, hN₀o, h0N⟩ := _root_.eventually_nhds_iff.1 (hnear 0 (Or.inl rfl))
  obtain ⟨N₁, hN₁, hN₁o, h1N⟩ := _root_.eventually_nhds_iff.1 (hnear 1 (Or.inr rfl))
  have hsm : ∀ t ∈ Ioo (0 : ℝ) 1 ∩ U₀ ∪ N₀ ∪ N₁, ContDiffAt ℝ ∞ u t := by
    rintro t ((⟨ht, htU⟩ | ht) | ht)
    · refine (((contDiffAt_const (c := I)).mul ((contDiffAt_rightRoot (hin t ht).2).comp t
        (hq htU (hin t ht).1).neg))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp [u, hs.1, hs.2]
    · refine (hN₀ t ht).1.congr_of_eventuallyEq ?_
      filter_upwards [hN₀o.mem_nhds ht] with s hs using (hN₀ s hs).2
    · refine (hN₁ t ht).1.congr_of_eventuallyEq ?_
      filter_upwards [hN₁o.mem_nhds ht] with s hs using (hN₁ s hs).2
  set V := Ioo (0 : ℝ) 1 ∩ U₀ ∪ N₀ ∪ N₁
  have hV : Icc (0 : ℝ) 1 ⊆ V := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl (Or.inr h0N)
    rcases ht.2.eq_or_lt with rfl | h1
    exacts [Or.inr h1N, Or.inl (Or.inl ⟨⟨h0, h1⟩, hsub ht⟩)]
  have hVo : IsOpen V := ((isOpen_Ioo.inter hU₀).union hN₀o).union hN₁o
  -- the chain rule along the arc
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv u₀ t = 4 * L * u t / (u t ^ 2 + 1) ^ 2 * deriv u t := by
    intro t ht
    have hud : HasDerivAt u (deriv u t) t :=
      ((hsm t (hV ht)).differentiableAt (by simp)).hasDerivAt
    have hc := (hasDerivAt_branchedCover (L := L) (hsq t ht).1).comp t hud
    have h0 : HasDerivAt u₀ (deriv u₀ t) t :=
      ((hu₀.contDiffAt (hU₀.mem_nhds (hsub ht))).differentiableAt (by simp)).hasDerivAt
    have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    exact huniq.eq_deriv _ (h0.hasDerivWithinAt) (hc.hasDerivWithinAt.congr_of_mem
      (fun s hs => ((hsq s hs).2).symm) ht)
  have htrans : ∀ t : ℝ, t = 0 ∨ t = 1 → (deriv u t).im ≠ 0 := fun t ht h0 => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine (he t ht).2.1 ?_
    rw [hderiv t htI,
      show u t = (((u t).re : ℝ) : ℂ) from Complex.ext rfl (by simp [(hreal t ht).1]),
      show (4 * (L : ℂ) * ((u t).re : ℂ) / (((u t).re : ℂ) ^ 2 + 1) ^ 2) =
        ((4 * L * (u t).re / ((u t).re ^ 2 + 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, h0,
      mul_zero]
  refine ⟨u, ⟨⟨V, hVo, hV, fun t ht => (hsm t ht).contDiffWithinAt⟩, fun t ht h0 => ?_, ?_,
    fun t ht => ?_, (hreal 0 (Or.inl rfl)).1, (hreal 1 (Or.inr rfl)).1, htrans 0 (Or.inl rfl),
    htrans 1 (Or.inr rfl)⟩, hsq, (hreal 0 (Or.inl rfl)).2, (hreal 1 (Or.inr rfl)).2⟩
  · exact hd t ht (by rw [hderiv t ht, h0, mul_zero])
  · exact fun s hs t ht e => hinj hs ht (by rw [← (hsq s hs).2, ← (hsq t ht).2, e])
  · simp only [u, if_pos ht, I_mul_im]
    exact rightRoot_re_pos (hin t ht).2

/-- An injective immersion of an open set of the plane into itself maps open sets to open sets. -/
theorem isOpen_image_of_injective_fderiv {f : ℂ → ℂ} {O T : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hd : ∀ w ∈ O, Function.Injective (fderiv ℝ f w)) (hT : IsOpen T)
    (hTO : T ⊆ O) : IsOpen (f '' T) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  have hcd := (hf.contDiffAt (hO.mem_nhds (hTO hw))).of_le (m := 1) (by simp)
  have hsurj : ((fderiv ℝ f w).range) = ⊤ := LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective (f := (fderiv ℝ f w).toLinearMap)).1 (hd w (hTO hw)))
  rw [← (hcd.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj hsurj]
  exact image_mem_map (hT.mem_nhds hw)

/-- The upper half of the open unit disc is connected. -/
theorem isPreconnected_halfDisc : IsPreconnected (ball (0 : ℂ) 1 ∩ {z | 0 < z.im}) :=
  ((convex_ball 0 1).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected

/-- The closed half disc is the closure of the open one. -/
theorem closedBall_inter_subset_closure :
    closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} ⊆ closure (ball (0 : ℂ) 1 ∩ {z | 0 < z.im}) := by
  rintro z ⟨hz, hzi⟩
  set p : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z + ((s / 2 : ℝ) : ℂ) * I
  refine mem_closure_of_tendsto (f := p) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
  · exact ((show Continuous p by fun_prop).tendsto' 0 z (by simp [p])).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), ?_⟩
    · simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one,
        abs_of_pos (show 0 < 1 - s from sub_pos.2 hs.2),
        abs_of_pos (show 0 < s / 2 from div_pos hs.1 zero_lt_two)]
      nlinarith [mul_le_of_le_one_right (show 0 ≤ 1 - s from sub_nonneg.2 hs.2.le) hz1, hs.1]
    · show 0 < (p s).im
      simp only [p, add_im, im_ofReal_mul, I_im, mul_one]
      nlinarith [mul_nonneg (show 0 ≤ 1 - s from sub_nonneg.2 hs.2.le) (show 0 ≤ z.im from hzi),
          hs.1]

/-- **Half disc coordinates** on a bounded region between a segment of the real line and an arc on
its ends. -/
theorem exists_halfDisc_coordinates (hl : 0 < l) (hlL : l < L) {u₀ : ℝ → ℂ} {U₀ : Set ℝ}
    (hU₀ : IsOpen U₀) (hsub : Icc 0 1 ⊆ U₀) (hu₀ : ContDiffOn ℝ ∞ u₀ U₀)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv u₀ t ≠ 0) (hinj : InjOn u₀ (Icc 0 1))
    (he : ({u₀ 0, u₀ 1} : Set ℂ) = {(l : ℂ), -(l : ℂ)})
    (hi₀ : (deriv u₀ 0).im ≠ 0) (hi₁ : (deriv u₀ 1).im ≠ 0)
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ∉ ofReal '' Icc (-L) L)
    {Z : Set ℂ} (hZ : IsOpen Z) (hZc : IsPreconnected Z) (hZb : Bornology.IsBounded Z)
    (hZoff : Disjoint Z (ofReal '' Icc (-L) L ∪ u₀ '' Icc 0 1))
    (hfr : closure Z \ Z ⊆ ofReal '' Icc (-l) l ∪ u₀ '' Icc 0 1)
    (harc : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ∈ closure Z)
    (hpos : ∀ x ∈ Icc (-l) l, ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Z → 0 < z.im)
    (habove : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → z ∈ Z) :
    ∃ (ψ : ℂ → ℂ) (Ω : Set ℂ), IsOpen Ω ∧ closedBall 0 1 ∩ {z | 0 ≤ z.im} ⊆ Ω ∧
      ContDiffOn ℝ ∞ ψ Ω ∧ InjOn ψ Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) ∧
      closure Z ⊆ ψ '' (closedBall 0 1 ∩ {z | 0 ≤ z.im}) ∧
      (∀ z : ℂ, ‖z‖ < 1 → 0 < z.im → ψ z ∈ Z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im},
        (z.im = 0 ↔ ψ z ∈ ofReal '' Icc (-L) L) ∧ (‖z‖ = 1 ↔ ψ z ∈ u₀ '' Icc 0 1) := by
  have hL : 0 < L := hl.trans hlL
  have hT : Icc (-l) l ⊆ Icc (-L) L := Icc_subset_Icc (neg_le_neg hlL.le) hlL.le
  have hmem : ∀ t : ℝ, t = 0 ∨ t = 1 → u₀ t ∈ ({(l : ℂ), -(l : ℂ)} : Set ℂ) := fun t ht =>
    he ▸ by rcases ht with rfl | rfl <;> simp
  have hreal : ∀ {x : ℂ}, x ∈ ({(l : ℂ), -(l : ℂ)} : Set ℂ) → x ∈ ofReal '' Icc (-l) l := by
    rintro x (rfl | rfl)
    exacts [⟨l, ⟨neg_le_self hl.le, le_rfl⟩, rfl⟩, ⟨-l, ⟨le_rfl, by linarith⟩, by simp⟩]
  -- the arc leaves the ends upwards
  have hup : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 → 0 < (u₀ s).im := by
    intro t ht
    obtain ⟨x, hx, hxu⟩ := hreal (hmem t ht)
    obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 (hpos x hx)
    have htU : t ∈ U₀ := hsub (by rcases ht with rfl | rfl <;> simp)
    have hxL : x ∈ Ioo (-L) L := ⟨(neg_lt_neg hlL).trans_le hx.1, hx.2.trans_lt hlL⟩
    have hc := (hu₀.contDiffAt (hU₀.mem_nhds htU)).continuousAt
    filter_upwards [hc.preimage_mem_nhds (hNo.mem_nhds (hxu ▸ hxN)),
      (continuous_re.continuousAt.comp hc).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show (u₀ t).re ∈ Ioo (-L) L by rw [← hxu]; simpa using hxL))]
      with s hs hsre hsI
    have hge : 0 ≤ (u₀ s).im := by
      exact closure_minimal (fun z hz => show (0 : ℝ) ≤ z.im from (hN z hz.1 hz.2).le)
        (isClosed_le continuous_const continuous_im) (hNo.inter_closure ⟨hs, harc s hsI⟩)
    refine hge.lt_of_ne fun h0 => hoff s hsI ⟨(u₀ s).re, Ioo_subset_Icc_self hsre, ?_⟩
    exact Complex.ext rfl (by simpa using h0)
  obtain ⟨u, hu, hucov, hu0, hu1⟩ := exists_arc_lift hl hlL hU₀ hsub hu₀ hd hinj
    (fun t ht => ⟨hmem t ht, by rcases ht with rfl | rfl <;> assumption, hup t ht⟩) hoff
  obtain ⟨F, F', hF, hF', hFl, hFr, hfix, hFup, hFim⟩ := hu.exists_straightening
  set m : ℝ := ((u 0).re + (u 1).re) / 2
  set ρ : ℝ := |(u 0).re - (u 1).re| / 2
  have hne : (u 0).re ≠ (u 1).re := fun e => zero_ne_one (hu.injOn (by simp) (by simp)
    (Complex.ext e (by rw [hu.im_zero, hu.im_one])))
  have hρ : 0 < ρ := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  have hFpos : ∀ w : ℂ, 0 < (F w).im ↔ 0 < w.im := fun w => by
    constructor <;> intro h
    · refine ((hFup w).1 h.le).lt_of_ne fun e => h.ne ?_
      rw [hfix w e.symm, e]
    · refine ((hFup w).2 h.le).lt_of_ne fun e => h.ne ?_
      rw [← hFl.injective (hfix (F w) e.symm), ← e]
  have hfix' : ∀ w : ℂ, w.im = 0 → F' w = w := fun w hw => by
    conv_lhs => rw [← hfix w hw]
    exact hFl w
  set B : ℂ → ℂ := fun ζ => F' (m + ρ * ζ)
  have hB : ContDiff ℝ ∞ B := hF'.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  set A : ℂ → ℂ := fun w => (F w - m) / ρ
  have hA : Continuous A := (hF.continuous.sub continuous_const).div_const _
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hAB : ∀ ζ, A (B ζ) = ζ := fun ζ => by
    simp only [A, B, hFr (m + ρ * ζ)]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hρc]
  have hBA : ∀ w, B (A w) = w := fun w => by
    simp only [A, B]
    rw [mul_div_cancel₀ _ hρc, add_sub_cancel, hFl w]
  have hBim : ∀ ζ, (0 < (B ζ).im ↔ 0 < ζ.im) ∧ (0 ≤ (B ζ).im ↔ 0 ≤ ζ.im) := fun ζ => by
    rw [← hFpos, ← hFup]
    simp [B, hFr (m + ρ * ζ), hρ]
  have hAcirc : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (u t)‖ = 1 := fun t ht => by
    have h := (hFim.subset ⟨u t, mem_image_of_mem u ht, rfl⟩).2
    simp only [A, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [h, div_self hρ.ne']
  have hBcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.im → B ζ ∈ u '' Icc 0 1 := fun ζ h1 h2 => by
    have h : (m : ℂ) + ρ * ζ ∈ semicircle m ρ := ⟨by simpa using mul_nonneg hρ.le h2,
      by simp [h1, abs_of_pos hρ]⟩
    obtain ⟨w, hw, he⟩ := hFim.symm.subset h
    simpa [B, ← he, hFl w] using hw
  -- the cover off its poles and away from antipodes
  set φ := branchedCover L
  set P := {w : ℂ | w ^ 2 + 1 ≠ 0}
  have hP : IsOpen P := isOpen_ne_fun (by fun_prop) continuous_const
  have hφc : ContinuousOn φ P := fun w hw =>
    (contDiffAt_branchedCover hw).continuousAt.continuousWithinAt
  set D : Set ℂ := ball 0 1 ∩ {z | 0 < z.im}
  set H : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}
  have hDH : D ⊆ H := fun z hz => ⟨ball_subset_closedBall hz.1, show 0 ≤ z.im from hz.2.le⟩
  have hHc : IsCompact H :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  set Wl := P ∩ {w | 0 < w.im} ∩ φ ⁻¹' Z
  have hWlo : IsOpen Wl := (hφc.mono inter_subset_left).isOpen_inter_preimage
    (hP.inter (isOpen_lt continuous_const continuous_im)) hZ
  obtain ⟨M, hM⟩ := hZb.exists_norm_le
  have hpole : ∀ w ∈ closure Wl, w ∈ P := by
    intro w hw h0
    have hlim : Tendsto (fun v : ℂ => ‖v ^ 2 + 1‖) (𝓝 w) (𝓝 0) := by
      refine (show Continuous fun v : ℂ => ‖v ^ 2 + 1‖ by fun_prop).tendsto' w 0 ?_
      simpa [P] using h0
    have hML : 0 < |M| + L + 1 := by positivity
    obtain ⟨v, hv, ⟨hvP, -⟩, hvZ⟩ := mem_closure_iff_nhds.1 hw _
      (hlim.eventually_lt_const (div_pos (mul_pos zero_lt_two (hl.trans_le hlL.le) : 0 < 2 * L)
          hML))
    have h1 : ‖φ v - L‖ = 2 * L / ‖v ^ 2 + 1‖ := by
      rw [show φ v - L = -(2 * L / (v ^ 2 + 1)) by simp [φ, branchedCover], norm_neg, norm_div,
        norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hL]
      simp
    have h2 : |M| + L + 1 < ‖φ v - L‖ := by
      rw [h1, lt_div_iff₀ (norm_pos_iff.2 hvP)]
      rw [mem_ofPred_eq, lt_div_iff₀ hML] at hv
      linarith
    have h3 := norm_sub_le (φ v) (L : ℂ)
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hL] at h3
    linarith [hM _ hvZ, le_abs_self M]
  -- preimages of the segment and of the arc
  have hTpre : ∀ w ∈ P, φ w ∈ ofReal '' Icc (-L) L → w.im = 0 := by
    rintro w hw ⟨x, hx, hxw⟩
    obtain ⟨hne, hsq⟩ := sq_eq_of_branchedCover_eq hL.ne' hxw.symm hw
    have hxL : x < L := hx.2.lt_of_ne fun e => hne (by rw [e])
    rcases hx.1.eq_or_lt with rfl | hxl
    · rw [preimageSq] at hsq
      have : w ^ 2 = 0 := by
        rw [hsq]
        push_cast
        rw [sub_neg_eq_add, ← two_mul, div_self (by simp [hL.ne']), sub_self]
      simpa using congrArg Complex.im (pow_eq_zero_iff two_ne_zero |>.1 this)
    · obtain ⟨hq, hqpos⟩ := preimageSq_ofReal (abs_lt.2 ⟨hxl, hxL⟩)
      rw [hq, show (((L + x) / (L - x) : ℝ) : ℂ) = ((Real.sqrt ((L + x) / (L - x)) : ℝ) : ℂ) ^ 2 by
        rw [← ofReal_pow, Real.sq_sqrt hqpos.le]] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h <;> simp [h]
  have hupre : ∀ w ∈ P, 0 ≤ w.im → ∀ t ∈ Icc (0 : ℝ) 1, φ w = u₀ t →
      w = u t ∨ w.im = 0 := by
    intro w hw hwi t ht he'
    refine (eq_or_eq_neg_of_branchedCover_eq hL.ne' hw (hucov t ht).1
      (he'.trans (hucov t ht).2.symm)).imp_right fun e => le_antisymm ?_ hwi
    rw [e, neg_im, neg_nonpos]
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hu.im_zero.ge
    rcases ht.2.eq_or_lt with rfl | h1
    exacts [hu.im_one.ge, (hu.im_pos t ⟨h0, h1⟩).le]
  -- the open half disc covers part of the region
  have hside : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ x : ℝ, |x| < L → u₀ t = x →
      (u t).re ^ 2 = (L + x) / (L - x) := by
    intro t ht x hx hxt
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have h := (sq_eq_of_branchedCover_eq hL.ne' ((hucov t htI).2.trans hxt) (hucov t htI).1).2
    have him : (u t).im = 0 := by
      rcases ht with rfl | rfl
      exacts [hu.im_zero, hu.im_one]
    rw [(preimageSq_ofReal hx).1, show u t = (((u t).re : ℝ) : ℂ) from
      Complex.ext rfl (by simp [him]), ← ofReal_pow] at h
    exact ofReal_inj.1 h
  have hmid : ‖A 1‖ < 1 := by
    have hlt : |l| < L := by rwa [abs_of_pos hl]
    have h1 : ∀ t : ℝ, t = 0 ∨ t = 1 → 0 < (u t).re → u₀ t = (l : ℂ) → 1 < (u t).re := by
      intro t ht hp hu'
      refine (sq_lt_sq₀ zero_le_one hp.le).1 ?_
      rw [hside t ht l hlt hu', one_pow, one_lt_div (sub_pos.2 hlL)]
      exact lt_add_of_lt_of_nonneg (sub_lt_self _ hl) hl.le
    have h2 : ∀ t : ℝ, t = 0 ∨ t = 1 → 0 < (u t).re → u₀ t = -(l : ℂ) → (u t).re < 1 := by
      intro t ht hp hu'
      refine (sq_lt_sq₀ hp.le zero_le_one).1 ?_
      rw [hside t ht (-l) (by rwa [abs_neg]) (by rw [hu']; simp), one_pow,
        div_lt_one (sub_pos.2 ((neg_le_self hl.le).trans_lt hlL))]
      linarith
    have hA1 : ‖A 1‖ = |1 - m| / ρ := by
      show ‖(F 1 - m) / (ρ : ℂ)‖ = _
      rw [hfix 1 (by simp), ← ofReal_one, ← ofReal_sub, norm_div, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ]
    rw [hA1, div_lt_one hρ, abs_lt]
    rcases hmem 0 (Or.inl rfl) with e | e <;> rcases hmem 1 (Or.inr rfl) with e' | e'
    · exact absurd (hinj (by simp) (by simp) (e.trans e'.symm)) zero_ne_one
    · have := h1 0 (Or.inl rfl) hu0 e
      have := h2 1 (Or.inr rfl) hu1 e'
      simp only [m, ρ, abs_of_pos (show 0 < (u 0).re - (u 1).re by linarith)]
      constructor <;> linarith
    · have := h2 0 (Or.inl rfl) hu0 e
      have := h1 1 (Or.inr rfl) hu1 e'
      simp only [m, ρ, abs_of_neg (show (u 0).re - (u 1).re < 0 by linarith)]
      constructor <;> linarith
    · exact absurd (hinj (by simp) (by simp) (e.trans e'.symm)) zero_ne_one
  have hW1 : (B '' D ∩ Wl).Nonempty := by
    set p : ℝ → ℂ := fun s => 1 + (s : ℂ) * I
    have hp : Tendsto p (𝓝[>] 0) (𝓝 1) :=
      ((show Continuous p by fun_prop).tendsto' 0 1 (by simp [p])).mono_left nhdsWithin_le_nhds
    have h1P : (1 : ℂ) ∈ P := by norm_num [P]
    have hφ1 : Tendsto (fun s => φ (p s)) (𝓝[>] 0) (𝓝 0) := by
      have h : φ 1 = 0 := by simp [φ, branchedCover]; ring
      exact h ▸ (hφc.continuousAt (hP.mem_nhds h1P)).tendsto.comp hp
    obtain ⟨s, hs0, hs1, hs2, hs3, hsP⟩ : ∃ s, 0 < s ∧ 0 < (φ (p s)).im ∧ (0 < (φ (p s)).im →
        φ (p s) ∈ Z) ∧ ‖A (p s)‖ < 1 ∧ p s ∈ P := by
      have hA' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖A (p s)‖ < 1 :=
        ((hA.norm.tendsto 1).comp hp).eventually_lt_const hmid
      obtain ⟨s, ⟨⟨hs, h1⟩, h2⟩, h3⟩ :=
        ((((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        (hφ1.eventually habove)).and hA').and (hp.eventually (hP.mem_nhds h1P))).exists
      refine ⟨s, hs, ?_, h1, h2, h3⟩
      have hn : 0 < normSq (p s ^ 2 + 1) := normSq_pos.2 h3
      have him : (φ (p s)).im = 2 * L * (2 * s) / normSq (p s ^ 2 + 1) := by
        simp [φ, branchedCover, div_im, p, sq]
        ring
      rw [him]
      exact div_pos (mul_pos (mul_pos zero_lt_two (hl.trans_le hlL.le)) (mul_pos two_pos hs)) hn
    refine ⟨p s, ⟨A (p s), ⟨mem_ball_zero_iff.2 hs3, ?_⟩, hBA _⟩, ⟨hsP, ?_⟩, hs2 hs1⟩
    · show 0 < (A (p s)).im
      rw [← (hBim _).1, hBA]
      simpa [p] using hs0
    · simpa [p] using hs0
  have hWl : B '' D ⊆ Wl := by
    have hBD := isPreconnected_halfDisc.image B hB.continuous.continuousOn
    refine hBD.subset_of_closure_inter_subset hWlo hW1 ?_
    rintro w ⟨hw, ζ, hζ, rfl⟩
    have hwP := hpole _ hw
    have hwi : 0 < (B ζ).im := (hBim ζ).1.2 hζ.2
    refine ⟨⟨hwP, hwi⟩, by_contra fun hn => ?_⟩
    have hcl : φ (B ζ) ∈ closure Z :=
      ((hφc.continuousAt (hP.mem_nhds hwP)).continuousWithinAt.mem_closure hw fun v hv => hv.2)
    rcases hfr ⟨hcl, hn⟩ with h | ⟨t, ht, h⟩
    · exact hwi.ne' (hTpre _ hwP (image_mono hT h))
    · rcases hupre _ hwP hwi.le t ht h.symm with e | e
      · have h1 := hAcirc t ht
        rw [← e, hAB] at h1
        exact (mem_ball_zero_iff.1 hζ.1).ne h1
      · exact hwi.ne' e
  set K := B '' H
  have hK : IsCompact K := hHc.image hB.continuous
  have hKP : K ⊆ P := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hpole _ (closure_mono hWl (image_closure_subset_closure_image hB.continuous
      ⟨ζ, closedBall_inter_subset_closure hζ, rfl⟩))
  have hlow : ∀ ζ ∈ H, ζ.im = 0 → (B ζ).im = 0 ∧ 0 < (B ζ).re := by
    intro ζ hζ h0
    have h := hfix' (m + ρ * ζ) (by simp [h0])
    refine ⟨by simp [B, h, h0], ?_⟩
    have hb := abs_le.1 ((abs_re_le_norm ζ).trans (mem_closedBall_zero_iff.1 hζ.1))
    have hmρ : ρ < m := by
      simp only [m, ρ]
      rcases abs_cases ((u 0).re - (u 1).re) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    simp only [B, h, add_re, ofReal_re, re_ofReal_mul]
    nlinarith [hρ]
  have hKneg : ∀ w ∈ K, -w ∉ K := by
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨η, hη, e⟩
    have h1 : 0 ≤ (B ζ).im := (hBim ζ).2.2 hζ.2
    have h2 : 0 ≤ (B η).im := (hBim η).2.2 hη.2
    have h0 : (B ζ).im = 0 := by rw [e, neg_im] at h2; linarith
    have h0' : (B η).im = 0 := by rw [e, neg_im, h0, neg_zero]
    have hz : ∀ {ξ}, ξ ∈ H → (B ξ).im = 0 → ξ.im = 0 := fun {ξ} hξ hb =>
      ((show 0 ≤ ξ.im from hξ.2).eq_or_lt.resolve_right fun h => ((hBim ξ).1.2 h).ne' hb).symm
    have h3 := (hlow ζ hζ (hz hζ h0)).2
    have h4 := (hlow η hη (hz hη h0')).2
    rw [e, neg_re] at h4
    exact h4.not_ge (neg_nonpos.2 h3.le)
  -- a neighbourhood of the half disc without antipodes
  set W₁ := P ∩ {w | infDist w K < infDist (-w) K}
  have hW₁ : IsOpen W₁ := hP.inter (isOpen_lt (continuous_infDist_pt K)
    ((continuous_infDist_pt K).comp continuous_neg))
  have hKne : K.Nonempty := ⟨B 0, 0, by simp [H], rfl⟩
  have hKW : K ⊆ W₁ := fun w hw => ⟨hKP hw, by
    show infDist w K < infDist (-w) K
    rw [infDist_zero_of_mem hw]
    exact (hK.isClosed.notMem_iff_infDist_pos hKne).1 (hKneg w hw)⟩
  set Ω := B ⁻¹' W₁
  have hΩ : IsOpen Ω := hW₁.preimage hB.continuous
  set ψ := φ ∘ B
  have hψ : ContDiffOn ℝ ∞ ψ Ω := fun ζ hζ =>
    ((contDiffAt_branchedCover hζ.1).comp ζ hB.contDiffAt).contDiffWithinAt
  have hW0 : ∀ w ∈ W₁, w ≠ 0 := fun w hw h => by
    have := hw.2
    simp [h] at this
  have hdψ : ∀ ζ ∈ Ω, Function.Injective (fderiv ℝ ψ ζ) := fun ζ hζ => by
    rw [fderiv_comp ζ ((contDiffAt_branchedCover hζ.1).differentiableAt (by simp))
      (hB.differentiable (by simp) ζ)]
    rw [ContinuousLinearMap.coe_comp]
    refine Function.Injective.comp (fun x y e => ?_) ?_
    · rw [fderiv_branchedCover hζ.1, fderiv_branchedCover hζ.1] at e
      exact mul_left_cancel₀ (div_ne_zero (by simp [hL.ne', hW0 _ hζ]) (pow_ne_zero 2 hζ.1)) e
    · have hAd : DifferentiableAt ℝ A (B ζ) :=
        ((hF.differentiable (by simp) _).sub_const _).mul_const _ |>.congr_of_eventuallyEq
          (Eventually.of_forall fun w => div_eq_mul_inv _ _)
      have h := fderiv_comp ζ hAd (hB.differentiable (by simp) ζ)
      rw [show A ∘ B = id from funext hAB, fderiv_id] at h
      exact fun x y e => by
        have hx := DFunLike.congr_fun h x
        have hy := DFunLike.congr_fun h y
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, e] at hx hy
        exact hx.trans hy.symm
  have hψi : InjOn ψ Ω := fun ζ hζ η hη e => by
    have hBinj : Function.Injective B := Function.LeftInverse.injective hAB
    refine hBinj ((eq_or_eq_neg_of_branchedCover_eq hL.ne' hζ.1 hη.1 e).resolve_right fun h => ?_)
    have h1 : infDist (B ζ) K < infDist (-B ζ) K := hζ.2
    have h2 : infDist (B η) K < infDist (-B η) K := hη.2
    rw [h, neg_neg] at h1
    exact h1.not_ge h2.le
  have hHΩ : H ⊆ Ω := fun ζ hζ => hKW ⟨ζ, hζ, rfl⟩
  have hinner : ψ '' D ⊆ Z := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (hWl ⟨ζ, hζ, rfl⟩).2
  have hdiam : ∀ ζ ∈ H, ζ.im = 0 → ψ ζ ∈ ofReal '' Icc (-L) L := by
    intro ζ hζ h0
    set x := (B ζ).re
    have hx : B ζ = (x : ℂ) := Complex.ext rfl (by simp [(hlow ζ hζ h0).1])
    have h1 : 2 * L / (x ^ 2 + 1) ≤ 2 * L :=
      div_le_self (mul_nonneg zero_le_two (hl.le.trans hlL.le))
          (le_add_of_nonneg_left (sq_nonneg x))
    have h2 : 0 ≤ 2 * L / (x ^ 2 + 1) := by positivity
    refine ⟨L - 2 * L / (x ^ 2 + 1), ⟨by linarith, sub_le_self _ h2⟩, ?_⟩
    simp [ψ, φ, branchedCover, hx]
  have hbd : ∀ ζ ∈ H, ζ ∉ D → ψ ζ ∈ ofReal '' Icc (-L) L ∪ u₀ '' Icc 0 1 := by
    intro ζ hζ hn
    rcases (show 0 ≤ ζ.im from hζ.2).eq_or_lt with h | h
    · exact Or.inl (hdiam ζ hζ h.symm)
    · have h1 : ‖ζ‖ = 1 := (mem_closedBall_zero_iff.1 hζ.1).antisymm
        (not_lt.1 fun hlt => hn ⟨mem_ball_zero_iff.2 hlt, h⟩)
      obtain ⟨t, ht, e⟩ := hBcirc ζ h1 h.le
      exact Or.inr ⟨t, ht, by simp [ψ, φ, ← e, (hucov t ht).2]⟩
  have hcompact : IsCompact (ψ '' H) :=
    hHc.image_of_continuousOn (hψ.continuousOn.mono hHΩ)
  have hDo : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hcover : Z ⊆ ψ '' D := by
    refine hZc.subset_of_closure_inter_subset
      (isOpen_image_of_injective_fderiv hΩ hψ hdψ hDo (hDH.trans hHΩ)) ?_ ?_
    · obtain ⟨w, hw⟩ := hW1
      obtain ⟨ζ, hζ, rfl⟩ := hw.1
      exact ⟨ψ ζ, hw.2.2, ζ, hζ, rfl⟩
    · rintro z ⟨hz, hzZ⟩
      obtain ⟨ζ, hζ, rfl⟩ := closure_minimal (image_mono hDH) hcompact.isClosed hz
      exact ⟨ζ, by_contra fun hn => disjoint_left.1 hZoff hzZ (hbd ζ hζ hn), rfl⟩
  refine ⟨ψ, Ω, hΩ, hHΩ, hψ, hψi, hdψ,
    (closure_mono hcover).trans (closure_minimal (image_mono hDH) hcompact.isClosed),
    fun ζ h1 h2 => hinner ⟨ζ, ⟨mem_ball_zero_iff.2 h1, h2⟩, rfl⟩, fun ζ hζ => ⟨⟨hdiam ζ hζ,
      fun h => ?_⟩, fun h => ?_, fun h => ?_⟩⟩
  · by_contra h0
    have hpos' : 0 < (B ζ).im :=
      (hBim ζ).1.2 ((show 0 ≤ ζ.im from hζ.2).lt_of_ne (Ne.symm h0))
    exact hpos'.ne' (hTpre _ (hKP ⟨ζ, hζ, rfl⟩) h)
  · obtain ⟨t, ht, e⟩ := hBcirc ζ h hζ.2
    exact ⟨t, ht, by simp [ψ, φ, ← e, (hucov t ht).2]⟩
  · obtain ⟨t, ht, e⟩ := h
    have hmemH : A (u t) ∈ H := by
      refine ⟨mem_closedBall_zero_iff.2 (hAcirc t ht).le, (hBim _).2.1 ?_⟩
      rw [hBA]
      rcases ht.1.eq_or_lt with rfl | h0
      · exact hu.im_zero.ge
      rcases ht.2.eq_or_lt with rfl | h1
      exacts [hu.im_one.ge, (hu.im_pos t ⟨h0, h1⟩).le]
    rw [← hψi (hHΩ hmemH) (hHΩ hζ) (by simp [ψ, φ, hBA, (hucov t ht).2, e])]
    exact hAcirc t ht

end FloerTheory.AbsoluteGrading
