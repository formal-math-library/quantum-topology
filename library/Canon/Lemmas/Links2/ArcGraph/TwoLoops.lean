/-
Two loops in the plane without two points that meet twice.
-/
import Canon.Lemmas.Links2.ArcGraph.RayLoop
import Canon.Published2.ArcGraph

/-!
# Two loops

In the plane without `0` and `1` the circle about `1` through `0` and the circle about `0` through
`1` are loops at the punctures `0` and `1`.  They meet twice, and no isotopy makes them meet less
often.
-/

namespace Published2.ArcGraph

open Filter Set Topology Teichmuller Surface.PointPush

/-- The circle about `0` through `1`, from `1` to `1`. -/
noncomputable def otherLoop (t : ℝ) : twicePuncturedPlane :=
  ⟨1 - loop t, mem_twicePuncturedPlane.2
    ⟨sub_ne_zero.2 (mem_twicePuncturedPlane.1 (loop t).2).2.symm,
      fun h => (mem_twicePuncturedPlane.1 (loop t).2).1 (sub_eq_self.1 h)⟩⟩

theorem isEmbedding_otherLoop : IsEmbedding otherLoop := by
  let h : twicePuncturedPlane ≃ₜ twicePuncturedPlane :=
    (Homeomorph.subLeft (1 : ℂ)).subtype fun w => by
      rw [mem_twicePuncturedPlane, mem_twicePuncturedPlane, and_comm]
      simp [sub_eq_zero, eq_comm (a := w)]
  exact h.isEmbedding.comp isEmbedding_loop

theorem range_otherLoop : range otherLoop = {w : twicePuncturedPlane | ‖(w : ℂ)‖ = 1} := by
  ext w
  have hw := mem_twicePuncturedPlane.1 w.2
  constructor
  · rintro ⟨t, rfl⟩
    have h : ‖(loop t : ℂ) - 1‖ = 1 := range_loop.subset (mem_range_self t)
    rwa [norm_sub_rev] at h
  · intro (h : ‖(w : ℂ)‖ = 1)
    let v : twicePuncturedPlane := ⟨1 - w, mem_twicePuncturedPlane.2
      ⟨sub_ne_zero.2 hw.2.symm, fun h => hw.1 (sub_eq_self.1 h)⟩⟩
    obtain ⟨t, ht⟩ := range_loop.superset (show ‖(v : ℂ) - 1‖ = 1 by simpa [v] using h)
    refine ⟨t, Subtype.ext ?_⟩
    show 1 - (loop t : ℂ) = w
    rw [ht]
    exact sub_sub_cancel _ _

/-- The two loops meet twice. -/
theorem loop_eq_otherLoop_iff {s t : ℝ} : loop s = otherLoop t ↔ t = -s ∧ s ^ 2 = 3 := by
  have hs := one_add_mul_I_ne_zero s
  have ht := one_add_mul_I_ne_zero t
  have h : loop s = otherLoop t ↔
      2 * (1 + (t : ℂ) * Complex.I) + 2 * (1 + (s : ℂ) * Complex.I) =
        (1 + s * Complex.I) * (1 + t * Complex.I) := by
    rw [Subtype.ext_iff]
    show 2 / (1 + (s : ℂ) * Complex.I) = 1 - 2 / (1 + (t : ℂ) * Complex.I) ↔ _
    rw [eq_sub_iff_add_eq, div_add_div _ _ hs ht, div_eq_one_iff_eq (mul_ne_zero hs ht)]
    constructor <;> intro h <;> linear_combination h
  rw [h, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat]
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl : t = -s := by linarith
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h⟩
    constructor <;> linarith

theorem encard_loop_inter_otherLoop : (range loop ∩ range otherLoop).encard = 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h : range loop ∩ range otherLoop = {loop √3, loop (-√3)} := by
    ext w
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      have hs : s ^ 2 = √3 ^ 2 := (loop_eq_otherLoop_iff.1 ht.symm).2.trans h3.symm
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 hs).imp (congrArg loop) (congrArg loop)
    · rintro (rfl | rfl)
      · exact ⟨⟨_, rfl⟩, _, (loop_eq_otherLoop_iff.2 ⟨rfl, h3⟩).symm⟩
      · exact ⟨⟨_, rfl⟩, _, (loop_eq_otherLoop_iff.2 ⟨rfl, by rwa [neg_sq]⟩).symm⟩
  rw [h, encard_pair]
  intro h
  have := isEmbedding_loop.injective h
  have : 0 < √3 := by positivity
  linarith

theorem tendsto_loop {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t => (loop t : ℂ)) l (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ‖1 + (t : ℂ) * Complex.I‖) l atTop := by
    refine tendsto_atTop_mono (fun t => ?_) hl
    simpa using Complex.abs_im_le_norm (1 + (t : ℂ) * Complex.I)
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| (h.const_div_atTop 2).congr fun t => by
    simp [loop]

/-- Every arc isotopic to the circle about `0` through `1` meets the circle about `1` through `0` at
least twice. -/
theorem two_le_encard_inter {A B : Set twicePuncturedPlane}
    (hA : IsotopyClass.mk A = IsotopyClass.mk (range loop))
    (hB : IsotopyClass.mk B = IsotopyClass.mk (range otherLoop)) : 2 ≤ (A ∩ B).encard := by
  have := locallyConnectedSpace_sphere
  have hS := Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
  obtain ⟨k, hk, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq hA.symm
  have hk' : IsotopyClass.mk (k.symm '' B) = IsotopyClass.mk (range otherLoop) :=
    (Quot.sound ⟨k.symm, isotopicB_symm_refl hk, rfl⟩ : IsotopyClass.mk B = _).symm.trans hB
  obtain ⟨h, hh, hhB⟩ := IsotopyClass.isotopicArcs_of_mk_eq hk'.symm
  obtain ⟨H, -, -, hfix, hH⟩ := exists_isotopy_extension hS.2.1.isEmbedding hS.2.2.1 hh
  have hB' : B = k '' (h '' range otherLoop) := by
    rw [hhB, ← image_comp]
    simp
  rw [hB', ← image_inter k.injective, k.injective.encard_image]
  by_contra hlt
  have hsub : (range loop ∩ h '' range otherLoop).Subsingleton :=
    encard_le_one_iff_subsingleton.1 (ENat.lt_two_iff.1 (not_le.1 hlt))
  have hfix' {q : OnePoint ℂ} (hq : q ∉ range Surface.TwicePuncturedPlane.toSphere) :
      H 1 q = q := hfix 1 q hq
  have h1 := hfix' Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere
  -- the image of the second circle stays in the disc that the first one bounds
  have hc : Continuous fun t => ‖(h (otherLoop t) : ℂ) - 1‖ :=
    ((continuous_subtype_val.comp
      (h.continuous.comp isEmbedding_otherLoop.continuous)).sub continuous_const).norm
  have hend {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
      Tendsto (fun t => ‖(h (otherLoop t) : ℂ) - 1‖) l (𝓝 0) := by
    have h2 : Tendsto (fun t => ((otherLoop t : ℂ) : OnePoint ℂ)) l (𝓝 ((1 : ℂ) : OnePoint ℂ)) := by
      have h3 := (tendsto_loop hl).const_sub 1
      rw [sub_zero] at h3
      exact (OnePoint.continuous_coe.tendsto _).comp h3
    have h3 : Tendsto (fun t => ((h (otherLoop t) : ℂ) : OnePoint ℂ)) l
        (𝓝 ((1 : ℂ) : OnePoint ℂ)) := by
      have h4 := ((H 1).continuous.tendsto _).comp h2
      rw [h1] at h4
      exact h4.congr fun t => hH (otherLoop t)
    exact tendsto_iff_norm_sub_tendsto_zero.1
      (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 h3)
  have hle (t : ℝ) : ‖(h (otherLoop t) : ℂ) - 1‖ ≤ 1 := by
    by_contra ht
    rw [not_le] at ht
    obtain ⟨a, ha, ha1⟩ := ((hend (tendsto_abs_atBot_atTop)).eventually
      (gt_mem_nhds one_pos)).and (eventually_lt_atBot t) |>.exists
    obtain ⟨b, hb, hb1⟩ := ((hend (tendsto_abs_atTop_atTop)).eventually
      (gt_mem_nhds one_pos)).and (eventually_gt_atTop t) |>.exists
    obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc ha1.le hc.continuousOn ⟨ha.le, ht.le⟩
    obtain ⟨y, hy, hy1⟩ := intermediate_value_Icc' hb1.le hc.continuousOn ⟨hb.le, ht.le⟩
    have hxy : x = y := isEmbedding_otherLoop.injective (h.injective (hsub
      ⟨range_loop.superset hx1, mem_image_of_mem _ (mem_range_self x)⟩
      ⟨range_loop.superset hy1, mem_image_of_mem _ (mem_range_self y)⟩))
    obtain rfl : x = t := le_antisymm hx.2 (hxy ▸ hy.1)
    exact ht.ne' hx1
  -- so the negative half-line joins zero and infinity outside this image
  let r : ℝ → OnePoint ℂ := fun x => ((-(x : ℂ) : ℂ) : OnePoint ℂ)
  have hr : IsPreconnected (insert OnePoint.infty (r '' Ici 0)) := by
    refine (isPreconnected_Ici.image r (OnePoint.continuous_coe.comp
      (by fun_prop : Continuous fun x : ℝ => -(x : ℂ))).continuousOn).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine mem_closure_of_tendsto (f := r) (b := atTop) (OnePoint.tendsto_coe_infty.comp ?_)
      ((eventually_ge_atTop 0).mono fun x hx => mem_image_of_mem r hx)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  have hW := hr.image (H 1).symm (H 1).symm.continuous.continuousOn
  obtain ⟨x, -, ⟨w, hw, rfl⟩, hx⟩ := hW ((↑) '' Metric.ball (0 : ℂ) 1)
    ((↑) '' Metric.closedBall (0 : ℂ) 1)ᶜ
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
    (by
      rintro _ ⟨v, hv, rfl⟩
      by_cases hx : (H 1).symm v ∈ ((↑) '' Metric.closedBall (0 : ℂ) 1 : Set (OnePoint ℂ))
      · obtain ⟨w, hw, e⟩ := hx
        refine Or.inl ⟨w, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) ?_), e⟩
        intro hw1
        have hv' : v = H 1 w := by rw [e, Homeomorph.apply_symm_apply]
        rcases eq_or_ne w 1 with rfl | hne
        · rw [h1] at hv'
          rcases hv with rfl | ⟨x, hx, rfl⟩
          · exact OnePoint.infty_ne_coe _ hv'
          · have h2 := congrArg Complex.re (OnePoint.coe_injective hv')
            simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at h2
            linarith [mem_Ici.1 hx]
        · obtain ⟨t, rfl⟩ : ∃ t, (otherLoop t : ℂ) = w := by
            let x : twicePuncturedPlane :=
              ⟨w, mem_twicePuncturedPlane.2 ⟨norm_ne_zero_iff.1 (hw1 ▸ one_ne_zero), hne⟩⟩
            have hx : x ∈ range otherLoop := range_otherLoop ▸ hw1
            exact hx.imp fun _ => congrArg Subtype.val
          have h3 : v = ((h (otherLoop t) : ℂ) : OnePoint ℂ) := hv'.trans (hH (otherLoop t))
          rcases hv with rfl | ⟨x, hx, rfl⟩
          · exact OnePoint.infty_ne_coe _ h3
          · have h4 := OnePoint.coe_injective h3
            have h5 := hle t
            rw [← h4] at h5
            have h6 := (Complex.abs_re_le_norm _).trans h5
            simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at h6
            obtain rfl : x = 0 := by linarith [mem_Ici.1 hx, (abs_le.1 h6).1]
            exact (mem_twicePuncturedPlane.1 (h (otherLoop t)).2).1 (by simpa using h4.symm)
      · exact Or.inr hx)
    ⟨((0 : ℂ) : OnePoint ℂ), ⟨((0 : ℂ) : OnePoint ℂ), Or.inr ⟨0, self_mem_Ici, by simp [r]⟩, by
      rw [Homeomorph.symm_apply_eq, hfix'
        Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere]⟩,
      0, Metric.mem_ball_self one_pos, rfl⟩
    ⟨OnePoint.infty, ⟨OnePoint.infty, mem_insert _ _, by
      rw [Homeomorph.symm_apply_eq, hfix' fun ⟨z, hz⟩ => OnePoint.coe_ne_infty _ hz]⟩,
      fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty _ hz⟩
  exact hx ⟨w, Metric.ball_subset_closedBall hw, rfl⟩

/-- The two loops are in minimal position. -/
theorem inMinimalPosition_loop_otherLoop : InMinimalPosition (range loop) (range otherLoop) := by
  refine ⟨finite_of_encard_eq_coe encard_loop_inter_otherLoop, le_antisymm ?_ ?_⟩
  · exact encard_loop_inter_otherLoop ▸ le_iInf fun A => le_iInf fun B => le_iInf fun h =>
      two_le_encard_inter h.1 h.2
  · exact iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ ⟨rfl, rfl⟩))

end Published2.ArcGraph
