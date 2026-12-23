/-
The star chart of a leaf inside that of a node, around the solid torus of one slot.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.Clasper.SlotDir
import Canon.Lemmas.Clasper.TreeSurgery.NodeShear

/-!
# A leaf inside a node

The framed link of a node is that of three leaves, one for each slot.  This file finds the star
charts of these leaves inside the chart of the node: a positive embedding of the domain of a leaf
into the domain of a disk-leaf which fixes the standard solid torus and the box around the band,
such that its images at the three slots of a node are disjoint.

The embedding first widens the hole of the annulus until it fills the circle of the solid torus,
then draws in what lies beyond this circle on the side away from the band, and last flattens the
heights towards those of the core, since the solid tori of two slots cross over each other.

## Main results

* `FurtherTheory.HomologyCylinders.exists_zoneChart`: the chart at one slot.
* `FurtherTheory.HomologyCylinders.exists_slotChart`: the charts at the three slots.
* `FurtherTheory.HomologyCylinders.slotRot_mem_nodeDomain`: the domain of a disk-leaf, turned to a
  slot, lies in that of a node.
-/

open Set Function Metric Clasper TreeSurgery
open scoped Manifold ContDiff Topology
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one)

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-! ### The hole of the annulus -/

/-- **Widening the hole.**  A positive diffeomorphism of the plane moves the points off the closed
disc of radius `2/5` off the part `Re ζ ≤ 167/100` of the disc of radius `193/100` about `1`, and
fixes all points outside a slightly larger region. -/
theorem exists_holeMap : ∃ θ : ℂ → ℂ, ContDiff ℝ ∞ θ ∧ Injective θ ∧
    (∀ ζ, 0 < (fderiv ℝ θ ζ).det) ∧
    (∀ ζ, (194 / 100 ≤ ‖ζ - 1‖ ∨ 168 / 100 ≤ ζ.re) → θ ζ = ζ) ∧
    (∀ ζ, ¬ (194 / 100 ≤ ‖ζ - 1‖ ∨ 168 / 100 ≤ ζ.re) → ‖θ ζ - 1‖ < 194 / 100) ∧
    ∀ ζ, 2 / 5 ≤ ‖ζ‖ → 193 / 100 < ‖θ ζ - 1‖ ∨ 167 / 100 < (θ ζ).re := by
  let U : Set ℂ := ball 1 (194 / 100) ∩ {ζ | ζ.re < 168 / 100}
  let K : Set ℂ := closedBall 1 (193 / 100) ∩ {ζ | ζ.re ≤ 167 / 100}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hc : (0 : ℂ) ∈ U := ⟨by simp; norm_num, by simp⟩
  have hstar : StarConvex ℝ 0 U :=
    ((convex_ball _ _).inter (convex_halfSpace_re_lt _)).starConvex hc
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_re continuous_const)
  have hKU : K ⊆ U := fun ζ h => ⟨closedBall_subset_ball (by norm_num) h.1,
    lt_of_le_of_lt (show ζ.re ≤ 167 / 100 from h.2) (by norm_num)⟩
  obtain ⟨ψ, hsupp, hψ⟩ := SupportedIsotopy.exists_compress hU hstar hK hKU
    (ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 2 / 5 by norm_num))
  have hψs : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ.invFun p.1 p.2 := by
    have h := ψ.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hψs' : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ.toFun p.1 p.2 := by
    have h := ψ.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hmem : ∀ ζ, ζ ∈ U ↔ ¬ (194 / 100 ≤ ‖ζ - 1‖ ∨ 168 / 100 ≤ ζ.re) := fun ζ => by
    simp [U, dist_eq_norm]
  refine ⟨ψ.invFun 1, hψs.comp (contDiff_const.prodMk contDiff_id),
    LeftInverse.injective (ψ.right_inv 1),
    Knot.det_fderiv_pos_of_isotopy hψs hψs' ψ.right_inv ψ.invFun_zero 1, fun ζ h => ?_,
    fun ζ h => ?_, fun ζ h => ?_⟩
  · exact ψ.inv_fixed 1 fun hs => (hmem ζ).1 (hsupp hs) h
  · rw [← hmem] at h
    by_cases hs : ζ ∈ ψ.support
    · simpa [dist_eq_norm] using (hsupp (ψ.mapsTo_support_inv 1 hs)).1
    · rw [ψ.inv_fixed 1 hs]
      simpa [dist_eq_norm] using h.1
  · by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have := hψ (ψ.invFun 1 ζ) ⟨by simpa [dist_eq_norm] using hn.1, hn.2⟩
    rw [ψ.right_inv, mem_ball_zero_iff] at this
    linarith

/-! ### Beyond the circle -/

/-- The cap of the logarithm of the distance from the centre: the identity up to `206/100`, and
bounded by `207/100`. -/
def capLog (u : ℝ) : ℝ :=
  capAbove (Real.log (206 / 100)) (Real.log (207 / 100) - Real.log (206 / 100)) u

/-- The two bounds of the cap are different. -/
theorem capLog_width : 0 < Real.log (207 / 100) - Real.log (206 / 100) :=
  sub_pos.2 (Real.log_lt_log (by norm_num) (by norm_num))

/-- The logarithm of the distance from the centre after the cap in the direction of cosine `c`. -/
def drawnLog (c u : ℝ) : ℝ := u + (1 - step (28 / 100) (30 / 100) c) * (capLog u - u)

/-- The plane drawn in towards the circle of radius `2` about `0`, away from the band. -/
def drawIn (z : ℂ) : ℂ :=
  Real.exp (drawnLog (z.re / ‖z‖) (Real.log ‖z‖) - Real.log ‖z‖) • z

/-- In every direction the distance increases with positive speed. -/
theorem exists_hasDerivAt_drawnLog (c u : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (drawnLog c) d u := by
  obtain ⟨d, hd, -, h⟩ := exists_hasDerivAt_capAbove (a := Real.log (206 / 100)) capLog_width u
  refine ⟨1 + (1 - step (28 / 100) (30 / 100) c) * (d - 1), ?_,
    (hasDerivAt_id u).add ((h.sub (hasDerivAt_id u)).const_mul _)⟩
  have h0 := step_nonneg (28 / 100) (30 / 100) c
  have h1 := step_le_one (28 / 100) (30 / 100) c
  rcases h1.eq_or_lt with h | h
  · rw [h]; norm_num
  · nlinarith

/-- In every direction the distance is strictly increasing. -/
theorem strictMono_drawnLog (c : ℝ) : StrictMono (drawnLog c) :=
  strictMono_of_hasDerivAt_pos (fun u => (exists_hasDerivAt_drawnLog c u).choose_spec.2)
    fun u => (exists_hasDerivAt_drawnLog c u).choose_spec.1

/-- The map in logarithmic polar coordinates. -/
theorem drawIn_exp (z : ℂ) :
    drawIn (Complex.exp z) =
      Complex.exp (drawnLog (Real.cos z.im) z.re + (z.im : ℂ) * Complex.I) := by
  have hn : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
  have hc : (Complex.exp z).re / ‖Complex.exp z‖ = Real.cos z.im := by
    rw [hn, Complex.exp_re, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [drawIn, hc, hn, Real.log_exp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rhs; rw [← Complex.re_add_im z]
  push_cast
  ring


/-- The distance is kept in the directions of the band and up to `206/100`. -/
theorem drawnLog_of_le {c u : ℝ} (h : 30 / 100 ≤ c ∨ u ≤ Real.log (206 / 100)) :
    drawnLog c u = u := by
  rcases h with h | h
  · rw [drawnLog, step_of_ge (by norm_num) h, sub_self, zero_mul, add_zero]
  · rw [drawnLog, capLog, capAbove_of_le capLog_width h, sub_self, mul_zero, add_zero]

/-- The points in the directions of the band and those up to the distance `206/100` are fixed. -/
theorem drawIn_eq_self {z : ℂ} (h : 30 / 100 * ‖z‖ ≤ z.re ∨ ‖z‖ ≤ 206 / 100) : drawIn z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [drawIn]
  have hz' := norm_pos_iff.2 hz
  rw [drawIn, drawnLog_of_le, sub_self, Real.exp_zero, one_smul]
  exact h.imp (fun h => (le_div_iff₀ hz').2 h) fun h => Real.log_le_log hz' h

/-- The distance from the centre of an image. -/
theorem norm_drawIn {z : ℂ} (hz : z ≠ 0) :
    ‖drawIn z‖ = Real.exp (drawnLog (z.re / ‖z‖) (Real.log ‖z‖)) := by
  rw [drawIn, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_sub,
    Real.exp_log (norm_pos_iff.2 hz), div_mul_cancel₀ _ (norm_pos_iff.2 hz).ne']

/-- Every point moves towards the centre, on its ray. -/
theorem exists_drawIn_eq_smul (z : ℂ) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ drawIn z = s • z := by
  refine ⟨_, Real.exp_pos _, Real.exp_le_one_iff.2 ?_, rfl⟩
  have h0 := step_le_one (28 / 100) (30 / 100) (z.re / ‖z‖)
  have h1 : capLog (Real.log ‖z‖) ≤ Real.log ‖z‖ := capAbove_le_self capLog_width
  rw [drawnLog]
  nlinarith

/-- Drawing in is injective. -/
theorem drawIn_injective : Injective drawIn := by
  intro z w e
  obtain ⟨s, hs, -, hz⟩ := exists_drawIn_eq_smul z
  obtain ⟨r, hr, -, hw⟩ := exists_drawIn_eq_smul w
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hz, hw, smul_zero, eq_comm, smul_eq_zero] at e
    exact (e.resolve_left hr.ne').symm
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [hz, hw, smul_zero, smul_eq_zero] at e
    exact e.elim hs.ne' hz0
  have h1 : w = (s / r) • z := by
    rw [hz, hw] at e
    rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ hr.ne']
  have hsr : 0 < s / r := div_pos hs hr
  have hc : w.re / ‖w‖ = z.re / ‖z‖ := by
    rw [h1, norm_smul, Real.norm_of_nonneg hsr.le, Complex.smul_re, smul_eq_mul,
      mul_div_mul_left _ _ hsr.ne']
  have hn := congrArg norm e
  rw [norm_drawIn hz0, norm_drawIn hw0, hc] at hn
  have hl := Real.log_injOn_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 hw0)
    ((strictMono_drawnLog _).injective (Real.exp_injective hn))
  rw [drawIn, drawIn, hc, hl] at e
  exact smul_right_injective ℂ (Real.exp_pos _).ne' e

/-- Points beyond the distance `193/100` stay beyond it. -/
theorem lt_norm_drawIn {z : ℂ} (h : 193 / 100 < ‖z‖) : 193 / 100 < ‖drawIn z‖ := by
  rcases le_or_gt ‖z‖ (206 / 100) with h' | h'
  · rwa [drawIn_eq_self (.inr h')]
  · have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have := strictMono_drawnLog (z.re / ‖z‖) (Real.log_lt_log (by norm_num) h')
    rw [drawnLog_of_le (.inr le_rfl), ← Real.exp_lt_exp, ← norm_drawIn hz,
      Real.exp_log (by norm_num)] at this
    linarith

/-- An image lies within the distance `208/100` or on the side of the band. -/
theorem norm_drawIn_lt_or (z : ℂ) : ‖drawIn z‖ < 208 / 100 ∨ 58 / 100 < (drawIn z).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [drawIn]
  have hz' := norm_pos_iff.2 hz
  rcases le_or_gt (z.re / ‖z‖) (28 / 100) with h | h
  · left
    have h1 : capLog (Real.log ‖z‖) ≤ Real.log (207 / 100) :=
      (capAbove_le capLog_width).trans_eq (by ring)
    rw [norm_drawIn hz, drawnLog, step_of_le (by norm_num) h, sub_zero, one_mul, add_sub_cancel]
    refine (Real.exp_le_exp.2 h1).trans_lt ?_
    rw [Real.exp_log (by norm_num)]
    norm_num
  · refine (lt_or_ge ‖drawIn z‖ (208 / 100)).imp_right fun h1 => ?_
    obtain ⟨s, hs, -, e⟩ := exists_drawIn_eq_smul z
    rw [lt_div_iff₀ hz'] at h
    rw [e, norm_smul, Real.norm_of_nonneg hs.le] at h1
    rw [e, Complex.smul_re, smul_eq_mul]
    nlinarith

/-- Drawing in is smooth with positive Jacobian. -/
theorem smoothPosAt_drawIn (p : ℝ × ℂ) : SmoothPosAt (fun q : ℝ × ℂ => (q.1, drawIn q.2)) p := by
  rcases lt_or_ge ‖p.2‖ (206 / 100) with h | h
  · refine (smoothPosAt_id p).congr ?_
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds h]
      with q hq
    exact Prod.ext rfl (drawIn_eq_self (.inr (le_of_lt hq))).symm
  · have h0 : p.2 ≠ 0 := norm_pos_iff.1 (by linarith)
    set p' : ℝ × ℂ := (p.1, Complex.log p.2)
    have hexp : (p'.1, Complex.exp p'.2) = p := Prod.ext rfl (Complex.exp_log h0)
    obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_drawnLog (Real.cos p'.2.im) p'.2.re
    have hcap : ContDiff ℝ ∞ capLog := contDiff_iff_contDiffAt.2 fun x =>
      contDiffAt_capAbove _ contDiffAt_const contDiffAt_id
    have hG : ContDiff ℝ ∞ fun q : ℝ × ℂ => drawnLog (Real.cos q.2.im) q.2.re := by
      have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
      have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
      exact hre.add ((contDiff_const.sub
        ((contDiff_step _ _).comp (Real.contDiff_cos.comp him))).mul ((hcap.comp hre).sub hre))
    have hre : SmoothPosAt (updRe fun q : ℝ × ℂ => drawnLog (Real.cos q.2.im) q.2.re) p' := by
      have hdiff := hG.differentiable (by simp) p'
      refine ⟨contDiffAt_updRe hG.contDiffAt, ?_⟩
      rw [det_fderiv_updRe hdiff]
      have hγ : HasDerivAt (fun t : ℝ => ((p'.1, (t : ℂ) + (p'.2.im : ℂ) * Complex.I) : ℝ × ℂ))
          (0, 1) p'.2.re := by
        have h := ((hasDerivAt_id p'.2.re).ofReal_comp).add_const ((p'.2.im : ℂ) * Complex.I)
        refine (HasDerivAt.prodMk (hasDerivAt_const p'.2.re p'.1) h).congr_deriv ?_
        simp
      have e : (p'.1, (p'.2.re : ℂ) + (p'.2.im : ℂ) * Complex.I) = p' := by
        rw [Complex.re_add_im]
      have h1 := (e.symm ▸ hdiff.hasFDerivAt :
        HasFDerivAt _ _ (p'.1, (p'.2.re : ℂ) + (p'.2.im : ℂ) * Complex.I)).comp_hasDerivAt
          p'.2.re hγ
      have h2 := h1.unique (hder.congr_of_eventuallyEq (.of_forall fun t => by simp))
      simp only [e] at h2
      rw [h2]
      exact hd
    have := SmoothPosAt.of_comp (φ := fun q : ℝ × ℂ => (q.1, drawIn q.2)) (smoothPosAt_exp p')
      ((smoothPosAt_exp _).comp hre) (.of_forall fun q => Prod.ext rfl (drawIn_exp q.2))
    rwa [hexp] at this


/-! ### The heights -/

/-- The height flattened towards that of the core at slot `0`, away from the band. -/
def flatHeight (p : ℝ × ℂ) : ℝ :=
  p.1 + (1 - step (16 / 10) (17 / 10) p.2.re) *
    (capBetween (1 / 10) (1 / 20) (p.1 - heightPoly p.2) - (p.1 - heightPoly p.2))

/-- The flattened height is smooth. -/
theorem contDiff_flatHeight : ContDiff ℝ ∞ flatHeight := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hP : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 - heightPoly q.2 :=
    contDiff_fst.sub ((Complex.imCLM.contDiff.comp
      ((contDiff_snd.sub contDiff_const).pow 3)).neg.div_const _)
  have hcap : ContDiff ℝ ∞ (capBetween (1 / 10) (1 / 20)) := contDiff_iff_contDiffAt.2 fun x =>
    ((contDiffAt_capAbove _ contDiffAt_const contDiffAt_id).sub
      (contDiffAt_capAbove _ contDiffAt_const contDiffAt_id.neg)).sub contDiffAt_id
  exact contDiff_fst.add ((contDiff_const.sub ((contDiff_step _ _).comp hre)).mul
    ((hcap.comp hP).sub hP))

/-- The flattened height increases with the height. -/
theorem exists_hasDerivAt_flatHeight (h : ℝ) (ζ : ℂ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => flatHeight (t, ζ)) d h := by
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_capBetween (a := 1 / 10) (η := 1 / 20) (by norm_num)
    (by norm_num) (h - heightPoly ζ)
  have h1 : HasDerivAt (fun t : ℝ => t - heightPoly ζ) 1 h := (hasDerivAt_id h).sub_const _
  have h2 : HasDerivAt (fun t => capBetween (1 / 10) (1 / 20) (t - heightPoly ζ)) (d * 1) h :=
    HasDerivAt.comp (h₂ := capBetween (1 / 10) (1 / 20)) h hder h1
  refine ⟨1 + (1 - step (16 / 10) (17 / 10) ζ.re) * (d * 1 - 1), ?_,
    (hasDerivAt_id h).add ((h2.fun_sub h1).const_mul (1 - step (16 / 10) (17 / 10) ζ.re))⟩
  have h0 := step_nonneg (16 / 10) (17 / 10) ζ.re
  have h1 := step_le_one (16 / 10) (17 / 10) ζ.re
  rcases h1.eq_or_lt with h | h
  · rw [h]; norm_num
  · nlinarith

/-- Flattening the heights is smooth with positive Jacobian. -/
theorem smoothPosAt_flatHeight (p : ℝ × ℂ) : SmoothPosAt (updFst flatHeight) p := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_flatHeight p.1 p.2
  exact smoothPosAt_updFst_of_hasDerivAt hd contDiff_flatHeight.contDiffAt h

/-- Over each point of the plane the flattened height is strictly increasing. -/
theorem strictMono_flatHeight (ζ : ℂ) : StrictMono fun t => flatHeight (t, ζ) :=
  strictMono_of_hasDerivAt_pos (fun t => (exists_hasDerivAt_flatHeight t ζ).choose_spec.2)
    fun t => (exists_hasDerivAt_flatHeight t ζ).choose_spec.1

/-- Flattening the heights is injective. -/
theorem updFst_flatHeight_injective : Injective (updFst flatHeight) := by
  rintro ⟨a, ζ⟩ ⟨b, ζ'⟩ e
  obtain rfl : ζ = ζ' := congrArg Prod.snd e
  rw [(strictMono_flatHeight ζ).injective (congrArg Prod.fst e)]

/-- The height is kept beyond the abscissa `17/10` and within `1/10` of the core. -/
theorem flatHeight_eq_self {p : ℝ × ℂ} (h : 17 / 10 ≤ p.2.re ∨ |p.1 - heightPoly p.2| ≤ 1 / 10) :
    flatHeight p = p.1 := by
  rcases h with h | h
  · rw [flatHeight, step_of_ge (by norm_num) h, sub_self, zero_mul, add_zero]
  · rw [flatHeight, capBetween_of_abs_le (by norm_num) h, sub_self, mul_zero, add_zero]

/-- Up to the abscissa `16/10` the flattened heights are within `15/100` of the core. -/
theorem abs_flatHeight_sub_le {p : ℝ × ℂ} (h : p.2.re ≤ 16 / 10) :
    |flatHeight p - heightPoly p.2| ≤ 15 / 100 := by
  have e : flatHeight p - heightPoly p.2 = capBetween (1 / 10) (1 / 20) (p.1 - heightPoly p.2) := by
    rw [flatHeight, step_of_le (by norm_num) h]
    ring
  rw [e]
  exact (abs_capBetween_le (by norm_num) (by norm_num)).1.trans (by norm_num)

/-- The flattened height has the bounds which the height and the core have. -/
theorem abs_flatHeight_lt {p : ℝ × ℂ} {r : ℝ} (h : |p.1| < r)
    (h' : p.2.re < 17 / 10 → |heightPoly p.2| < r) : |flatHeight p| < r := by
  rcases le_or_gt (17 / 10) p.2.re with hr | hr
  · rwa [flatHeight_eq_self (.inl hr)]
  have hP := abs_lt.1 (h' hr)
  have hp := abs_lt.1 h
  have h1 := step_le_one (16 / 10) (17 / 10) p.2.re
  have hfix : flatHeight (heightPoly p.2, p.2) = heightPoly p.2 :=
    flatHeight_eq_self (.inr (by norm_num))
  have hcap := abs_le.1 (abs_capBetween_le (a := 1 / 10) (η := 1 / 20)
    (x := p.1 - heightPoly p.2) (by norm_num) (by norm_num)).2
  have e : flatHeight p = p.1 + (1 - step (16 / 10) (17 / 10) p.2.re) *
    (capBetween (1 / 10) (1 / 20) (p.1 - heightPoly p.2) - (p.1 - heightPoly p.2)) := rfl
  rw [abs_lt]
  rcases le_total (heightPoly p.2) p.1 with h2 | h2
  · have h3 : heightPoly p.2 ≤ flatHeight p :=
      hfix.ge.trans ((strictMono_flatHeight p.2).monotone h2)
    rw [abs_of_nonneg (sub_nonneg.2 h2)] at hcap
    exact ⟨by linarith, by nlinarith⟩
  · have h3 : flatHeight p ≤ heightPoly p.2 :=
      ((strictMono_flatHeight p.2).monotone h2).trans hfix.le
    rw [abs_of_nonpos (sub_nonpos.2 h2)] at hcap
    exact ⟨by nlinarith, by linarith⟩

/-! ### The zone of a slot -/

/-- The points near the ring which carries the solid torus at slot `0`, at the heights around
those of its core. -/
def slotRing : Set (ℝ × ℂ) :=
  {p | 192 / 100 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 208 / 100 ∧ |p.1 - heightPoly p.2| < 1 / 5}

/-- The zone of slot `0`: the part of the domain of a disk-leaf near the ring of the solid torus,
and all of it near the band. -/
def slotZone : Set (ℝ × ℂ) := {p | p ∈ diskLeafDomain ∧ (79 / 50 < p.2.re ∨ p ∈ slotRing)}

/-- Over a crossing of the rings at slots `0` and `1` their heights are different. -/
theorem slotRot_one_notMem_slotRing {p : ℝ × ℂ} (hp : p ∈ slotRing) :
    slotRot 1 p ∉ slotRing := by
  intro hq
  have key : ∀ {z : ℂ}, 192 / 100 < ‖z - 1‖ → ‖z - 1‖ < 208 / 100 →
      (192 / 100) ^ 2 ≤ Complex.normSq (z - 1) ∧ Complex.normSq (z - 1) ≤ (208 / 100) ^ 2 :=
    fun h h' => by
      rw [← Complex.sq_norm]
      exact ⟨pow_le_pow_left₀ (by norm_num) h.le 2, pow_le_pow_left₀ (norm_nonneg _) h'.le 2⟩
  have e : (starRingEnd ℂ) (slotDir 1) * (slotRot 1 p).2 = p.2 := by
    show (starRingEnd ℂ) (slotDir 1) * (slotDir 1 * p.2) = p.2
    rw [conj_slotDir_mul_cancel]
  have h1 := key hp.1 hp.2.1
  have h2 := key hq.1 hq.2.1
  rw [← e] at h1
  have h := heightPoly_sub_nextHeight h2.1 h2.2 h1.1 h1.2
  rw [nextHeight, e] at h
  have h3 := abs_lt.1 hp.2.2
  have h4 := abs_lt.1 hq.2.2
  have h5 : (slotRot 1 p).1 = p.1 := rfl
  linarith

/-- The ring of another slot stays away from the band. -/
theorem re_slotRot_lt {k : Fin 3} (hk : k ≠ 0) {p : ℝ × ℂ} (hp : ‖p.2 - 1‖ < 208 / 100) :
    (slotRot k p).2.re < 79 / 50 := by
  have h0 : (slotDir k).re = -1 / 2 := by
    rw [slotDir_eq_cases]
    fin_cases k <;> simp at hk ⊢
  have h1 := Complex.re_le_norm (slotDir k * (p.2 - 1))
  rw [norm_mul, norm_slotDir, one_mul, mul_sub, mul_one, Complex.sub_re, h0] at h1
  show (slotDir k * p.2).re < _
  linarith

/-- The domain of a disk-leaf, turned to a slot, lies in the domain of a node. -/
theorem slotRot_mem_nodeDomain (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotRot k p ∈ nodeDomain := by
  rcases hp with h | h
  · refine Or.inl ⟨h.1, ?_⟩
    show ‖slotDir k * p.2‖ < 3
    rw [norm_mul, norm_slotDir, one_mul]
    exact h.2
  · exact Or.inr (mem_iUnion.2 ⟨k, p, h, rfl⟩)

/-- The zones of two slots are disjoint. -/
theorem slotRot_notMem_slotZone {k : Fin 3} (hk : k ≠ 0) {p : ℝ × ℂ} (hp : p ∈ slotZone) :
    slotRot k p ∉ slotZone := by
  rintro ⟨-, hq⟩
  obtain ⟨hd, hp⟩ := hp
  have hk' : -k ≠ 0 := neg_ne_zero.2 hk
  have e : slotRot (-k) (slotRot k p) = p := by
    simp only [slotRot, ← mul_assoc, ← slotDir_add, neg_add_cancel, slotDir_zero, one_mul]
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have h1 : (3 / 2 : ℝ) < (slotRotInv k (slotRot k p)).2.re := by
      rw [slotRotInv_slotRot]
      linarith
    have h2 := re_slotRotInv_le_of_ne (slotRot_mem_nodeDomain k hd) (Ne.symm hk) h1
    have h3 : slotRotInv 0 (slotRot k p) = slotRot k p := by simp [slotRotInv, slotDir]
    rw [h3] at h2
    linarith
  · have := re_slotRot_lt hk' hq.2.1
    rw [e] at this
    linarith
  · linarith [re_slotRot_lt hk hp.2.1]
  · obtain rfl | rfl : k = 1 ∨ k = -1 := by
      clear e hk' hq
      revert k
      decide
    · exact slotRot_one_notMem_slotRing hp hq
    · refine slotRot_one_notMem_slotRing hq ?_
      rw [neg_neg] at e
      rwa [e]

/-! ### The chart -/

/-- The heights of the core, extended to the disc of radius `3` about `1`, stay below `1`. -/
theorem abs_heightPoly_lt {ζ : ℂ} (h : ‖ζ - 1‖ < 3) : |heightPoly ζ| < 1 := by
  have h1 := (Complex.abs_im_le_norm ((ζ - 1) ^ 3)).trans
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) h.le 3))
  rw [heightPoly, abs_div, abs_neg, div_lt_one (by norm_num)]
  exact h1.trans_lt (by norm_num)

/-- A disk-leaf domain is a thickened region of the plane, star-shaped about `1`. -/
theorem mem_diskLeafDomain_of_smul {h h' : ℝ} {ζ : ℂ} (hζ : (h, 1 + ζ) ∈ diskLeafDomain)
    (hh : |h'| < 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : (h', 1 + s • ζ) ∈ diskLeafDomain := by
  rcases hζ with hζ | ⟨-, h1, h2, h3⟩
  · refine Or.inl ⟨hh, ?_⟩
    have e : 1 + s • ζ = (1 - s) • (1 : ℂ) + s • (1 + ζ) := by
      rw [smul_add, sub_smul, one_smul]; ring
    have h1 : ‖1 + ζ‖ < 3 := hζ.2
    show ‖1 + s • ζ‖ < 3
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg (sub_nonneg.2 hs1),
      norm_one]
    rcases hs1.eq_or_lt with rfl | hs1 <;> nlinarith
  · simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at h1 h2 h3
    refine Or.inr ⟨hh, ?_, ?_, ?_⟩ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add,
        Complex.smul_re, Complex.smul_im, smul_eq_mul]
    · nlinarith
    · nlinarith
    · rw [abs_mul, abs_of_nonneg hs]
      nlinarith [abs_nonneg ζ.im]

/-- **A leaf in the zone of a slot.**  A positive embedding of the domain of a leaf into the zone of
slot `0` fixes the box around the band and the solid torus. -/
theorem exists_zoneChart : ∃ σ : ℝ × ℂ → ℝ × ℂ, Injective σ ∧
    (∀ p ∈ leafDomain, SmoothPosAt σ p ∧ σ p ∈ slotZone) ∧ (∀ q ∈ stdOverlap, σ q = q) ∧
    ∀ q ∈ tubeRegion, σ q = q := by
  obtain ⟨θ, hθ, hθi, hθ', hθfix, hθin, hθout⟩ := exists_holeMap
  let a : ℝ × ℂ → ℝ × ℂ := Prod.map id θ
  let b : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, 1 + drawIn (q.2 - 1))
  have ha : ∀ p, SmoothPosAt a p := fun p =>
    smoothPosAt_productMap contDiff_id (by simp) hθ (hθ' p.2)
  have hb : ∀ p, SmoothPosAt b p := fun p => by
    have h1 : ∀ (c : ℂ) (q : ℝ × ℂ), SmoothPosAt (Prod.map id (c + ·)) q := fun c q =>
      smoothPosAt_productMap contDiff_id (by simp) (contDiff_const.add contDiff_id) (by
        rw [fderiv_const_add, fderiv_fun_id]
        simp [ContinuousLinearMap.det])
    refine (((h1 1 _).comp (smoothPosAt_drawIn _)).comp (h1 (-1) p)).congr (.of_forall fun q => ?_)
    show (q.1, 1 + drawIn (-1 + q.2)) = (q.1, 1 + drawIn (q.2 - 1))
    rw [neg_add_eq_sub]
  have hai : Injective a := injective_id.prodMap hθi
  have hbi : Injective b := fun p q e => by
    have h1 : p.1 = q.1 ∧ 1 + drawIn (p.2 - 1) = 1 + drawIn (q.2 - 1) := Prod.ext_iff.1 e
    exact Prod.ext h1.1 (sub_left_inj.1 (drawIn_injective (add_left_cancel h1.2)))
  have hzone : ∀ p ∈ leafDomain, updFst flatHeight (b (a p)) ∈ slotZone := by
    rintro ⟨h, ζ⟩ ⟨hd, hn⟩
    have hh : |h| < 1 := hd.elim (fun h => h.1) fun h => h.1
    have h1 : (h, θ ζ) ∈ diskLeafDomain := by
      by_cases hζ : 194 / 100 ≤ ‖ζ - 1‖ ∨ 168 / 100 ≤ ζ.re
      · rwa [hθfix ζ hζ]
      · refine Or.inl ⟨hh, ?_⟩
        have := norm_add_le (θ ζ - 1) 1
        rw [sub_add_cancel, norm_one] at this
        exact this.trans_lt (by linarith [hθin ζ hζ])
    have h2 := hθout ζ (le_of_lt hn)
    obtain ⟨s, hs, hs1, hse⟩ := exists_drawIn_eq_smul (θ ζ - 1)
    set ξ : ℂ := 1 + drawIn (θ ζ - 1) with hξ
    have hsub : ξ - 1 = drawIn (θ ζ - 1) := by rw [hξ, add_sub_cancel_left]
    have hdom : ∀ h' : ℝ, |h'| < 1 → (h', ξ) ∈ diskLeafDomain := fun h' hh' => by
      rw [hξ, hse]
      exact mem_diskLeafDomain_of_smul (by rwa [add_sub_cancel]) hh' hs.le hs1
    have hring : 79 / 50 < ξ.re ∨ 192 / 100 < ‖ξ - 1‖ ∧ ‖ξ - 1‖ < 208 / 100 := by
      rcases norm_drawIn_lt_or (θ ζ - 1) with h3 | h3
      · rcases h2 with h2 | h2
        · exact Or.inr ⟨by rw [hsub]; linarith [lt_norm_drawIn h2], by rwa [hsub]⟩
        · rcases le_or_gt ‖θ ζ - 1‖ (193 / 100) with h4 | h4
          · left
            rw [hξ, drawIn_eq_self (.inr (h4.trans (by norm_num))), add_sub_cancel]
            linarith
          · exact Or.inr ⟨by rw [hsub]; linarith [lt_norm_drawIn h4], by rwa [hsub]⟩
      · left
        rw [hξ, Complex.add_re, Complex.one_re]
        linarith
    have hP : ξ.re < 17 / 10 → |heightPoly ξ| < 1 := fun hr => by
      refine abs_heightPoly_lt ?_
      rcases hring with h3 | h3
      · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        rcases hdom 0 (by norm_num) with h4 | ⟨-, -, -, h4⟩
        · have h5 := pow_lt_pow_left₀ h4.2 (norm_nonneg _) two_ne_zero
          rw [Complex.sq_norm, Complex.normSq_apply] at h5
          nlinarith
        · have h5 := abs_lt.1 h4
          nlinarith
      · linarith
    have hH : |flatHeight (h, ξ)| < 1 := abs_flatHeight_lt hh hP
    refine ⟨hdom _ hH, ?_⟩
    rcases le_or_gt ξ.re (79 / 50) with h3 | h3
    · obtain ⟨h4, h5⟩ := hring.resolve_left (not_lt.2 h3)
      exact Or.inr ⟨h4, h5, (abs_flatHeight_sub_le (p := (h, ξ))
        (h3.trans (by norm_num))).trans_lt (by norm_num)⟩
    · exact Or.inl h3
  refine ⟨updFst flatHeight ∘ b ∘ a, updFst_flatHeight_injective.comp (hbi.comp hai), fun p hp =>
    ⟨(smoothPosAt_flatHeight _).comp ((hb _).comp (ha p)), hzone p hp⟩, fun q hq => ?_,
    fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hq
    have e1 : a q = q := Prod.ext rfl (hθfix _ (.inr (by linarith)))
    have e2 : b q = q := by
      refine Prod.ext rfl ?_
      show 1 + drawIn (q.2 - 1) = q.2
      rw [drawIn_eq_self, add_sub_cancel]
      left
      have h5 := abs_lt.1 h4
      have h6 : 0 ≤ (q.2 - 1).re := by simp; linarith
      refine abs_le_of_sq_le_sq' ?_ h6 |>.2
      rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith
    show updFst flatHeight (b (a q)) = q
    rw [e1, e2]
    exact Prod.ext (flatHeight_eq_self (.inl h2.le)) rfl
  · obtain ⟨h1, -, -⟩ := heightPoly_tube hq
    obtain ⟨-, h2, h3⟩ := tubeRegion_bounds hq
    have e1 : a q = q := Prod.ext rfl (hθfix _ (.inl (by linarith)))
    have e2 : b q = q := by
      refine Prod.ext rfl ?_
      show 1 + drawIn (q.2 - 1) = q.2
      rw [drawIn_eq_self (.inr (by linarith)), add_sub_cancel]
    show updFst flatHeight (b (a q)) = q
    rw [e1, e2]
    exact Prod.ext (flatHeight_eq_self (.inr (h1.trans (by norm_num)))) rfl

/-- **A leaf inside a node.**  A positive embedding of the domain of a leaf into the domain of a
node fixes the box around the band and the solid torus, and its images at the three slots are
disjoint. -/
theorem exists_slotChart : ∃ σ : ℝ × ℂ → ℝ × ℂ,
    (∀ p ∈ leafDomain, SmoothPosAt σ p ∧ σ p ∈ diskLeafDomain) ∧ (∀ q ∈ stdOverlap, σ q = q) ∧
    (∀ q ∈ tubeRegion, σ q = q) ∧
    ∀ j k, ∀ p ∈ leafDomain, ∀ q ∈ leafDomain,
      slotRot j (σ p) = slotRot k (σ q) → j = k ∧ p = q := by
  obtain ⟨σ, hi, hσ, h1, h2⟩ := exists_zoneChart
  refine ⟨σ, fun p hp => ⟨(hσ p hp).1, (hσ p hp).2.1⟩, h1, h2, fun j k p hp q hq e => ?_⟩
  have hjk : j = k := by
    by_contra hne
    refine slotRot_notMem_slotZone (sub_ne_zero.2 hne) (hσ p hp).2 ?_
    have e' : slotRot (j - k) (σ p) = σ q := by
      have := congrArg (slotRot (-k)) e
      simpa only [slotRot, ← mul_assoc, ← slotDir_add, neg_add_cancel, slotDir_zero, one_mul,
        neg_add_eq_sub] using this
    rw [e']
    exact (hσ q hq).2
  subst hjk
  exact ⟨rfl, hi (slotRot_injective j e)⟩

end FurtherTheory.HomologyCylinders

end
