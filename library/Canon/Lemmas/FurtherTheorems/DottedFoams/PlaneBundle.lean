/-
The bundle on four-space that turns by a half turn around a plane, and its two lifts.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.Winding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift

/-!
# The bundle along a singular plane

The bundle on four-space along a singular plane turns the fibre by a half turn around the plane.  It
has two lifts to `SU(2)` off the plane, in which the quaternions over the half turn differ by a
sign.  A half turn about another axis is an automorphism of the bundle that exchanges them.

## Main definitions

* `FurtherTheorems.DottedFoams.planeBundle`: the bundle.
* `FurtherTheorems.DottedFoams.planeLift`: its two lifts.

## Main results

* `FurtherTheorems.DottedFoams.not_isCompatible_planeLift`: the lifts are not isomorphic.
* `FurtherTheorems.DottedFoams.isCompatible_planeLift_of_side`: they are isomorphic beside the plane.
* `FurtherTheorems.DottedFoams.isCompatible_flip`: the automorphism exchanges them.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision
open FarTopology.Excision.CircleModel GaugeAnalysis.CylinderExamples
open FarTopology.Excision.PlaneModel hiding pt pt_0 pt_1 pt_2 pt_3

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The half turn moves the points off the plane. -/
theorem signAct_turn_ne {q : Coord 4} (hq : ¬ (q 2 = 0 ∧ q 3 = 0)) : signAct turn q ≠ q := fun e =>
  hq ⟨by have := congrArg (fun y : Coord 4 => y 2) e; simp [turn] at this; linarith,
    by have := congrArg (fun y : Coord 4 => y 3) e; simp [turn] at this; linarith⟩

/-- Near a point off the plane a change of charts is the identity or the half turn. -/
theorem planeAtlas_lift_eventually {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : planeAtlas.IsLift () () U ψ) {r : Coord 4} (hr : r ∈ U) (hf : ¬ (r 2 = 0 ∧ r 3 = 0)) :
    ψ =ᶠ[𝓝 r] id ∨ ψ =ᶠ[𝓝 r] signAct turn := by
  obtain ⟨hU, -, -, hψ, hc⟩ := hl
  have hct : Continuous fun y : Coord 4 => signAct turn y :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => continuous_const.mul (PiLp.continuous_apply 2 _ k))
  have hs : ∀ p ∈ U, ψ p = p ∨ ψ p = signAct turn p := fun p hp =>
    (square_eq_iff p (ψ p)).1 (hc p hp).symm
  have hψc : ContinuousAt ψ r := hψ.continuousOn.continuousAt (hU.mem_nhds hr)
  rcases hs r hr with e | e
  · left
    filter_upwards [(hψc.sub hct.continuousAt).eventually_ne
      (sub_ne_zero.2 fun h => signAct_turn_ne hf (h.symm.trans e)), hU.mem_nhds hr] with p hp hpU
    exact (hs p hpU).resolve_right fun h => hp (sub_eq_zero.2 h)
  · right
    filter_upwards [(hψc.sub continuousAt_id).eventually_ne
      (sub_ne_zero.2 fun h => signAct_turn_ne hf (e.symm.trans h)), hU.mem_nhds hr] with p hp hpU
    exact (hs p hpU).resolve_left fun h => hp (sub_eq_zero.2 h)

/-- Two half turns are none. -/
theorem rotation_pi_mul_self : rotation Real.pi * rotation Real.pi = 1 := by
  rw [← rotation_add, ← rotation_zero]
  refine rotation_periodic ?_
  rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]

/-- The half turn is not the identity. -/
theorem rotation_pi_ne_one : rotation Real.pi ≠ 1 := fun h => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 1) h
  simp [rotation, ofMatrix_apply] at this
  norm_num at this

open Classical in
/-- The bundle along the plane: the frames at the two points over a regular point differ by the half
turn. -/
def planeBundle : BifoldBundle planeAtlas where
  transition _ _ x y := if y = x then 1 else rotation Real.pi
  isRotation _ _ _ _ _ _ _ := by
    split_ifs
    · exact isRotation_one
    · exact isRotation_rotation _
  transition_self _ _ _ := if_pos rfl
  transition_comp i j l x y z hx hy hz h1 h2 := by
    by_cases e1 : y = x
    · subst e1
      simp
    · by_cases e2 : z = y
      · subst e2
        simp
      · have a := ((square_eq_iff x y).1 h1).resolve_left e1
        have b := ((square_eq_iff y z).1 h2).resolve_left e2
        have : z = x := by
          rw [b, a]
          exact coord_ext fun k => by fin_cases k <;> simp [turn]
        simp [e1, this, Ne.symm e1, rotation_pi_mul_self]
  exists_extension i j U ψ hl := by
    refine ⟨fun r => ((1 + jacobian ψ r 2 2) / 2) • 1 + ((1 - jacobian ψ r 2 2) / 2) •
      rotation Real.pi, ?_, fun r hr hf => ?_⟩
    · have hj : ContDiffOn ℝ ∞ (fun r => jacobian ψ r 2 2) U :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn
          ((hl.2.2.2.1.fderiv_of_isOpen hl.1 le_rfl).clm_apply contDiffOn_const)
      exact (((contDiffOn_const.add hj).div_const _).smul contDiffOn_const).add
        (((contDiffOn_const.sub hj).div_const _).smul contDiffOn_const)
    · have hf' := (isFree_iff r).1 hf
      rcases planeAtlas_lift_eventually hl hr hf' with e | e
      · have hj : jacobian ψ r 2 2 = 1 := by simp [jacobian, e.fderiv_eq]
        have he : ψ r = r := e.eq_of_nhds
        simp only [hj, he, if_true]
        norm_num [zero_smul_end]
      · have hj : jacobian ψ r 2 2 = -1 := by
          have : jacobian ψ r = jacobian (signAct turn) r := by ext; simp [jacobian, e.fderiv_eq]
          rw [this, jacobian_turn]
          simp
        have he : ψ r ≠ r := fun h => signAct_turn_ne hf' (e.eq_of_nhds.symm.trans h)
        simp only [hj, he, if_false]
        norm_num [zero_smul_end]
  nontrivial_action i x hx s hs h1 hsx _ U h hU hxU hc hr := by
    obtain rfl : s = turn := (mem_signGroup_iff.1 hs).resolve_left h1
    have hp : x 2 = 0 ∧ x 3 = 0 := not_not.1 fun h => signAct_turn_ne h hsx
    have hg : Continuous fun t : ℝ => PlaneModel.pt (x 0) (x 1) t 0 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k <;> simp <;> fun_prop
    have h0 : PlaneModel.pt (x 0) (x 1) 0 0 = x := coord_ext fun k => by
      fin_cases k <;> simp [hp.1, hp.2]
    have hlim : Tendsto (fun t : ℝ => PlaneModel.pt (x 0) (x 1) t 0) (𝓝[≠] 0) (𝓝 x) := by
      simpa only [h0] using (hg.tendsto 0).mono_left nhdsWithin_le_nhds
    have hl := (hc.continuousAt (hU.mem_nhds hxU)).tendsto.comp hlim
    have he : (fun _ : ℝ => rotation Real.pi) =ᶠ[𝓝[≠] 0]
        h ∘ fun t : ℝ => PlaneModel.pt (x 0) (x 1) t 0 := by
      filter_upwards [hlim.eventually (hU.mem_nhds hxU), self_mem_nhdsWithin] with t htU htne
      have hf : ¬ (PlaneModel.pt (x 0) (x 1) t 0 2 = 0 ∧ PlaneModel.pt (x 0) (x 1) t 0 3 = 0) :=
        fun h => htne (by simpa using h.1)
      exact ((hr _ htU ⟨mem_univ _, (isFree_iff _).2 hf⟩).trans
        (if_neg (signAct_turn_ne hf))).symm
    rw [tendsto_nhds_unique hl (tendsto_const_nhds.congr' he)]
    exact rotation_pi_ne_one

/-- The coordinate of the chart across the plane. -/
def across (x : Coord 4) : ℂ := (toPlane x).2

/-- It is continuous. -/
theorem continuous_across : Continuous across := continuous_snd.comp toPlane.continuous

/-- Its real part. -/
theorem across_re (x : Coord 4) : (across x).re = x 2 := by
  simp [across, toPlane, Complex.equivRealProdCLM_symm_apply]

/-- Its imaginary part. -/
theorem across_im (x : Coord 4) : (across x).im = x 3 := by
  simp [across, toPlane, Complex.equivRealProdCLM_symm_apply]

/-- The angle around the plane in the chart. -/
def planeAngle (x : Coord 4) : ℝ := Complex.arg (across x)

/-- Angles of points of the slit chart over one point are equal or differ by a half turn. -/
theorem planeAngle_sub {x y : Coord 4} (hx : across x ∈ Complex.slitPlane)
    (hy : across y ∈ Complex.slitPlane) (h : square x = square y) :
    (y = x ∧ planeAngle y - planeAngle x = 0) ∨
      (y ≠ x ∧
        (planeAngle y - planeAngle x = Real.pi ∨ planeAngle y - planeAngle x = -Real.pi)) := by
  rcases (square_eq_iff x y).1 h with rfl | rfl
  · exact Or.inl ⟨rfl, sub_self _⟩
  have hn : across (signAct turn x) = -across x :=
    Complex.ext (by simp [across_re, turn]) (by simp [across_im, turn])
  rw [hn, Complex.mem_slitPlane_iff] at hy
  rw [Complex.mem_slitPlane_iff] at hx
  have him : (across x).im ≠ 0 := by
    rintro h0
    simp [h0] at hx hy
    linarith
  refine Or.inr ⟨signAct_turn_ne fun h0 => him ((across_im x).trans h0.2), ?_⟩
  rw [planeAngle, planeAngle, hn]
  rcases lt_or_gt_of_ne him with h0 | h0
  · left
    rw [Complex.arg_neg_eq_arg_add_pi_iff.2 (Or.inl h0)]
    ring
  · right
    rw [Complex.arg_neg_eq_arg_sub_pi_iff.2 (Or.inl h0)]
    ring

/-- Half turns in the two directions are equal. -/
theorem rotation_neg_pi : rotation (-Real.pi) = rotation Real.pi :=
  rotation_periodic (by
    rw [Circle.exp_neg]
    refine Circle.ext ?_
    simp)

/-- The part of the chart over `D` less the half plane of the angle `π`. -/
def slitPiece (D : Set (Coord 4)) : Set (Coord 4) :=
  {x | square x ∈ D ∧ across x ∈ Complex.slitPlane}

variable {D : Set (Coord 4)}

/-- The slit piece consists of regular points. -/
theorem slitPiece_regular {x : Coord 4} (hx : x ∈ slitPiece D) :
    planeAtlas.IsRegularPoint () x ∧ square x ∈ D \ plane := by
  have hf : IsFree ({2, 3} : Finset (Fin 4)) x := (isFree_iff x).2 fun h => by
    have := Complex.mem_slitPlane_iff.1 hx.2
    rw [across_re, across_im, h.1, h.2] at this
    simp at this
  exact ⟨⟨mem_univ _, hf⟩, hx.1, fun h => (planeAtlas.chart_mem_iff () x (mem_univ _)).1 h hf⟩

/-- Every point off the plane is the image of a point of the slit piece. -/
theorem exists_mem_slitPiece {m : Coord 4} (hm : m ∈ D \ plane) :
    ∃ x ∈ slitPiece D, square x = m := by
  obtain ⟨⟨⟩, x, -, rfl⟩ := planeAtlas.exists_chart m
  have hx : ¬ (x 2 = 0 ∧ x 3 = 0) := fun h => hm.2 <|
    (planeAtlas.chart_mem_iff () x (mem_univ _)).2 fun h' => (isFree_iff x).1 h' h
  by_cases h : across x ∈ Complex.slitPlane
  · exact ⟨x, ⟨hm.1, h⟩, rfl⟩
  have e : square (signAct turn x) = square x := ((square_eq_iff x _).2 (Or.inr rfl)).symm
  refine ⟨signAct turn x, ⟨by rw [e]; exact hm.1, ?_⟩, e⟩
  rw [Complex.mem_slitPlane_iff, across_re, across_im] at h ⊢
  simp only [turn, signAct_apply]
  push Not at h
  refine Or.inl ?_
  have : x 2 ≠ 0 := fun h2 => hx ⟨h2, h.2⟩
  have := lt_of_le_of_ne h.1 this
  simpa using this

/-- The two lifts of the bundle over `D` less the plane: the frame turns by half the angle, in the
one or the other direction. -/
def planeLift (hD : IsOpen D) (σ : ℤˣ) : SpinLift planeBundle (D \ plane) where
  pieces := {((), slitPiece D)}
  isOpen_piece := by
    rintro _ rfl
    exact ⟨(hD.preimage contDiff_square.continuous).inter
      (Complex.isOpen_slitPlane.preimage continuous_across), fun x hx => slitPiece_regular hx⟩
  exists_piece m hm := ⟨_, rfl, exists_mem_slitPiece hm⟩
  lift _ _ x y := halfAngle (σ * (planeAngle y - planeAngle x))
  liftsRotation := by
    rintro _ rfl _ rfl x hx y hy h
    have h' := planeAngle_sub hx.2 hy.2 h
    have e : planeBundle.transition () () x y =
        rotation (((σ : ℤ) : ℝ) * (planeAngle y - planeAngle x)) := by
      rcases h' with ⟨rfl, h'⟩ | ⟨hne, h'⟩
      · rw [h', mul_zero, rotation_zero]
        exact if_pos rfl
      · refine (if_neg hne).trans ?_
        rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases h' with h' | h' <;> rw [h'] <;>
          simp [rotation_neg_pi]
    exact e ▸ liftsRotation_halfAngle _
  lift_comp := by
    rintro _ rfl _ rfl _ rfl x hx y hy z hz h h'
    rw [← halfAngle_add]
    congr 1
    ring
  continuousOn_lift := by
    rintro _ rfl _ rfl U ψ hl
    have ha : ContinuousOn planeAngle {x | across x ∈ Complex.slitPlane} := fun x hx =>
      ((Complex.continuousAt_arg hx).comp continuous_across.continuousAt).continuousWithinAt
    refine continuous_halfAngle.comp_continuousOn (continuousOn_const.mul (ContinuousOn.sub ?_ ?_))
    · exact ha.comp (hl.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2.2
    · exact ha.mono fun r hr => hr.1.2.2

/-! ### The automorphism that exchanges the lifts -/

/-- The second imaginary unit. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The half turn about the second axis. -/
def flip : End3 := ofMatrix (Matrix.diagonal ![-1, 1, -1])

/-- The second imaginary unit lies over it. -/
theorem liftsRotation_flip : LiftsRotation unitJ flip := by
  have h0 : unitJ.re = 0 := rfl
  have h1 : unitJ.imI = 0 := rfl
  have h2 : unitJ.imJ = 1 := rfl
  have h3 : unitJ.imK = 0 := rfl
  refine ⟨?_, fun v => ?_⟩
  · have h := Quaternion.normSq_eq_norm_mul_self unitJ
    rw [Quaternion.normSq_def', h0, h1, h2, h3] at h
    nlinarith [norm_nonneg unitJ]
  · ext <;> simp [flip, ofMatrix_apply, im_re, im_imI, im_imJ, im_imK, h0, h1,
      h2, h3, Matrix.diagonal]

/-- It reverses the half angles. -/
theorem unitJ_mul_halfAngle (t : ℝ) : unitJ * halfAngle t = halfAngle (-t) * unitJ := by
  have h0 : unitJ.re = 0 := rfl
  have h1 : unitJ.imI = 0 := rfl
  have h2 : unitJ.imJ = 1 := rfl
  have h3 : unitJ.imK = 0 := rfl
  ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, h0, h1, h2, h3,
    neg_div]

/-- It commutes with the changes of frames. -/
theorem transition_mul_flip (x y : Coord 4) :
    planeBundle.transition () () x y * flip = flip * planeBundle.transition () () x y := by
  show (if _ then _ else _) * _ = _ * (if _ then _ else _)
  split_ifs
  · simp
  · rw [rotation, flip, ofMatrix, ofMatrix, ← map_mul, ← map_mul]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.diagonal]

/-- The half turn about the second axis is an automorphism of the bundle. -/
theorem isBundleIso_flip : planeBundle.IsBundleIso planeBundle fun _ _ => flip := by
  exact ⟨fun _ => contDiffOn_const,
    fun _ _ _ => FurtherProofs.InstantonKnot.Official.isRotation_of_lifts liftsRotation_flip,
    fun _ _ x y _ _ _ => transition_mul_flip x y⟩

/-- **It exchanges the two lifts.** -/
theorem isCompatible_flip (hD : IsOpen D) (σ : ℤˣ) (T : Set (Coord 4)) :
    (planeLift hD σ).IsCompatible (planeLift hD (-σ)) T fun _ _ => flip := by
  refine ⟨fun _ _ x y => halfAngle (((-σ : ℤˣ) : ℤ) * (planeAngle y - planeAngle x)) * unitJ,
    ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl x hx y hy h -
    exact ParallelFrame.lifts_mul ((planeLift hD (-σ)).liftsRotation _ rfl _ rfl x hx y hy h)
      liftsRotation_flip
  · rintro _ rfl _ rfl _ rfl _ rfl x hx x' hx' y hy y' hy' - - - -
    show halfAngle _ * unitJ * halfAngle _ = halfAngle _ * (halfAngle _ * unitJ)
    rw [mul_assoc, unitJ_mul_halfAngle, ← mul_assoc, ← mul_assoc, ← halfAngle_add, ← halfAngle_add]
    congr 2
    push_cast
    ring
  · rintro _ rfl _ rfl U ψ hl
    refine ContinuousOn.mul (((planeLift hD (-σ)).continuousOn_lift _ rfl _ rfl U ψ hl).mono
      fun r hr => ⟨hr.1, hr.2.1⟩) continuousOn_const

/-! ### Circles around the plane -/

/-- The point of the circle of radius `r` around the origin at the angle `t`. -/
def roundPoint (r t : ℝ) : Coord 4 := PlaneModel.pt 0 0 (r * Real.cos t) (r * Real.sin t)

/-- The circle is smooth. -/
theorem contDiff_roundPoint (r : ℝ) : ContDiff ℝ ∞ (roundPoint r) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [contDiff_const, contDiff_const, contDiff_const.mul Real.contDiff_cos,
    contDiff_const.mul Real.contDiff_sin]

/-- Its points have norm `r`. -/
theorem norm_roundPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖roundPoint r t‖ = r := by
  have e : ∑ i, ‖roundPoint r t i‖ ^ 2 = r ^ 2 := by
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    show (0 : ℝ) ^ 2 + 0 ^ 2 + (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
  rw [EuclideanSpace.norm_eq, e, Real.sqrt_sq hr]

/-- The circle in the complex coordinate. -/
theorem across_roundPoint (r t : ℝ) :
    across (roundPoint r t) = r * Complex.exp (t * Complex.I) :=
  Complex.ext
    (by rw [across_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; rfl)
    (by rw [across_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; rfl)

/-- The angle of the points of the circle. -/
theorem planeAngle_roundPoint {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    planeAngle (roundPoint r t) = t := by
  rw [planeAngle, across_roundPoint, Complex.arg_real_mul _ hr, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ht]

/-- The chart squares the radius and doubles the angle. -/
theorem square_roundPoint (r t : ℝ) : square (roundPoint r t) = roundPoint (r ^ 2) (2 * t) :=
  coord_ext fun k => by
    fin_cases k <;> simp [square, roundPoint, Real.cos_two_mul', Real.sin_two_mul] <;> ring

/-- The circle off the angle `π` lies in the slit piece. -/
theorem roundPoint_mem_slitPiece {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-Real.pi) Real.pi)
    (hD : roundPoint (r ^ 2) (2 * t) ∈ D) : roundPoint r t ∈ slitPiece D := by
  refine ⟨by rwa [square_roundPoint], Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩⟩
  · have := planeAngle_roundPoint hr ⟨ht.1, ht.2.le⟩
    rw [planeAngle] at this
    rw [this]
    exact ht.2.ne
  · rw [across_roundPoint]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)

/-- **The two lifts are not isomorphic** around a point of the plane. -/
theorem not_isCompatible_planeLift (hD : IsOpen D) (h0 : (0 : Coord 4) ∈ D) (σ : ℤˣ) :
    ¬ (planeLift hD σ).IsCompatible (planeLift hD (-σ)) (D \ plane) fun _ _ => 1 := by
  rintro ⟨u, h1, h2, h3⟩
  let p : planeAtlas.Index × Set (Coord 4) := ((), slitPiece D)
  obtain ⟨r, hr0, hb⟩ : ∃ r : ℝ, 0 < r ∧ ∀ t, roundPoint (r ^ 2) t ∈ D := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hD 0 h0
    refine ⟨√(ε / 2), by positivity, fun t => hb ?_⟩
    rw [Real.sq_sqrt (by positivity), mem_ball_zero_iff, norm_roundPoint (by positivity)]
    linarith
  let γ := roundPoint r
  have hm : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), γ t ∈ slitPiece D := fun t ht =>
    roundPoint_mem_slitPiece hr0 ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
      (hb _)
  have hg : ContinuousOn (fun t => u p p (γ t) (γ t)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    have := h3 p rfl p rfl univ id ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id,
      fun _ _ => rfl⟩
    exact this.comp (contDiff_roundPoint r).continuous.continuousOn fun t ht =>
      ⟨⟨mem_univ _, hm t ht⟩, hm t ht, (slitPiece_regular (hm t ht)).2⟩
  have hv : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), u p p (γ t) (γ t) ∈ ({1, -1} : Set ℍ[ℝ]) :=
    fun t ht => by
    have := h1 p rfl p rfl _ (hm t ht) _ (hm t ht) rfl (slitPiece_regular (hm t ht)).2
    rw [planeBundle.transition_self () _ (slitPiece_regular (hm t ht)).1, one_mul] at this
    exact eq_or_neg_of_lifts this liftsRotation_one
  have hl : -(Real.pi / 2) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    left_mem_Icc.2 (by linarith [Real.pi_pos])
  have hr : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    right_mem_Icc.2 (by linarith [Real.pi_pos])
  have hc := isPreconnected_Icc.constant_of_mapsTo (toFinite {1, -1}).isDiscrete hg hv hl hr
  have hs : square (γ (Real.pi / 2)) = square (γ (-(Real.pi / 2))) := by
    rw [square_roundPoint, square_roundPoint]
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [roundPoint, mul_div_cancel₀]
  have key := h2 p rfl p rfl p rfl p rfl _ (hm _ hr) _ (hm _ hl) _ (hm _ hr) _ (hm _ hl)
    hs rfl hs (slitPiece_regular (hm _ hr)).2
  have ha : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), planeAngle (γ t) = t := fun t ht =>
    planeAngle_roundPoint hr0 ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hL : ∀ τ : ℤˣ, (planeLift hD τ).lift p p (γ (Real.pi / 2)) (γ (-(Real.pi / 2))) =
      halfAngle (τ * -Real.pi) := fun τ => by
    show halfAngle _ = _
    rw [ha _ hl, ha _ hr]
    congr 2
    ring
  rw [hL, hL, ← hc] at key
  have h' := congrArg QuaternionAlgebra.imI key
  rcases hv _ hl with e | e <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
    rw [e] at h' <;> simp [halfAngle_imI, neg_div] at h' <;> norm_num at h'

/-- The chart squares the coordinate across the plane. -/
theorem across_square (x : Coord 4) : across (square x) = across x ^ 2 := by
  rw [across, square_eq, Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply]
  rfl

/-- **On one side of the plane the two lifts are isomorphic.** -/
theorem isCompatible_planeLift_of_side (hD : IsOpen D) {T : Set (Coord 4)}
    (hT : ∀ m ∈ T, 0 < m 2) : (planeLift hD 1).IsCompatible (planeLift hD (-1)) T fun _ _ => 1 := by
  refine ⟨fun _ _ x y => halfAngle (planeAngle (square x) - planeAngle x - planeAngle y),
    ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl x hx y hy h -
    have hx0 : across x ≠ 0 := Complex.slitPlane_ne_zero hx.2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (show ((planeAngle (square x) : ℝ) : Real.Angle) = ((planeAngle x + planeAngle x : ℝ)) by
        rw [planeAngle, across_square, sq, Complex.arg_mul_coe_angle hx0 hx0]
        rfl)
    have e : planeBundle.transition () () x y * 1 =
        rotation (planeAngle (square x) - planeAngle x - planeAngle y) := by
      rw [mul_one, show planeAngle (square x) - planeAngle x - planeAngle y =
        -(planeAngle y - planeAngle x) + k * (2 * Real.pi) by linear_combination hk,
        rotation_periodic (Circle.exp_eq_exp.2 ⟨k, rfl⟩)]
      rcases planeAngle_sub hx.2 hy.2 h with ⟨rfl, h'⟩ | ⟨hne, h' | h'⟩
      · rw [h', neg_zero, rotation_zero]
        exact if_pos rfl
      · rw [h', rotation_neg_pi]
        exact if_neg hne
      · rw [h', neg_neg]
        exact if_neg hne
    exact e ▸ liftsRotation_halfAngle _
  · rintro _ rfl _ rfl _ rfl _ rfl x hx x' hx' y hy y' hy' h1 - - -
    show halfAngle _ * halfAngle _ = halfAngle _ * halfAngle _
    rw [← halfAngle_add, ← halfAngle_add, show square x = square x' from h1]
    congr 1
    push_cast
    ring
  · rintro _ rfl _ rfl U ψ hl
    have ha : ContinuousOn planeAngle {x | across x ∈ Complex.slitPlane} := fun x hx =>
      ((Complex.continuousAt_arg hx).comp continuous_across.continuousAt).continuousWithinAt
    refine continuous_halfAngle.comp_continuousOn
      (((ha.comp contDiff_square.continuous.continuousOn fun r hr => ?_).sub
        (ha.mono fun r hr => hr.1.2.2)).sub
          (ha.comp (hl.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2.1.2))
    exact Complex.mem_slitPlane_iff.2 (Or.inl ((hT _ hr.2.2).trans_eq (across_re _).symm))

/-! ### A ball beside the plane -/

/-- A ball beside the plane. -/
def sideBall : Set (Coord 4) := Metric.ball (EuclideanSpace.single 2 1) (1 / 2)

/-- It is connected. -/
theorem isConnected_sideBall : IsConnected sideBall :=
  ⟨⟨_, Metric.mem_ball_self (by norm_num)⟩, (convex_ball _ _).isPreconnected⟩

/-- Its closure is compact. -/
theorem isCompact_closure_sideBall : IsCompact (closure sideBall) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall

/-- Its closure lies on one side of the plane. -/
theorem pos_of_mem_closure_sideBall {p : Coord 4} (hp : p ∈ closure sideBall) : 0 < p 2 := by
  have h := (PiLp.norm_apply_le (p := 2) (p - EuclideanSpace.single 2 1) 2).trans
    (mem_closedBall_iff_norm.1 (Metric.closure_ball_subset_closedBall hp))
  simp only [PiLp.sub_apply, PiLp.single_apply, if_true, Real.norm_eq_abs] at h
  linarith [(abs_le.1 h).1]

/-- Its closure avoids the plane. -/
theorem disjoint_closure_sideBall : Disjoint (closure sideBall) plane :=
  disjoint_left.2 fun _ hp h => (pos_of_mem_closure_sideBall hp).ne' h.1

end FurtherTheorems.DottedFoams

end
