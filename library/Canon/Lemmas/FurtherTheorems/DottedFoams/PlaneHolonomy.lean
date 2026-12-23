/-
Holonomy around a singular plane in the two lifts of its bundle.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.LoopTrace
import Canon.Lemmas.FurtherTheorems.DottedFoams.PlaneBundle

/-!
# Holonomy around a singular plane

The bundle along a plane has the connections that turn the frames along the circles around the
plane.  In the two lifts of the bundle the traces of their holonomies around the plane are opposite;
they vanish for the flat connection and not for all others.

## Main definitions

* `FurtherTheorems.DottedFoams.windForm`, `FurtherTheorems.DottedFoams.planeConnection`: the connections.
* `FurtherTheorems.DottedFoams.linkingLoop`, `FurtherTheorems.DottedFoams.ballLoop`: the loop.

## Main results

* `FurtherTheorems.DottedFoams.loopTrace_windForm`: the trace of the holonomy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision
open FarTopology.Excision.CircleModel GaugeAnalysis.CylinderExamples
open FarTopology.Excision.PlaneModel hiding pt pt_0 pt_1 pt_2 pt_3

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The connection form `a (x₂ dx₃ - x₃ dx₂)` times the generator of the rotations. -/
def windForm (a : ℝ) : FrameOneForm planeAtlas := fun _ x μ =>
  (a * (![0, 0, -x 3, x 2] : Fin 4 → ℝ) μ) • generator

/-- It is a connection of the bundle along the plane. -/
theorem isConnection_windForm (a : ℝ) : planeBundle.IsConnection (windForm a) := by
  refine ⟨fun i μ => ?_, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · have c : ∀ k : Fin 4, ContDiff ℝ ∞ fun x : Coord 4 => x k := fun k =>
      contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)
    have h : ContDiff ℝ ∞ fun x : Coord 4 => (![0, 0, -x 3, x 2] : Fin 4 → ℝ) μ := by
      fin_cases μ
      exacts [contDiff_const, contDiff_const, (c 3).neg, c 2]
    exact ((contDiff_const.mul h).smul contDiff_const).contDiffOn
  · rw [windForm, star_smul, star_generator, smul_neg]
    simp
  · intro i j U ψ hl r hr hf μ
    have hf' := (isFree_iff r).1 hf
    have ht : (fun t => planeBundle.transition i j t (ψ t)) =ᶠ[𝓝 r]
        fun _ => planeBundle.transition i j r (ψ r) := by
      have ho : IsOpen {q : Coord 4 | ¬ (q 2 = 0 ∧ q 3 = 0)} :=
        ((isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const).inter
          (isClosed_eq (PiLp.continuous_apply 2 _ 3) continuous_const)).isOpen_compl
      rcases planeAtlas_lift_eventually hl hr hf' with e | e
      · filter_upwards [e] with q hq
        show (if ψ q = q then _ else _) = (if ψ r = r then _ else _)
        rw [if_pos (show ψ q = q from hq), if_pos (show ψ r = r from e.eq_of_nhds)]
      · filter_upwards [e, ho.mem_nhds hf'] with q hq hqf
        show (if ψ q = q then _ else _) = (if ψ r = r then _ else _)
        rw [if_neg fun h => signAct_turn_ne hqf (hq.symm.trans h),
          if_neg fun h => signAct_turn_ne hf' ((e.eq_of_nhds : ψ r = _).symm.trans h)]
    have hd : pderiv μ (fun t => planeBundle.transition i j t (ψ t)) r = 0 := by
      simp [pderiv, ht.fderiv_eq]
    rw [hd, sub_zero]
    rcases planeAtlas_lift_eventually hl hr hf' with e | e
    · have he : ψ r = r := e.eq_of_nhds
      have hj : jacobian ψ r = 1 := by
        ext a b
        simp [jacobian, e.fderiv_eq, Matrix.one_apply]
      have hT : planeBundle.transition i j r (ψ r) = 1 := if_pos he
      rw [hT, hj, he, one_mul, mul_one]
      fin_cases μ <;> simp [windForm, Matrix.one_apply, zero_smul_end]
    · have he : ψ r = signAct turn r := e.eq_of_nhds
      have hj : jacobian ψ r = Matrix.diagonal ![1, 1, -1, -1] := by
        rw [← jacobian_turn r]
        ext a b
        simp [jacobian, e.fderiv_eq]
      have hT : planeBundle.transition i j r (ψ r) = rotation Real.pi :=
        if_neg fun h => signAct_turn_ne hf' (he.symm.trans h)
      have hc : ∀ c : ℝ, (c • generator) * rotation Real.pi = rotation Real.pi * (c • generator) :=
        fun c => ContinuousLinearMap.ext fun v => by
          have h : generator (rotation Real.pi v) = rotation Real.pi (generator v) :=
            DFunLike.congr_fun (generator_rotation Real.pi) v
          show c • generator (rotation Real.pi v) = rotation Real.pi (c • generator v)
          rw [h, map_smul]
      have hs : ∑ ν, jacobian ψ r ν μ • windForm a j (ψ r) ν = windForm a i r μ := by
        rw [hj, he]
        refine ContinuousLinearMap.ext fun v => ?_
        fin_cases μ <;> simp [Fin.sum_univ_four, windForm, zero_smul_end, turn]
      rw [hs, hT]
      exact hc _

/-- The connection of the bundle along the plane, with the empty marking. -/
def planeConnection (a : ℝ) : MarkedConnection planeAtlas (∅ : Set (Coord 4)) ∅ where
  bundle := planeBundle
  form := windForm a
  isConnection := isConnection_windForm a
  spin :=
    { pieces := ∅
      isOpen_piece := fun _ h => h.elim
      exists_piece := fun _ h => h.1.elim
      lift := fun _ _ _ _ => 1
      liftsRotation := fun _ h => h.elim
      lift_comp := fun _ h => h.elim
      continuousOn_lift := fun _ h => h.elim }
  isMarking := ⟨rfl, fun _ h => h.1.1.elim⟩

/-- The points of the chart over a circle around the origin. -/
theorem eq_roundPoint {r φ : ℝ} (hr : 0 < r) {y : Coord 4}
    (h : square y = roundPoint (r ^ 2) (2 * φ)) :
    y = roundPoint r (planeAngle y) ∧ Real.sin (planeAngle y - φ) = 0 := by
  rw [← square_roundPoint] at h
  have h' : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ y = ε • roundPoint r φ := by
    rcases (square_eq_iff _ _).1 h.symm with e | e
    · exact ⟨1, Or.inl rfl, by rw [one_smul, e]⟩
    · refine ⟨-1, Or.inr rfl, e.trans (coord_ext fun k => ?_)⟩
      fin_cases k <;> simp [turn, roundPoint]
  obtain ⟨ε, hε, e⟩ := h'
  have hε' : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h2 : y 2 = ε * (r * Real.cos φ) := by rw [e]; rfl
  have h3 : y 3 = ε * (r * Real.sin φ) := by rw [e]; rfl
  have hn : ‖across y‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm, Complex.normSq_apply, across_re,
      across_im, h2, h3]
    linear_combination r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hε' +
      r ^ 2 * Real.cos_sq_add_sin_sq φ
  have hc : r * Real.cos (planeAngle y) = y 2 := by
    rw [← across_re, ← Complex.norm_mul_cos_arg, hn, planeAngle]
  have hs : r * Real.sin (planeAngle y) = y 3 := by
    rw [← across_im, ← Complex.norm_mul_sin_arg, hn, planeAngle]
  constructor
  · refine coord_ext fun k => ?_
    fin_cases k
    · rw [e]; simp [roundPoint]
    · rw [e]; simp [roundPoint]
    · exact hc.symm
    · exact hs.symm
  · have : r * Real.sin (planeAngle y - φ) = 0 := by
      rw [Real.sin_sub]
      linear_combination Real.cos φ * hs - Real.sin φ * hc + Real.cos φ * h3 - Real.sin φ * h2
    exact (mul_eq_zero.1 this).resolve_left hr.ne'

/-- The velocity of the circle. -/
theorem hasDerivAt_roundPoint (r t : ℝ) : HasDerivAt (roundPoint r)
    (PlaneModel.pt 0 0 (-(r * Real.sin t)) (r * Real.cos t)) t := by
  have e : roundPoint r = fun t => (r * Real.cos t) • PlaneModel.pt 0 0 1 0 +
      (r * Real.sin t) • PlaneModel.pt 0 0 0 1 := funext fun t => coord_ext fun k => by
    fin_cases k <;> simp [roundPoint]
  rw [e]
  refine ((((Real.hasDerivAt_cos t).const_mul r).smul_const _).add
    (((Real.hasDerivAt_sin t).const_mul r).smul_const _)).congr_deriv (coord_ext fun k => ?_)
  fin_cases k <;> simp

/-- The loop that runs once around the plane, at the distance `r ^ 2`. -/
def linkingLoop (r t : ℝ) : Coord 4 := roundPoint (r ^ 2) (Real.pi / 2 - t)

variable {D : Set (Coord 4)}

/-- The holonomy around the loop in the two lifts. -/
theorem isSpinHolonomy_windForm (hD : IsOpen D) {r : ℝ} (hr : 0 < r) (σ : ℤˣ) (a : ℝ) :
    IsSpinHolonomy (planeLift hD σ) (windForm a) (linkingLoop r) ((), slitPiece D)
      (roundPoint r (Real.pi / 4)) (halfAngle (σ * Real.pi + Real.pi * a * r ^ 2)) := by
  have h0 : planeAngle (roundPoint r (Real.pi / 4)) = Real.pi / 4 :=
    planeAngle_roundPoint hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨fun t _ y => halfAngle (σ * (planeAngle y - (Real.pi / 4 - t / 2)) + a * r ^ 2 * t / 2),
    ?_, ?_, ?_, ?_⟩
  · simp only [h0]
    exact (congrArg halfAngle (by ring)).trans halfAngle_zero
  · simp only [h0]
    exact congrArg halfAngle (by ring)
  · rintro t - _ rfl _ rfl y hy z hz - -
    show _ = halfAngle _ * _
    rw [← halfAngle_add]
    exact congrArg halfAngle (by ring)
  · intro b d q γ hq _ _ hγ hm
    obtain rfl : q = ((), slitPiece D) := hq
    let k : ℝ → ℝ := fun t => planeAngle (γ t) - (Real.pi / 4 - t / 2)
    have hs : ∀ t ∈ Icc b d, γ t = roundPoint r (planeAngle (γ t)) ∧ Real.sin (k t) = 0 :=
      fun t ht => eq_roundPoint hr ((hm t ht).2.trans (congrArg (roundPoint _) (by ring)))
    have hk : ContinuousOn k (Icc b d) := by
      refine ContinuousOn.sub (fun t ht => ?_) (by fun_prop)
      exact ((Complex.continuousAt_arg (hm t ht).1.2).comp continuous_across.continuousAt)
        |>.comp_continuousWithinAt (hγ.continuousOn t ht)
    refine ⟨continuous_halfAngle.comp_continuousOn ((continuousOn_const.mul hk).add (by fun_prop)),
      fun t ht => ?_⟩
    have hc : ∀ s ∈ Icc b d, k s = k t := fun s hs' => isPreconnected_Icc.constant_of_mapsTo
      (T := AddSubgroup.zmultiples Real.pi)
      ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples Real.pi))⟩ hk (fun s hs' => by
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (hs s hs').2
        exact ⟨n, by simpa using hn⟩) hs' (Ioo_subset_Icc_self ht)
    have hev : ∀ᶠ s in 𝓝 t, s ∈ Icc b d := Icc_mem_nhds ht.1 ht.2
    have hγ' : HasDerivAt γ _ t :=
      ((hasDerivAt_roundPoint r (k t + Real.pi / 4 - t / 2)).scomp t
        (((hasDerivAt_id t).div_const 2).const_sub (k t + Real.pi / 4))).congr_of_eventuallyEq
          (hev.mono fun s hs' => by
            rw [(hs s hs').1, ← hc s hs']
            exact congrArg (roundPoint r) (by simp only [k, id]; ring))
    have hu : HasDerivAt (fun s => halfAngle (σ * k s + a * r ^ 2 * s / 2)) _ t :=
      ((hasDerivAt_halfAngle (σ * k t + a * r ^ 2 * t / 2)).scomp t
        ((((hasDerivAt_id t).const_mul (a * r ^ 2)).div_const 2).const_add (σ * k t)))
        |>.congr_of_eventuallyEq (hev.mono fun s hs' => congrArg halfAngle (by
          rw [hc s hs']
          rfl))
    refine hu.congr_deriv ?_
    have hγt : γ t = roundPoint r (k t + Real.pi / 4 - t / 2) :=
      (hs t (Ioo_subset_Icc_self ht)).1.trans (congrArg (roundPoint r) (by simp only [k]; ring))
    have hsum : ∑ μ, deriv γ t μ • spinValue (windForm a () (γ t) μ) =
        (-(a * r ^ 2 / 4)) • unitI := by
      rw [hγ'.deriv, hγt]
      simp only [Fin.sum_univ_four, windForm, spinValue_smul_generator, smul_smul, ← add_smul]
      congr 1
      simp only [roundPoint, PiLp.smul_apply, PlaneModel.pt_0, PlaneModel.pt_1, PlaneModel.pt_2,
        PlaneModel.pt_3, Matrix.cons_val, smul_eq_mul]
      linear_combination
        -(a * r ^ 2 / 4) * Real.cos_sq_add_sin_sq (k t + Real.pi / 4 - t / 2)
    rw [hsum, ← neg_smul, neg_neg, smul_mul_assoc, smul_smul]
    congr 1
    ring

/-- The loop is smooth. -/
theorem contMDiff_linkingLoop (r : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Coord 4) ∞ (linkingLoop r) :=
  ((contDiff_roundPoint _).comp (contDiff_const.sub contDiff_id)).contMDiff

/-- It closes up. -/
theorem linkingLoop_two_pi (r : ℝ) : linkingLoop r (2 * Real.pi) = linkingLoop r 0 := by
  simp only [linkingLoop, roundPoint, Real.cos_sub_two_pi, Real.sin_sub_two_pi, sub_zero]

/-- It avoids the plane. -/
theorem linkingLoop_notMem_plane {r : ℝ} (hr : 0 < r) (t : ℝ) : linkingLoop r t ∉ plane := by
  rintro ⟨h2, h3⟩
  have hr' : r ^ 2 ≠ 0 := by positivity
  have h2' : Real.cos (Real.pi / 2 - t) = 0 := (mul_eq_zero.1 h2).resolve_left hr'
  have h3' : Real.sin (Real.pi / 2 - t) = 0 := (mul_eq_zero.1 h3).resolve_left hr'
  simpa [h2', h3'] using Real.cos_sq_add_sin_sq (Real.pi / 2 - t)

/-- **The trace of the holonomy** around the loop: opposite in the two lifts. -/
theorem loopTrace_windForm (hD : IsOpen D) {r : ℝ} (hr : 0 < r) (hrD : ∀ t, linkingLoop r t ∈ D)
    (σ : ℤˣ) (a : ℝ) : loopTrace (planeLift hD σ) (windForm a) (linkingLoop r) =
      -(σ * Real.sin (Real.pi * a * r ^ 2 / 2)) := by
  have hb : roundPoint (r ^ 2) (2 * (Real.pi / 4)) = linkingLoop r 0 :=
    congrArg (roundPoint _) (by ring)
  have hR : ∀ t, linkingLoop r t ∈ D \ plane := fun t => ⟨hrD t, linkingLoop_notMem_plane hr t⟩
  rw [loopTrace_eq (isConnection_windForm a) (contMDiff_linkingLoop r) (linkingLoop_two_pi r) hR rfl
    (roundPoint_mem_slitPiece hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (hb ▸ hrD 0)) ((square_roundPoint _ _).trans hb) (isSpinHolonomy_windForm hD hr σ a),
    halfAngle_re]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [show (((1 : ℤˣ) : ℤ) * Real.pi + Real.pi * a * r ^ 2) / 2 =
      Real.pi * a * r ^ 2 / 2 + Real.pi / 2 by push_cast; ring, Real.cos_add_pi_div_two]
    simp
  · rw [show (((-1 : ℤˣ) : ℤ) * Real.pi + Real.pi * a * r ^ 2) / 2 =
      Real.pi * a * r ^ 2 / 2 - Real.pi / 2 by push_cast; ring, Real.cos_sub_pi_div_two]
    simp

/-! ### The loop in the unit ball -/

/-- The loop around the plane at the distance `9 / 16`, in the unit ball less the plane. -/
def ballLoop (t : ℝ) : offDisc (S := plane) Metric.isOpen_ball
    (Homeomorph.refl ↥(Metric.ball (0 : Coord 4) 1)) fun _ => Iff.rfl :=
  ⟨linkingLoop (3 / 4) t,
    by rw [linkingLoop, mem_ball_zero_iff, norm_roundPoint (by norm_num)]; norm_num,
    linkingLoop_notMem_plane (by norm_num) t⟩

/-- It is smooth. -/
theorem contMDiff_ballLoop : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Coord 4) ∞ ballLoop := fun t =>
  (ContMDiffAt.subtypeVal_comp_iff _ ballLoop t).1 (contMDiff_linkingLoop _ t)

/-- Its coordinates. -/
theorem ballCoord_ballLoop (t : ℝ) : ballCoord (S := plane) Metric.isOpen_ball
    (Homeomorph.refl ↥(Metric.ball (0 : Coord 4) 1)) (fun _ => Iff.rfl) (ballLoop t) =
      ((0, 0), ⟨9 / 16 * Real.sin t, 9 / 16 * Real.cos t⟩) := by
  have h : ballCoord (S := plane) Metric.isOpen_ball
    (Homeomorph.refl ↥(Metric.ball (0 : Coord 4) 1)) (fun _ => Iff.rfl) (ballLoop t) =
      toPlane (roundPoint ((3 / 4) ^ 2) (Real.pi / 2 - t)) := rfl
  rw [h, roundPoint, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  norm_num [toPlane, Complex.equivRealProdCLM_symm_apply, Complex.ext_iff,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos]

/-- Its points lie in the shell. -/
theorem ballLoop_mem_ballShell (t : ℝ) : (ballLoop t : Coord 4) ∈ ballShell (S := plane)
    Metric.isOpen_ball (Homeomorph.refl ↥(Metric.ball (0 : Coord 4) 1)) fun _ => Iff.rfl := by
  refine ⟨ballLoop t, ?_, rfl⟩
  rw [mem_preimage, ballCoord_ballLoop]
  have h : ‖(⟨9 / 16 * Real.sin t, 9 / 16 * Real.cos t⟩ : ℂ)‖ = 9 / 16 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk]
    linear_combination (9 / 16) ^ 2 * Real.sin_sq_add_cos_sq t
  exact ⟨by norm_num, by rw [mem_ofPred_eq, h]; norm_num⟩

/-- It runs once around the disc. -/
theorem linksDisc_ballLoop : LinksDisc (S := plane) Metric.isOpen_ball
    (Homeomorph.refl ↥(Metric.ball (0 : Coord 4) 1)) (fun _ => Iff.rfl) ballLoop := by
  have hb : ∀ t, (((0, 0), ⟨9 / 16 * Real.sin t, 9 / 16 * Real.cos t⟩) : (ℝ × ℝ) × ℂ) ∈
      productBall := fun t => by
    rw [← ballCoord_ballLoop]
    exact ((range_ballCoord _ _ _).subset ⟨_, rfl⟩).1
  have hc : ∀ t, Real.sin t = 0 → 9 / 16 * Real.cos t ≠ 0 := fun t h h' => by
    have := Real.sin_sq_add_cos_sq t
    rw [h, (mul_eq_zero.1 h').resolve_left (by norm_num)] at this
    norm_num at this
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [ballCoord_ballLoop, mem_slitBall one_ne_zero]
    refine ⟨hb t, ?_⟩
    rcases (Real.sin_nonneg_of_mem_Icc ht).eq_or_lt with h | h
    · exact Or.inr (hc t h.symm)
    · exact Or.inl (by simpa using h)
  · rw [ballCoord_ballLoop, mem_slitBall (by norm_num)]
    refine ⟨hb t, ?_⟩
    have h0 : 0 ≤ Real.sin (t - Real.pi) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.sin_sub_pi] at h0
    rcases h0.eq_or_lt with h | h
    · exact Or.inr (hc t (by linarith))
    · exact Or.inl (show 0 < -1 * (9 / 16 * Real.sin t) by linarith)
  · rw [ballCoord_ballLoop]
    norm_num
  · rw [ballCoord_ballLoop]
    norm_num

end FurtherTheorems.DottedFoams

end
