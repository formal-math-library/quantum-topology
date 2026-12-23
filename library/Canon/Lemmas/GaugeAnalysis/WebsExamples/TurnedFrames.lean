/-
The side on which transport multiplies.
-/
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FrameDirection

/-!
# Transport with frames that do not commute with the connection

Space has two charts whose frames differ by the half turn about the third axis, which reverses the
generator of the rotations about the first.  So one connection has the components `J dx₀` and
`-J dx₀` in them.  Parallel transport multiplies by the connection on the left, which is
compatible with the change of frames; multiplication on the right would allow no transport along a
loop on which `x 0` moves.

## Main results

* `GaugeAnalysis.WebsExamples.isHolonomy_turnedForm`: transport returns to the identity.
* `GaugeAnalysis.WebsExamples.isSpinHolonomy_turnedForm`: so does transport in the lift.
-/

noncomputable section

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.CylinderExamples FarTopology.Excision.CircleModel

namespace GaugeAnalysis.WebsExamples

/-- The half turn about the third axis. -/
def flipTurn : End3 := ofMatrix (Matrix.diagonal ![-1, -1, 1])

/-- The third imaginary unit, over that half turn. -/
def flipUnit : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Its coordinates. -/
theorem flipUnit_coords :
    flipUnit.re = 0 ∧ flipUnit.imI = 0 ∧ flipUnit.imJ = 0 ∧ flipUnit.imK = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- It is a unit. -/
theorem star_flipUnit_mul_self : star flipUnit * flipUnit = 1 ∧ flipUnit * star flipUnit = 1 := by
  obtain ⟨a, b, c, d⟩ := flipUnit_coords
  constructor <;> ext <;> simp [a, b, c, d, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

/-- It is an involution. -/
theorem flipTurn_mul_self : flipTurn * flipTurn = 1 := by
  simp only [flipTurn, ofMatrix, ← map_mul, Matrix.diagonal_mul_diagonal]
  convert map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3))
  rw [← Matrix.diagonal_one]
  congr 1
  funext k
  fin_cases k <;> simp

/-- It reverses the generator. -/
theorem flipTurn_generator : flipTurn * generator = -(generator * flipTurn) := by
  simp only [flipTurn, generator, ofMatrix, ← map_mul, ← map_neg]
  congr 1
  ext a b
  rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;> simp

/-- It is a rotation. -/
theorem isRotation_flipTurn : IsRotation flipTurn := by
  refine ⟨?_, ?_⟩
  · have e : star flipTurn = flipTurn := by
      simp only [flipTurn, ofMatrix, ← map_star]
      congr 1
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [e, flipTurn_mul_self]
  · rw [ContinuousLinearMap.det, flipTurn, ofMatrix,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
      LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
    simp

/-- The frame of a chart, from that of the first. -/
def turnFrame (i : Bool) : End3 := if i then flipTurn else 1

/-- The quaternion over that frame. -/
def turnUnit (i : Bool) : ℍ[ℝ] := if i then flipUnit else 1

/-- The bundle whose frames in the two charts differ by the half turn. -/
def flippedBundle : BifoldBundle doubleAtlas where
  transition (i j : Bool) _ _ := turnFrame j * turnFrame i
  isRotation (i j : Bool) _ _ _ _ _ := by
    cases i <;> cases j <;>
      simp [turnFrame, isRotation_one, isRotation_flipTurn, flipTurn_mul_self]
  transition_self (i : Bool) _ _ := by cases i <;> simp [turnFrame, flipTurn_mul_self]
  transition_comp (i j l : Bool) _ _ _ _ _ _ _ _ := by
    cases i <;> cases j <;> cases l <;> simp [turnFrame, flipTurn_mul_self]
  exists_extension _ _ _ _ _ := ⟨fun _ => _, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The quaternion lies over the half turn. -/
theorem liftsRotation_flipUnit :
    LiftsRotation flipUnit flipTurn ∧ LiftsRotation (star flipUnit) flipTurn := by
  obtain ⟨ha, hb, hc, hd⟩ := flipUnit_coords
  have hn : ‖flipUnit‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self flipUnit
    rw [Quaternion.normSq_def'] at h
    simp [ha, hb, hc, hd] at h
    nlinarith [norm_nonneg flipUnit]
  refine ⟨⟨hn, fun v => ?_⟩, ⟨(norm_star flipUnit).trans hn, fun v => ?_⟩⟩ <;>
    ext <;> simp [ha, hb, hc, hd, flipTurn, ofMatrix_apply, Matrix.diagonal_apply,
      im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The lift by the quaternions, one piece for each chart. -/
def turnedLift : SpinLift flippedBundle univ where
  pieces := {p | p.2 = univ}
  isOpen_piece p hp := by
    simp only [mem_ofPred_eq] at hp
    exact ⟨hp ▸ isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _⟩⟩
  exists_piece m _ := ⟨(true, univ), rfl, m, mem_univ _, rfl⟩
  lift p q _ _ := turnUnit q.1 * star (turnUnit p.1)
  liftsRotation := by
    rintro ⟨i, _⟩ _ ⟨j, _⟩ _ _ _ _ _ _
    change LiftsRotation (turnUnit j * star (turnUnit i)) (turnFrame j * turnFrame i)
    have hk := star_flipUnit_mul_self.2
    cases i <;> cases j <;> simp [turnUnit, turnFrame, liftsRotation_one, hk, flipTurn_mul_self,
      liftsRotation_flipUnit]
  lift_comp := by
    rintro ⟨i, _⟩ _ ⟨j, _⟩ _ ⟨l, _⟩ _ _ _ _ _ _ _ _ _
    change turnUnit l * star (turnUnit j) * (turnUnit j * star (turnUnit i)) = _
    have hk := star_flipUnit_mul_self.1
    rw [mul_assoc, ← mul_assoc (star (turnUnit j))]
    cases j <;> simp [turnUnit, hk]
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The components `J dx₀` and `-J dx₀` in the two charts. -/
def turnedForm : FrameOneForm doubleAtlas :=
  fun (i : Bool) _ μ => if μ = 0 then (if i then -generator else generator) else 0

/-- It is a connection. -/
theorem isConnection_turnedForm : flippedBundle.IsConnection turnedForm := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ h => absurd (mem_univ _) h, fun i x μ => ?_,
    fun (i : Bool) (j : Bool) V ψ hl r hr _ μ => ?_⟩
  · have hs : star (-generator) = generator := by
      rw [show -generator = star generator from star_generator.symm, star_star]
    simp only [turnedForm]
    split_ifs <;> simp [star_generator, star_zero_end, hs]
  · have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have hj : jacobian ψ r = 1 := by
      rw [← jacobian_id r]
      ext a b
      simp [jacobian, e.fderiv_eq]
    have h2 : generator * flipTurn = -(flipTurn * generator) := by
      rw [flipTurn_generator, neg_neg]
    have h3 : -generator * flipTurn = flipTurn * generator := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [flipTurn_generator]
    have h4 : flipTurn * -generator = -(flipTurn * generator) :=
      ContinuousLinearMap.ext fun v => by simp
    cases i <;> cases j <;> fin_cases μ <;>
      simp [hj, flippedBundle, turnFrame, turnedForm, pderiv, Matrix.one_apply, flipTurn_mul_self,
        zero_smul_end, h2, h3, h4]

/-- The coefficient of transport along a path. -/
theorem sum_smul_turnedForm (v : Coord 3) (j : Bool) (x : Coord 3) :
    ∑ μ, v μ • turnedForm j x μ = (if j then -v 0 else v 0) • generator := by
  cases j
  · simp [turnedForm, smul_zero_end]
  · simp only [turnedForm, Fin.sum_univ_three, if_true]
    simp [smul_zero_end]
    module

/-- **Transport multiplies by the connection on the left.**  Along every closed loop the connection
returns to the identity in the frames of the first chart. -/
theorem isHolonomy_turnedForm {c : ℝ → Coord 3} (hper : c (2 * Real.pi) = c 0) :
    IsHolonomy flippedBundle turnedForm c false (c 0) 1 := by
  refine ⟨fun t (j : Bool) _ => turnFrame j * rotation (c 0 0 - c t 0),
    by simp [turnFrame, rotation_zero], by simp [turnFrame, rotation_zero, hper],
    fun t _ (j : Bool) k y z _ _ _ _ => ?_, fun a b (j : Bool) γ _ _ hγ hm => ?_⟩
  · change turnFrame k * _ = turnFrame k * turnFrame j * (turnFrame j * _)
    rw [mul_assoc, ← mul_assoc (turnFrame j)]
    cases j <;> simp [turnFrame, flipTurn_mul_self]
  · have hc0 : ∀ s ∈ Icc a b, c s 0 = γ s 0 := fun s hs =>
      congrArg (fun x : Coord 3 => x 0) (hm s hs).2.symm
    have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => turnFrame j * rotation (c 0 0 - c s 0))
        (turnFrame j * (-deriv γ t 0 • (generator * rotation (c 0 0 - c t 0)))) t := fun t ht => by
      refine HasDerivAt.const_mul _ (((hasDerivAt_rotation _).scomp t
        (((hasDerivAt_coord_zero hγ ht).const_sub (c 0 0)))).congr_of_eventuallyEq ?_ |>.congr_deriv
          ?_)
      · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        simp [hc0 s hs]
      · rw [hc0 t (Ioo_subset_Icc_self ht)]
    refine ⟨?_, fun t ht => (hd t ht).congr_deriv ?_⟩
    · refine continuousOn_const.mul (((continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_rotation s).continuousAt).comp_continuousOn
          ((continuousOn_const (c := c 0 0)).sub ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
            hγ.continuousOn))).congr fun s hs => ?_)
      simp [hc0 s hs]
    · show _ = (-∑ μ, deriv γ t μ • turnedForm j (γ t) μ) * (turnFrame j * rotation _)
      rw [sum_smul_turnedForm]
      refine ContinuousLinearMap.ext fun v => ?_
      cases j
      · simp only [turnFrame, Bool.false_eq_true, if_false, one_mul, mul_apply_eq_comp,
          smul_apply, neg_apply]
        module
      · have h := congrArg (fun T : End3 => T (rotation (c 0 0 - c t 0) v)) flipTurn_generator
        simp only [mul_apply_eq_comp, neg_apply] at h
        simp only [turnFrame, if_true, mul_apply_eq_comp, smul_apply, neg_apply, map_smul, h]
        module

/-- **The same in the lift.** -/
theorem isSpinHolonomy_turnedForm {c : ℝ → Coord 3} (hper : c (2 * Real.pi) = c 0) :
    IsSpinHolonomy turnedLift turnedForm c (false, univ) (c 0) 1 := by
  refine ⟨fun t q _ => turnUnit q.1 * halfAngle (c 0 0 - c t 0),
    by simp [turnUnit, halfAngle_zero], by simp [turnUnit, halfAngle_zero, hper],
    fun t _ q _ o _ y _ z _ _ _ => ?_, fun a b q γ _ _ _ hγ hm => ?_⟩
  · change turnUnit o.1 * _ = turnUnit o.1 * star (turnUnit q.1) * (turnUnit q.1 * _)
    have hk := star_flipUnit_mul_self.1
    rw [mul_assoc, ← mul_assoc (star (turnUnit q.1))]
    obtain ⟨j, s⟩ := q
    cases j <;> simp [turnUnit, hk]
  · have hc0 : ∀ s ∈ Icc a b, c s 0 = γ s 0 := fun s hs =>
      congrArg (fun x : Coord 3 => x 0) (hm s hs).2.symm
    have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => turnUnit q.1 * halfAngle (c 0 0 - c s 0))
        (turnUnit q.1 * (-deriv γ t 0 • ((1 / 2 : ℝ) • (unitI * halfAngle (c 0 0 - c t 0))))) t :=
      fun t ht => by
      refine HasDerivAt.const_mul _ (((hasDerivAt_halfAngle _).scomp t
        (((hasDerivAt_coord_zero hγ ht).const_sub (c 0 0)))).congr_of_eventuallyEq ?_ |>.congr_deriv
          ?_)
      · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        simp [hc0 s hs]
      · rw [hc0 t (Ioo_subset_Icc_self ht)]
    refine ⟨?_, fun t ht => (hd t ht).congr_deriv ?_⟩
    · refine continuousOn_const.mul ((continuous_halfAngle.comp_continuousOn
          ((continuousOn_const (c := c 0 0)).sub ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
            hγ.continuousOn))).congr fun s hs => ?_)
      simp [hc0 s hs]
    · show _ = (-∑ μ, deriv γ t μ • spinValue (turnedForm q.1 (γ t) μ)) *
        (turnUnit q.1 * halfAngle (c 0 0 - c t 0))
      obtain ⟨j, s⟩ := q
      obtain ⟨ha, hb, hc, hu⟩ := flipUnit_coords
      cases j <;> ext <;> simp [turnUnit, ha, hb, hc, hu, turnedForm, Fin.sum_univ_three, unitI_re,
        unitI_imI, unitI_imJ, unitI_imK, spin_re, spin_imI, spin_imJ, spin_imK, generator,
        ofMatrix_apply, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> ring

end GaugeAnalysis.WebsExamples

end
