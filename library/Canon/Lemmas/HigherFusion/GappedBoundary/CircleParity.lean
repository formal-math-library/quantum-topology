import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.Bordism.Higher.FrameParity

/-!
# The two framed circles lie in different path components

On the bounding circle the last two box coordinates, read in the frame, turn once along the round
circle, and on the non-bounding circle they are constant.  So the first has an odd loop and the
second has none, and no path of framed bordisms joins them: not as 1-morphisms from the empty
manifold to itself, and not as objects of the 2-category of bordisms of dimensions one to three.

## Main results

* `HigherFusion.π₀_boundingCircle_ne_nonBoundingCircle`: the two circles as 1-morphisms.
* `HigherFusion.π₀_boundingCircleLoop_ne_nonBoundingCircleLoop`: the objects on the two circles.
-/

open CategoryTheory Simplicial Opposite Bundle Matrix
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord Skein.FrameSign

noncomputable section

namespace HigherFusion

universe u

/-- The height of the annulus read in the frame of the bounding circle. -/
theorem frameCovec_one_boundingCircleSimplex (x : boundingCircleSimplex.M) :
    boundingCircleSimplex.frameCovec 1 x = ![128 * x.1.1 0, 128 * (x.1.2.1 0 - 1 / 2), 0] := by
  refine (StrSimplex.eq_frameCovec fun v => ?_).symm
  have hv := (isGraphBordism_circle.mem_verticalSpace x.2 v.1).1 v.2
  rw [fderiv_circleHeight] at hv
  show ![128 * x.1.1 0, 128 * (x.1.2.1 0 - 1 / 2), 0] ⬝ᵥ ![v.1.1 0, v.1.2 0, v.1.2 2] = v.1.2 1
  rw [← hv]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- The last coordinate read in the frame of the bounding circle. -/
theorem frameCovec_two_boundingCircleSimplex (x : boundingCircleSimplex.M) :
    boundingCircleSimplex.frameCovec 2 x = ![0, 0, 1] := by
  refine (StrSimplex.eq_frameCovec fun v => ?_).symm
  show ![0, 0, 1] ⬝ᵥ ![v.1.1 0, v.1.2 0, v.1.2 2] = v.1.2 2
  simp [dotProduct, Fin.sum_univ_three]

/-- The height of the annulus read in the frame of the non-bounding circle. -/
theorem frameCovec_one_nonBoundingCircleSimplex (x : nonBoundingCircleSimplex.M) :
    nonBoundingCircleSimplex.frameCovec 1 x = ![0, 1, 0] := by
  refine (StrSimplex.eq_frameCovec fun v => ?_).symm
  show ![0, 1, 0] ⬝ᵥ ![_, v.1.2 1, v.1.2 2] = v.1.2 1
  simp [dotProduct, Fin.sum_univ_three]

/-- The last coordinate read in the frame of the non-bounding circle. -/
theorem frameCovec_two_nonBoundingCircleSimplex (x : nonBoundingCircleSimplex.M) :
    nonBoundingCircleSimplex.frameCovec 2 x = ![0, 0, 1] := by
  refine (StrSimplex.eq_frameCovec fun v => ?_).symm
  show ![0, 0, 1] ⬝ᵥ ![_, v.1.2 1, v.1.2 2] = v.1.2 2
  simp [dotProduct, Fin.sum_univ_three]

/-- The direction `1` of the level `(1, 0, 0)` has one interval. -/
theorem arrowLevel_one_len : (arrowLevel 1).len = 0 := rfl

/-- A constant loop of frames has the sign `1`. -/
theorem loopSign_const (F : Frame) : loopSign (.const _ F) = 1 :=
  (FundamentalGroup.segValue_comp (φ := spin) (η := spider) (s := Set.univ) (a := 0)
    (b := 2 * Real.pi) Set.ordConnected_univ (F := fun _ : ℝ => F) continuousOn_const
    (θ := fun _ => 0) continuousOn_const (Set.mapsTo_univ _ _)).trans
      (FundamentalGroup.segValue_self _ 0)

/-- The round circle in the annulus, at the height `1/2`. -/
def roundCircle : C(Circle, planarGraph circleIntervals circleHeight) where
  toFun z := ⟨((fun _ => (z : ℂ).re / 8), ![1 / 2 + (z : ℂ).im / 8, 1 / 2, 1 / 2],
    ExtSimplex.vertex 0), by
      have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        linarith
      have hi : -1 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (z : ℂ).re]
      refine ⟨?_, fun i => ?_⟩
      · show 64 * (((z : ℂ).re / 8) ^ 2 + (1 / 2 + (z : ℂ).im / 8 - 1 / 2) ^ 2) - 1 / 2 = 1 / 2
        linear_combination hz
      · fin_cases i
        · exact ⟨show (0 : ℝ) < 1 / 2 + (z : ℂ).im / 8 by linarith,
            show 1 / 2 + (z : ℂ).im / 8 < (1 : ℝ) by linarith⟩
        · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
        · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩⟩
  continuous_toFun := by
    have hcoe : Continuous fun z : Circle => (z : ℂ) := by fun_prop
    refine Continuous.subtype_mk ((continuous_pi fun _ => ?_).prodMk
      ((continuous_pi fun i => ?_).prodMk continuous_const)) _
    · exact (Complex.continuous_re.comp hcoe).div_const 8
    · fin_cases i
      · exact continuous_const.add ((Complex.continuous_im.comp hcoe).div_const 8)
      · exact continuous_const
      · exact continuous_const

/-- The frames of the bounding circle along the round circle turn once. -/
theorem loopSign_boundingCircleSimplex :
    loopSign ((boundingCircleSimplex.cutFrame arrowLevel_one_len).comp roundCircle) = -1 := by
  have hli : LinearIndependent ℝ ![![(16 : ℝ), 0, 0], ![0, 16, 0], ![0, 0, 1]] := by
    have h : IsUnit (Matrix.of ![![(16 : ℝ), 0, 0], ![0, 16, 0], ![0, 0, 1]]) := by
      simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    exact Matrix.linearIndependent_rows_iff_isUnit.2 h
  have h := seg_flagFrame_turn hli 0
  rw [zero_add] at h
  rw [← h, loopSign]
  congr 1
  funext t
  show flagFrame (boundingCircleSimplex.frameCovec 1 _) (boundingCircleSimplex.frameCovec 2 _) = _
  rw [frameCovec_one_boundingCircleSimplex, frameCovec_two_boundingCircleSimplex]
  congr 1
  have h1 : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h2 : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  show ![128 * (((Circle.exp t : Circle) : ℂ).re / 8),
    128 * (1 / 2 + ((Circle.exp t : Circle) : ℂ).im / 8 - 1 / 2), 0] = _
  rw [h1, h2]
  funext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp

/-- The bounding circle has an odd loop: along the round circle the frame of the last two
coordinates turns once. -/
theorem hasOddLoop_boundingCircle :
    StableStrTuple.HasOddLoop arrowLevel_one_len boundingCircle 0 :=
  ⟨1, boundingCircleSimplex, rfl, roundCircle, loopSign_boundingCircleSimplex⟩

/-- The non-bounding circle has no odd loop: the last two coordinates are vectors of its frame. -/
theorem not_hasOddLoop_nonBoundingCircle :
    ¬ StableStrTuple.HasOddLoop arrowLevel_one_len nonBoundingCircle 0 := by
  intro h
  obtain ⟨c, hc⟩ := (StableStrTuple.hasOddLoop_iff (σ := nonBoundingCircleSimplex) rfl).1 h
  have h1 : (nonBoundingCircleSimplex.cutFrame arrowLevel_one_len).comp c =
      .const _ (flagFrame ![0, 1, 0] ![0, 0, 1]) := by
    ext1 z
    show flagFrame (nonBoundingCircleSimplex.frameCovec 1 _)
      (nonBoundingCircleSimplex.frameCovec 2 _) = _
    rw [frameCovec_one_nonBoundingCircleSimplex, frameCovec_two_nonBoundingCircleSimplex]
    rfl
  rw [h1, loopSign_const] at hc
  exact absurd hc (by decide)

/-- **The two framed circles lie in different path components** of the 1-morphisms from the empty
manifold to itself. -/
theorem π₀_boundingCircle_ne_nonBoundingCircle :
    SSet.π₀.mk boundingCircle ≠ SSet.π₀.mk nonBoundingCircle := fun h =>
  not_hasOddLoop_nonBoundingCircle
    ((hasOddLoop_iff_of_π₀_eq arrowLevel_one_len h 0).1 hasOddLoop_boundingCircle)

/-- Two vertices of a simplicial set lie in one path component when their lifts to another universe
do. -/
theorem π₀_mk_eq_of_ulift {X : SSet.{0}} {p q : X _⦋0⦌}
    (h : SSet.π₀.mk (X := SSet.uliftFunctor.{u}.obj X) (ULift.up p) =
      SSet.π₀.mk (X := SSet.uliftFunctor.{u}.obj X) (ULift.up q)) :
    SSet.π₀.mk p = SSet.π₀.mk q :=
  congrArg (SSet.π₀.lift (X := SSet.uliftFunctor.{u}.obj X) (fun x => SSet.π₀.mk x.down)
    fun _ _ e => SSet.π₀.sound (SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq)
      (congrArg ULift.down e.tgt_eq))) h

/-- **The objects on the two framed circles lie in different path components** of the objects of
the 2-category of bordisms of dimensions one to three. -/
theorem π₀_boundingCircleLoop_ne_nonBoundingCircleLoop :
    SSet.π₀.mk boundingCircleLoop.{u} ≠ SSet.π₀.mk nonBoundingCircleLoop.{u} := fun h => by
  have h1 := congrArg (SSet.mapπ₀ (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
    (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2))) h
  refine π₀_boundingCircle_ne_nonBoundingCircle (π₀_mk_eq_of_ulift.{u} ?_)
  exact (congrArg SSet.π₀.mk (toCell_loopOfEmptyEnds _ hasEmptyEnds_boundingCircle)).symm.trans
    (h1.trans (congrArg SSet.π₀.mk (toCell_loopOfEmptyEnds _ hasEmptyEnds_nonBoundingCircle)))

end HigherFusion
