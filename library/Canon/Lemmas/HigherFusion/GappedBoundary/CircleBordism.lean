/-
The two framed circles have different signs.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FrameSign

/-!
# No framed surface joins the two framed circles

Along the bounding circle the frames of the last two coordinates turn once, along the non-bounding
circle they are constant.  So the first has the sign `1` and the second the sign `-1`, and no framed
surface joins them: as objects of the 2-category of framed bordisms of dimensions one to three they
have no 1-morphism in either direction.

## Main results

* `HigherFusion.frameSign_boundingCircleLoop`, `HigherFusion.frameSign_nonBoundingCircleLoop`: the
  signs of the two circles.
* `HigherFusion.isEmpty_homSpace_boundingCircleLoop`,
  `HigherFusion.isEmpty_homSpace_nonBoundingCircleLoop`: no framed surface joins them.
* `HigherFusion.not_isEquivalentObj_boundingCircleLoop`: they are not equivalent.
-/

open CategoryTheory Simplicial Opposite Bundle Matrix
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord Skein.FrameSign

noncomputable section

namespace HigherFusion

universe u

/-- The round circle is injective. -/
theorem injective_roundCircle : Function.Injective roundCircle := fun z w h => by
  have h1 : (z : ℂ).re / 8 = (w : ℂ).re / 8 :=
    congrArg (fun x : planarGraph circleIntervals circleHeight => x.1.1 0) h
  have h2 : 1 / 2 + (z : ℂ).im / 8 = 1 / 2 + (w : ℂ).im / 8 :=
    congrArg (fun x : planarGraph circleIntervals circleHeight => x.1.2.1 0) h
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

/-- The round circle is a slice of the annulus. -/
theorem mem_range_roundCircle {x : planarGraph circleIntervals circleHeight} :
    x ∈ Set.range roundCircle ↔
      x.1.2.2 = ExtSimplex.vertex 0 ∧ x.1.2.1 1 = 1 / 2 ∧ x.1.2.1 2 = 1 / 2 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨-, h1, h2⟩
    have hx : 64 * (x.1.1 0 ^ 2 + (x.1.2.1 0 - 1 / 2) ^ 2) - 1 / 2 = x.1.2.1 1 := x.2.1
    have hz : ‖(⟨8 * x.1.1 0, 8 * (x.1.2.1 0 - 1 / 2)⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linear_combination hx + h1
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (ExtSimplex.eq_vertex_zero _).symm))⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      show 8 * x.1.1 0 / 8 = x.1.1 0
      ring
    · fin_cases i
      · show 1 / 2 + 8 * (x.1.2.1 0 - 1 / 2) / 8 = x.1.2.1 0
        ring
      · exact h1.symm
      · exact h2.symm

/-- The tuple under the object on a vertex with empty ends. -/
theorem loopTuple_loopOfEmptyEnds
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌) (h : HasEmptyEnds p) :
    loopTuple (loopOfEmptyEnds.{u} p h) = p :=
  congrArg ULift.down (toCell_loopOfEmptyEnds p h)

/-- A slice decides the sign of an object on a vertex with empty ends. -/
theorem frameSign_loopOfEmptyEnds
    {p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌} (h : HasEmptyEnds p)
    {t : ℝ × ℝ} {s : ℤˣ} (ht : t ∈ heights p.1.1 0 (ExtSimplex.vertex 0))
    (hs : GraphInf.HasSign (p.1.2 0) (ExtSimplex.vertex 0) t s) :
    objMap ((frameSign.{u}).app (1 : ℕ)) (loopOfEmptyEnds p h) =
      gammaConst.ofElement 2 _ (ULift.up (Additive.ofMul s)) := by
  have he := emptyEnds_loopTuple (loopOfEmptyEnds.{u} p h) (0 : Fin 1)
  have hp := loopTuple_loopOfEmptyEnds.{u} p h
  refine funext fun β : Fin 1 => congrArg (fun s => ULift.up (Additive.ofMul s)) ?_
  obtain rfl := Fin.fin_one_eq_zero β
  rw [hp] at he ⊢
  exact (he.hasSign_of_slice ht hs).sign_eq

/-- The heights `1/2` lie in the unit intervals. -/
theorem half_mem_heights : (1 / 2, 1 / 2) ∈ heights circleIntervals 0 (ExtSimplex.vertex 0) :=
  have h : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  ⟨h, h⟩

/-- **The bounding circle has the sign `1`.** -/
theorem frameSign_boundingCircleLoop :
    objMap ((frameSign.{u}).app (1 : ℕ)) boundingCircleLoop =
      gammaConst.ofElement 2 _ (ULift.up (Additive.ofMul 1)) :=
  frameSign_loopOfEmptyEnds _ half_mem_heights (by
    have h := boundingCircleSimplex.hasSign_of_circle injective_roundCircle
      (t := (1 / 2, 1 / 2)) (fun _ => mem_range_roundCircle)
      (κ := (boundingCircleSimplex.cutFrame arrowLevel_one_len).comp roundCircle) fun _ => rfl
    rw [loopSign_boundingCircleSimplex, neg_neg] at h
    exact h)

/-- **The non-bounding circle has the sign `-1`.** -/
theorem frameSign_nonBoundingCircleLoop :
    objMap ((frameSign.{u}).app (1 : ℕ)) nonBoundingCircleLoop =
      gammaConst.ofElement 2 _ (ULift.up (Additive.ofMul (-1))) :=
  frameSign_loopOfEmptyEnds _ half_mem_heights (by
    have h := nonBoundingCircleSimplex.hasSign_of_circle injective_roundCircle
      (t := (1 / 2, 1 / 2)) (fun _ => mem_range_roundCircle)
      (κ := .const _ (flagFrame ![0, 1, 0] ![0, 0, 1])) fun z => by
        rw [frameCovec_one_nonBoundingCircleSimplex, frameCovec_two_nonBoundingCircleSimplex]
        rfl
    rw [loopSign_const] at h
    exact h)

/-- The two circles have different signs. -/
theorem frameSign_boundingCircleLoop_ne :
    objMap ((frameSign.{u}).app (1 : ℕ)) boundingCircleLoop ≠
      objMap ((frameSign.{u}).app (1 : ℕ)) nonBoundingCircleLoop := by
  rw [frameSign_boundingCircleLoop, frameSign_nonBoundingCircleLoop]
  exact fun h => absurd (congrArg (fun s => Additive.toMul (gammaConst.toElement s).down) h)
    (by decide)

/-- **No framed surface joins the bounding circle to the non-bounding one.** -/
theorem isEmpty_homSpace_boundingCircleLoop :
    IsEmpty (((framedBordLoop.{u}).obj (1 : ℕ)).homSpace boundingCircleLoop
      nonBoundingCircleLoop).Obj :=
  ⟨fun f => frameSign_boundingCircleLoop_ne (frameSign_eq_of_homSpace f)⟩

/-- **No framed surface joins the non-bounding circle to the bounding one.** -/
theorem isEmpty_homSpace_nonBoundingCircleLoop :
    IsEmpty (((framedBordLoop.{u}).obj (1 : ℕ)).homSpace nonBoundingCircleLoop
      boundingCircleLoop).Obj :=
  ⟨fun f => frameSign_boundingCircleLoop_ne (frameSign_eq_of_homSpace f).symm⟩

/-- The two framed circles are not equivalent as objects of the 2-category of bordisms of dimensions
one to three. -/
theorem not_isEquivalentObj_boundingCircleLoop :
    ¬ IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ)) boundingCircleLoop nonBoundingCircleLoop :=
  fun ⟨u, _⟩ => u.exists_rep.elim fun f _ => isEmpty_homSpace_boundingCircleLoop.false f

end HigherFusion
