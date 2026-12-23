/-
Frames with different vectors negated are homotopic.
-/
import Canon.Lemmas.Links2.SpinStructure.TurnedFraming

/-!
# Frames with a vector negated

Negating one vector of every frame of a continuous family gives a family for the opposite
orientation. Another choice of the vector gives a homotopic family: half a turn in the plane of the
two vectors negates both.

## Main results

* `Published2.SpinStructure.homotopic_negSingle_comp`: the two families are homotopic.
-/

open scoped Manifold
open Module Manifold

namespace Published2.SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o o' : Manifold.Orientation I M}

/-- Negating the vectors with the number `k` in a continuous family of frames gives a family
homotopic to the one with the vectors with the number `k'` negated. -/
theorem homotopic_negSingle_comp (ho : ∀ x, o'.toFun x = -o.toFun x) (k k' : Fin (finrank ℝ E))
    {X : Type*} [TopologicalSpace X] (γ : C(X, OrientedFrameBundle o)) :
    ((OrientedFrameBundle.negSingle ho k).comp γ).Homotopic
      ((OrientedFrameBundle.negSingle ho k').comp γ) := by
  by_cases h : k = k'
  · rw [h]
  have hu : Continuous fun x : unitInterval × X => Circle.exp (Real.pi * (x.1 : ℝ)) := by fun_prop
  refine ⟨⟨turnedFraming (((OrientedFrameBundle.negSingle ho k).comp γ).comp ContinuousMap.snd)
    k k' h ⟨_, hu⟩, fun x => ?_, fun x => ?_⟩⟩
  · change OrientedFrameBundle.rotationLoop (OrientedFrameBundle.negSingle ho k (γ x)) k k' h
      (Circle.exp (Real.pi * 0)) = _
    rw [mul_zero, Circle.exp_zero, OrientedFrameBundle.rotationLoop_one]
    rfl
  · change OrientedFrameBundle.rotationLoop (OrientedFrameBundle.negSingle ho k (γ x)) k k' h
      (Circle.exp (Real.pi * 1)) = OrientedFrameBundle.negSingle ho k' (γ x)
    rw [mul_one, Circle.exp_pi_eq_neg_one]
    refine OrientedFrameBundle.ext_vec rfl fun m => ?_
    by_cases hk : m = k
    · subst hk
      rw [OrientedFrameBundle.vec_rotationLoop_neg_one_left, OrientedFrameBundle.vec_negSingle_self,
        OrientedFrameBundle.vec_negSingle_of_ne ho h]
      exact neg_neg (show E from (γ x).vec m)
    by_cases hk' : m = k'
    · subst hk'
      rw [OrientedFrameBundle.vec_rotationLoop_neg_one_right,
        OrientedFrameBundle.vec_negSingle_self,
        OrientedFrameBundle.vec_negSingle_of_ne ho hk]
      rfl
    rw [OrientedFrameBundle.vec_rotationLoop_neg_one_of_ne _ h hk hk',
      OrientedFrameBundle.vec_negSingle_of_ne ho hk, OrientedFrameBundle.vec_negSingle_of_ne ho hk']

end Published2.SpinStructure
