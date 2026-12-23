/-
Doubles over the ball, with the first or with the last coordinate forgotten.
-/
import Canon.Lemmas.FoxMilnor.DoubleSphere
import Canon.Published3.Topology.SphereDouble

/-!
# Two models of the double of a ball

`FoxMilnor.double` and `FoxMilnor.doubleMap` fold the sphere onto the ball along its first
coordinate, `Published3.sphereDouble` and `Published3.sphereDoubleMap` along its last one.  The
cyclic shift of the coordinates is an isometry of the sphere that carries the ones to the others.

## Main definitions

* `Published3.Links.SphereDouble.shift`: the shift of the coordinates of the sphere.

## Main results

* `Published3.Links.SphereDouble.image_double`: doubles of subsets.
* `Published3.Links.SphereDouble.shift_doubleMap`: doubles of maps.
-/

open Metric

namespace Published3.Links.SphereDouble

variable {m n : ℕ}

/-- The isometry of the unit sphere that moves the first coordinate to the last place. -/
noncomputable def shift (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ᵢ
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toEquiv := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (n + 1)).symm).toEquiv.subtypeEquiv
    fun x => by simp
  isometry_toFun := fun x y =>
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (n + 1)).symm).isometry x.1 y.1

/-- The last coordinate after the shift. -/
theorem shift_last (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (shift n x).1 (Fin.last n) = x.1 0 := by
  change x.1 (finRotate (n + 1) (Fin.last n)) = x.1 0
  rw [finRotate_last]

/-- After the shift the last coordinate is forgotten instead of the first one. -/
theorem sphereFold_shift (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereFold (shift n x) = FoxMilnor.fold n x := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change x.1 (finRotate (n + 1) i.castSucc) = x.1 i.succ
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

/-- **Doubles of subsets of the ball.** The shift of the coordinates carries the double along the
first coordinate onto the double along the last one. -/
theorem image_double (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    shift n '' FoxMilnor.double n D = sphereDouble D := by
  refine Set.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (shift n).surjective x
  rw [(shift n).injective.mem_set_image, sphereDouble, Set.mem_preimage, sphereFold_shift,
    FoxMilnor.mem_double]

/-- **Doubles of maps of balls.** For a map that sends the boundary to the boundary, the shift of
the coordinates carries the double along the first coordinate to the double along the last one. -/
theorem shift_doubleMap
    (f : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : ∀ y, ‖y.1‖ = 1 → ‖(f y).1‖ = 1) (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    shift n (FoxMilnor.doubleMap f x) = sphereDoubleMap f hf (shift m x) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  induction i using Fin.lastCases with
  | cast i =>
    have h := congrArg (fun y => y.1 i) (sphereFold_shift (FoxMilnor.doubleMap f x))
    rw [FoxMilnor.fold_doubleMap] at h
    refine h.trans ?_
    simp only [sphereDoubleMap, sphereFold_shift, Fin.snoc_castSucc]
  | last =>
    rw [shift_last]
    simp only [sphereDoubleMap, sphereFold_shift, Fin.snoc_last, shift_last]
    rcases lt_trichotomy (x.1 0) 0 with h | h | h
    · rw [FoxMilnor.doubleMap, if_neg (not_le.2 h), FoxMilnor.lower_zero, Real.sign_of_neg h,
        neg_one_mul]
    · rw [FoxMilnor.doubleMap_of_nonneg f h.ge, FoxMilnor.upper_zero, h, Real.sign_zero,
        hf _ ((FoxMilnor.norm_fold_eq_one_iff x).2 h)]
      simp
    · rw [FoxMilnor.doubleMap_of_nonneg f h.le, FoxMilnor.upper_zero, Real.sign_of_pos h, one_mul]

end Published3.Links.SphereDouble
