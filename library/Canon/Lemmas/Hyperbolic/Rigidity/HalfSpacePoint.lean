/-
Horizontal and vertical coordinates on the upper half-space of every dimension.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry

/-!
# Horizontal coordinate and height

A point of the upper half-space `Uⁿ⁺¹` is a pair of a point of `ℝⁿ` (the boundary hyperplane) and
a positive height.

* `Hyperbolic.HalfSpaceModel.horiz`, `Hyperbolic.HalfSpaceModel.mk'`: the projection and the
  point with given coordinates.
* `Hyperbolic.HalfSpaceModel.cosh_dist_horiz`: the distance in these coordinates.
-/

open Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The horizontal coordinate of a point of the upper half-space, a point of `ℝⁿ`. -/
def horiz (x : HalfSpaceModel n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => x.1 i.castSucc

/-- The vector of `ℝⁿ⁺¹` with first coordinates `a` and last coordinate `r`. -/
def joinCoord (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc a.ofLp r)

@[simp] theorem joinCoord_last (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    joinCoord a r (Fin.last n) = r := by simp [joinCoord]

@[simp] theorem joinCoord_castSucc (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    joinCoord a r i.castSucc = a i := by simp [joinCoord]

/-- The point over `a` at height `r > 0`. -/
def mk' (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) : HalfSpaceModel n :=
  ⟨joinCoord a r, by simpa using hr⟩

@[simp] theorem horiz_mk' (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) :
    horiz (mk' a r hr) = a := by ext i; simp [horiz, mk']

@[simp] theorem height_mk' (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) :
    (mk' a r hr).height = r := joinCoord_last a r

theorem height_pos' (x : HalfSpaceModel n) : 0 < x.height := x.2

/-- Two points with the same horizontal coordinate and height are equal. -/
theorem ext_horiz {x y : HalfSpaceModel n} (h : horiz x = horiz y) (h' : x.height = y.height) :
    x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  refine Fin.lastCases h' (fun j => ?_) i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) h
  simpa [horiz] using this

/-- The Euclidean distance in horizontal coordinate and height. -/
theorem norm_sub_sq_eq (x y : HalfSpaceModel n) :
    ‖x.1 - y.1‖ ^ 2 = ‖horiz x - horiz y‖ ^ 2 + (x.height - y.height) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [horiz, height]

/-- The hyperbolic distance in horizontal coordinate and height. -/
theorem cosh_dist_horiz (x y : HalfSpaceModel n) :
    cosh (dist x y) =
      1 + (‖horiz x - horiz y‖ ^ 2 + (x.height - y.height) ^ 2) / (2 * x.height * y.height) := by
  rw [cosh_dist, norm_sub_sq_eq]

end Hyperbolic.HalfSpaceModel

end
