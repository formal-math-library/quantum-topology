/-
Coordinates of points and of their images in the upper half-space model of hyperbolic space.
-/
import Canon.Published.Hyperbolic.HalfSpace

/-!
# Coordinates in the upper half-space model

The point `(a, r)` of the upper half-space lies over `a` at the height `r`, and points with the same
coordinates are equal. A similarity acts separately on the two coordinates.
-/

noncomputable section

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The point `(a, r)` lies over `a`. -/
theorem base_point (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : base (point a r hr) = a :=
  base_mk a r _

/-- The point `(a, r)` has the height `r`. -/
theorem height_point (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (point a r hr).height = r :=
  height_mk a r _

/-- The point below a point depends continuously on it. -/
theorem continuous_base : Continuous (base (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous.comp continuous_subtype_val)

/-- Points with the same coordinates are equal. -/
theorem ext_point {x y : HalfSpaceModel n} (hb : base x = base y) (hh : x.height = y.height) :
    x = y :=
  Subtype.ext (by rw [← vector_base_height x, ← vector_base_height y, hb, hh])

/-- The point below the image of a similarity. -/
theorem base_similarity {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
    (x : HalfSpaceModel n) : base (similarity s hs L b x) = s • L (base x) + b :=
  base_mk _ _ _

/-- The height of the image of a similarity. -/
theorem height_similarity {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
    (x : HalfSpaceModel n) : (similarity s hs L b x).height = s * x.height :=
  height_mk _ _ _

/-- A similarity without linear part in the coordinates of `ℝⁿ⁺¹`. -/
theorem coe_similarity {s : ℝ} (hs : 0 < s) (b : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    (similarity s hs (.refl ℝ _) b x).1 = s • x.1 + vector b 0 := by
  change vector _ _ = _
  rw [← vector_base_height x]
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [vector_last]
  · simp [vector_castSucc]

/-- Each point is the image of the point over the origin at the height one. -/
theorem similarity_point (x : HalfSpaceModel n) (hx : 0 < x.height) :
    similarity x.height hx (.refl ℝ _) (base x) (point 0 1 one_pos) = x := by
  refine ext_point ?_ ?_
  · rw [base_similarity, base_point, map_zero, smul_zero, zero_add]
  · rw [height_similarity, height_point, mul_one]

/-- The isometries of hyperbolic space act transitively. -/
theorem exists_apply_eq (x y : HalfSpaceModel n) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, g x = y := by
  refine ⟨(similarity x.height x.2 (.refl ℝ _) (base x)).symm.trans
    (similarity y.height y.2 (.refl ℝ _) (base y)), ?_⟩
  refine Eq.trans ?_ (similarity_point y y.2)
  exact congrArg (similarity y.height y.2 (.refl ℝ _) (base y))
    ((IsometryEquiv.symm_apply_eq _).2 (similarity_point x x.2).symm)

end Published.Hyperbolic

end
