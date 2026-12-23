/-
The standard feet are disjoint embedded balls.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition

/-!
# The standard feet

The attaching maps of the standard handles of one level are affine maps with disjoint images, one
end of each handle with and the other against the orientation of space.

## Main results

* `FurtherNotions.RelativeHandlebody.isFeet_standardFeet`: the standard handles have disjoint feet.
* `FurtherNotions.RelativeHandlebody.eq_of_standardFoot_apply_zero`: the first coordinate of a point in
  a foot determines the foot.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The linear part of the attaching maps of the standard handles. -/
def footLinear (b : Bool) : Space →ₗ[ℝ] Space where
  toFun v := !₂[(if b then -1 else 1) * v 0 / 8, v 1 / 8, v 2 / 8]
  map_add' v w := by
    ext j
    cases b <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by
    ext j
    cases b <;> fin_cases j <;> simp <;> ring

/-- The attaching map of a standard handle is its linear part followed by a translation. -/
theorem standardFoot_eq (i : ℕ) (z : ℝ) (b : Bool) : standardFoot i z b =
    fun v => (footLinear b).toContinuousLinearMap v + standardFoot i z b 0 := by
  ext v j
  cases b <;> fin_cases j <;> simp [standardFoot, footLinear] <;> ring

/-- The determinant of the linear part of a standard foot is `1 / 512` up to the sign that belongs
to the end of the handle. -/
theorem det_footLinear (b : Bool) :
    LinearMap.det (footLinear b) = (if b then -1 else 1) / 512 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases b <;> simp [LinearMap.toMatrix_apply, footLinear] <;> norm_num

/-- The derivative of the attaching map of a standard handle is its linear part at every point. -/
theorem fderiv_standardFoot (i : ℕ) (z : ℝ) (b : Bool) (v : Space) :
    fderiv ℝ (standardFoot i z b) v = (footLinear b).toContinuousLinearMap := by
  rw [standardFoot_eq]
  exact ((footLinear b).toContinuousLinearMap.hasFDerivAt.add_const _).fderiv

/-- The attaching maps of the standard handles are smooth. -/
theorem contDiff_standardFoot (i : ℕ) (z : ℝ) (b : Bool) : ContDiff ℝ ∞ (standardFoot i z b) := by
  rw [standardFoot_eq]
  exact (footLinear b).toContinuousLinearMap.contDiff.add contDiff_const

/-- The first coordinate of the attaching map of a standard handle. -/
theorem standardFoot_apply_zero (i : ℕ) (z : ℝ) (b : Bool) (v : Space) :
    standardFoot i z b v 0 = (2 * i + b.toNat : ℕ) + 1 / 2 + (if b then -1 else 1) * v 0 / 8 := by
  cases b
  · simp [standardFoot]
  · simp [standardFoot]
    ring

/-- Different feet on one level are disjoint, also when they are somewhat larger. -/
theorem eq_of_standardFoot_apply_zero {i j : ℕ} {z z' : ℝ} {b c : Bool} {v w : Space}
    (hv : |v 0| ≤ 4) (hw : |w 0| < 4) (h : standardFoot i z b v 0 = standardFoot j z' c w 0) :
    i = j ∧ b = c := by
  have hv' : |(if b then -1 else 1) * v 0| ≤ 4 := by cases b <;> simpa using hv
  have hw' : |(if c then -1 else 1) * w 0| < 4 := by cases c <;> simpa using hw
  rw [standardFoot_apply_zero, standardFoot_apply_zero] at h
  rw [abs_le] at hv'
  rw [abs_lt] at hw'
  have h1 : 2 * i + b.toNat < 2 * j + c.toNat + 1 := by
    have : ((2 * i + b.toNat : ℕ) : ℝ) < (2 * j + c.toNat : ℕ) + 1 := by linarith
    exact_mod_cast this
  have h2 : 2 * j + c.toNat < 2 * i + b.toNat + 1 := by
    have : ((2 * j + c.toNat : ℕ) : ℝ) < (2 * i + b.toNat : ℕ) + 1 := by linarith
    exact_mod_cast this
  cases b <;> cases c <;> simp at h1 h2 ⊢ <;> omega

/-- The attaching maps of the standard handles are injective. -/
theorem standardFoot_injective (i : ℕ) (z : ℝ) (b : Bool) : Injective (standardFoot i z b) := by
  intro v w h
  have h0 := congrArg (fun p : Space => p 0) h
  have h1 := congrArg (fun p : Space => p 1) h
  have h2 := congrArg (fun p : Space => p 2) h
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot] at h0 h1 h2 ⊢ <;> linarith

/-- The coordinates of a point of the ball of radius `2` are at most `2` in absolute value. -/
theorem abs_apply_le {v : Space} (hv : v ∈ closedBall (0 : Space) 2) (i : Fin 3) : |v i| ≤ 2 :=
  (PiLp.norm_apply_le v i).trans (mem_closedBall_zero_iff.1 hv)

/-- The first `n` standard handles at one height have disjoint feet, one with and one against the
orientation of space for each handle. -/
theorem isFeet_standardFeet (n : ℕ) (z : ℝ) : IsFeet (standardFeet n z) where
  finite := ((finite_lt_nat n).image fun i => standardFoot i z).subset <| by
    rintro _ ⟨i, hi, rfl⟩
    exact mem_image_of_mem _ hi
  contDiff := by
    rintro _ ⟨i, -, rfl⟩ b
    exact contDiff_standardFoot i z b
  injective := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ b c v hv w hw e
    obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hv 0).trans (by norm_num))
      ((abs_apply_le hw 0).trans_lt (by norm_num)) (congrArg (fun p : Space => p 0) e)
    exact ⟨rfl, rfl, standardFoot_injective i z b e⟩
  det_false_pos := by
    rintro _ ⟨i, -, rfl⟩ v -
    rw [fderiv_standardFoot, LinearMap.det_toContinuousLinearMap, det_footLinear]
    norm_num
  det_true_neg := by
    rintro _ ⟨i, -, rfl⟩ v -
    rw [fderiv_standardFoot, LinearMap.det_toContinuousLinearMap, det_footLinear]
    norm_num

end FurtherNotions.RelativeHandlebody

end
