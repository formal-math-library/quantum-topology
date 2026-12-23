/-
Phases on the resolved conifold, and the rotations of the three-sphere.
-/
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereIsometry
import Mathlib.Analysis.Complex.Isometry

/-!
# Phases on the resolved conifold

The two circles that multiply the columns of the matrices by phases act on the resolved conifold and
preserve its standard Kähler forms.  The subgroup of opposite phases acts on the three-sphere.

## Main definitions

* `SkeinCount.phase c`: the action of the phases `c`.
* `SkeinCount.rotate s`: the rotation of `ℝ⁴` by `s` and `-s` in two planes.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real
open scoped ContDiff

noncomputable section

namespace SkeinCount

/-- The phases `c` multiply the columns of the matrices. -/
def phase (c : Fin 2 → Circle) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ≃L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (.piCongrRight fun _ => .piCongrRight fun j =>
    (rotation (c j)).toContinuousLinearEquiv)

variable (c : Fin 2 → Circle)

/-- The action of the phases in coordinates. -/
theorem phase_apply (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    phase c x = (x.1, fun i j => c j * x.2 i j) := rfl

/-- The phases preserve the standard Kähler form. -/
theorem standardForm_phase (k : ℝ) (x v w : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    standardForm k (phase c x) ![phase c v, phase c w] = standardForm k x ![v, w] := by
  have h (j : Fin 2) : (c j : ℂ).re * (c j : ℂ).re + (c j : ℂ).im * (c j : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have h0 (i j : Fin 2) : ((phase c v).2 i j).re * ((phase c w).2 i j).im -
      ((phase c w).2 i j).re * ((phase c v).2 i j).im =
        (v.2 i j).re * (w.2 i j).im - (w.2 i j).re * (v.2 i j).im := by
    simp only [phase_apply, Complex.mul_re, Complex.mul_im]
    linear_combination ((v.2 i j).re * (w.2 i j).im - (w.2 i j).re * (v.2 i j).im) * h j
  simp only [standardForm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    coneForm_apply, areaForm_apply, h0]
  rfl

/-- The phases do not change the line spanned by the columns. -/
theorem columnLine_phase (W : Fin 2 → Fin 2 → ℂ) :
    columnLine (fun i j => c j * W i j) = columnLine W := by
  have h (i j : Fin 2) : Complex.normSq (c j * W i j) = Complex.normSq (W i j) := by
    rw [map_mul, Circle.normSq_coe, one_mul]
  have h0 (j : Fin 2) : c j * W 1 j * (starRingEnd ℂ) (c j * W 0 j) =
      W 1 j * (starRingEnd ℂ) (W 0 j) := by
    rw [map_mul, mul_mul_mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]
  simp only [columnLine, h, h0]

/-- The rotation of `ℝ⁴` by the angle `s` in the first two coordinates and by `-s` in the others. -/
def rotate (s : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun x := !₂[cos s * x 0 - sin s * x 1, sin s * x 0 + cos s * x 1,
        cos s * x 2 + sin s * x 3, cos s * x 3 - sin s * x 2]
      map_add' x y := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' a x := by
        ext i
        fin_cases i <;> simp <;> ring
      norm_map' x := by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        congr 1
        simp
        linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * cos_sq_add_sin_sq s } rfl

/-- The rotation in coordinates. -/
theorem rotate_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    rotate s x = !₂[cos s * x 0 - sin s * x 1, sin s * x 0 + cos s * x 1,
      cos s * x 2 + sin s * x 3, cos s * x 3 - sin s * x 2] := rfl

/-- Over the rotation of the covectors stands the action of the phases on the cone. -/
theorem coneLift_rotate (s : ℝ) (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    coneLift (covectorMap (rotate s) a) = phase ![Circle.exp s, Circle.exp (-s)] (coneLift a) := by
  have h1 : conePoint (covectorMap (rotate s) a) = ![cos s * conePoint a 0 - sin s * conePoint a 1,
      sin s * conePoint a 0 + cos s * conePoint a 1, cos s * conePoint a 2 + sin s * conePoint a 3,
      cos s * conePoint a 3 - sin s * conePoint a 2] := by
    funext k
    rw [conePoint, covectorMap_apply, (rotate s).norm_map]
    fin_cases k <;> simp [conePoint, rotate_apply] <;> ring
  have hs : (Circle.exp (-s) : ℂ) = cos s - sin s * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  have h : quadricMatrix (conePoint (covectorMap (rotate s) a)) =
      fun i j => ![Circle.exp s, Circle.exp (-s)] j * quadricMatrix (conePoint a) i j := by
    rw [h1]
    generalize conePoint a = z
    generalize Circle.exp (-s) = c at hs
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix, Complex.exp_mul_I, hs]
    · linear_combination -(Complex.sin s * z 1) * Complex.I_sq
    · linear_combination Complex.sin s * z 3 * Complex.I_sq
    · linear_combination -(Complex.sin s * z 3) * Complex.I_sq
    · linear_combination -(Complex.sin s * z 1) * Complex.I_sq
  rw [coneLift, h, phase_apply]
  exact Prod.ext (columnLine_phase _ _) rfl

/-- **Rotations of the sphere** act on the resolved conifold by opposite phases. -/
theorem conifoldMap_rotate (s : ℝ) (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    conifoldMap (covectorMap (rotate s) a) =
      phase ![Circle.exp s, Circle.exp (-s)] (conifoldMap a) := by
  by_cases h : cotangentRetraction a ∈ cotangentSphere ∧ (cotangentRetraction a).2 ≠ 0
  · have h1 : a.1 ≠ 0 := fun h0 => fst_ne_zero h.1 (by simp [cotangentRetraction, h0])
    rw [conifoldMap_eq_coneLift_retraction h1 h.2, conifoldMap_eq_coneLift_retraction
      ((map_ne_zero_iff _ (rotate s).injective).2 h1) (by
        rw [cotangentRetraction_covectorMap]
        exact (map_ne_zero_iff _ (rotate s).injective).2 h.2), cotangentRetraction_covectorMap,
      coneLift_rotate]
  · rw [conifoldMap, conifoldMap, if_neg h, if_neg, phase_apply]
    · exact Prod.ext rfl (funext₂ fun _ _ => (mul_zero _).symm)
    · rwa [cotangentRetraction_covectorMap, covectorMap_mem, covectorMap_apply,
        map_ne_zero_iff _ (rotate s).injective]

end SkeinCount
