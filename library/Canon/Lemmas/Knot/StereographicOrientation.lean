/-
The inverse stereographic projection `ℝ³ → S³` preserves orientation.
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The inverse stereographic projection preserves orientation

Euclidean space `ℝ³` carries the orientation of its standard basis and the 3-sphere, the unit
sphere of `ℝ⁴`, is oriented as the boundary of the unit ball, outward normal first
(`Manifold.sphereOrientation 3`).  For these orientations the inverse stereographic projection
`Knot.stereoInv : ℝ³ → S³` preserves orientation.  So the orientation of the 3-sphere for which
`Knot.stereoInv` preserves orientation, used for links in `S³ = ℝ³ ∪ {∞}`, is
`Manifold.sphereOrientation 3`.

The proof computes at the origin: `stereoInv 0 = (0, 0, 0, -1)` and the partial derivatives
there are `2e₀`, `2e₁`, `2e₂`, so the determinant of the four vectors is `8 > 0`; since `ℝ³` is
connected and `stereoInv` is a local diffeomorphism, the sign is the same at every point.

## Main results

* `Knot.fderiv_coe_stereoInv_zero_single`: the partial derivatives of `stereoInv` at the origin.
* `Knot.mfderiv_stereoInv_bijective`: the differential of `stereoInv` is bijective.
* `Knot.preserves_stereoInv`: `stereoInv` preserves orientation.
* `Knot.preserves_stereoInv_iff`: the standard orientation of the 3-sphere is the only one for
  which it does.
-/

open scoped Manifold ContDiff
open Module Metric

namespace Knot

/-- The inverse stereographic projection along the `j`-th coordinate axis of `ℝ³`. -/
theorem stereoInv_smul_single (j : Fin 3) (t : ℝ) :
    (stereoInv (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)) =
      (2 * t / (t ^ 2 + 1)) • EuclideanSpace.single j.castSucc (1 : ℝ) +
        ((t ^ 2 - 1) / (t ^ 2 + 1)) • EuclideanSpace.single 3 (1 : ℝ) := by
  have hn : ‖t • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      sq_abs]
  rw [stereoInv_apply, hn]
  ext i
  fin_cases j <;> fin_cases i <;> simp

/-- The derivative at the origin of the inverse stereographic projection along the `j`-th
coordinate axis is twice the `j`-th basis vector of `ℝ⁴`. -/
theorem hasDerivAt_stereoInv_smul_single (j : Fin 3) :
    HasDerivAt (fun t : ℝ =>
      (stereoInv (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)))
      ((2 : ℝ) • EuclideanSpace.single j.castSucc (1 : ℝ)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t / (t ^ 2 + 1)) 2 0 := by
    have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have hb : HasDerivAt (fun t : ℝ => t ^ 2 + 1) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (1 : ℝ)
    have h := ha.fun_div hb (by norm_num)
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / (t ^ 2 + 1)) 0 0 := by
    have ha : HasDerivAt (fun t : ℝ => t ^ 2 - 1) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).sub_const (1 : ℝ)
    have hb : HasDerivAt (fun t : ℝ => t ^ 2 + 1) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (1 : ℝ)
    have h := ha.fun_div hb (by norm_num)
    simpa using h
  have h3 : HasDerivAt (fun t : ℝ =>
      (2 * t / (t ^ 2 + 1)) •
          (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) +
        ((t ^ 2 - 1) / (t ^ 2 + 1)) •
          (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))
      ((2 : ℝ) • (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) +
        (0 : ℝ) • (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))) 0 :=
    (h1.smul_const _).add (h2.smul_const _)
  have h4 : (fun t : ℝ =>
      (stereoInv (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4))) =
      fun t : ℝ => (2 * t / (t ^ 2 + 1)) • EuclideanSpace.single j.castSucc (1 : ℝ) +
        ((t ^ 2 - 1) / (t ^ 2 + 1)) • EuclideanSpace.single 3 (1 : ℝ) :=
    funext (stereoInv_smul_single j)
  have h5 : (2 : ℝ) • (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) +
      (0 : ℝ) • (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) =
      (2 : ℝ) • EuclideanSpace.single j.castSucc (1 : ℝ) := by
    rw [zero_smul, add_zero]
  rw [h4, ← h5]
  exact h3

/-- The partial derivatives at the origin of the inverse stereographic projection, read in `ℝ⁴`:
the `j`-th one is twice the `j`-th basis vector. -/
theorem fderiv_coe_stereoInv_zero_single (j : Fin 3) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) 0
      (EuclideanSpace.single j (1 : ℝ)) = (2 : ℝ) • EuclideanSpace.single j.castSucc (1 : ℝ) := by
  have hg : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) 0 :=
    contDiff_coe_stereoInv.differentiable (by simp) 0
  have h1 := hg.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ =>
      (stereoInv (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) 0
        (EuclideanSpace.single j (1 : ℝ))) 0 := by
    simpa [HasLineDerivAt] using h1
  exact h2.unique (hasDerivAt_stereoInv_smul_single j)

/-- The inverse stereographic projection preserves orientation at the origin of `ℝ³`, for the
standard orientations of `ℝ³` and of the 3-sphere: the point `(0, 0, 0, -1)` followed by the
partial derivatives `2e₀`, `2e₁`, `2e₂` has determinant `8`. -/
theorem preservesAt_stereoInv_zero :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) stereoInv 0 := by
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3
    (contMDiff_stereoInv.mdifferentiableAt (by simp))]
  have hfam : (Fin.cons (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) fun j : Fin 3 =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) 0
        (EuclideanSpace.single j (1 : ℝ)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![!₂[0, 0, 0, -1], !₂[2, 0, 0, 0], !₂[0, 2, 0, 0], !₂[0, 0, 2, 0]] := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.cons_zero, stereoInv_zero]
      rfl
    · rw [Fin.cons_succ, fderiv_coe_stereoInv_zero_single]
      ext i
      fin_cases j <;> fin_cases i <;> simp
  rw [hfam, Basis.det_apply]
  have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      ![(!₂[0, 0, 0, -1] : EuclideanSpace ℝ (Fin 4)), !₂[2, 0, 0, 0], !₂[0, 2, 0, 0],
        !₂[0, 0, 2, 0]] = !![0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2; -1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply]
  have hdet : (!![0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2; -1, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).det = 8 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  rw [hM, hdet]
  norm_num

/-- The differential of the inverse stereographic projection is bijective at every point. -/
theorem mfderiv_stereoInv_bijective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) stereoInv x) := by
  have hinj := mfderiv_stereoInv_injective x
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) stereoInv x
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- The inverse stereographic projection `ℝ³ → S³` preserves orientation, for the standard
orientation of `ℝ³` and the standard orientation of the 3-sphere as the boundary of the unit
ball of `ℝ⁴`. -/
theorem preserves_stereoInv :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) stereoInv := by
  intro x
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
    isPreconnected_univ (contMDiff_stereoInv.of_le (by simp)).contMDiffOn
    (fun y _ => mfderiv_stereoInv_bijective y) (Set.mem_univ 0) preservesAt_stereoInv_zero
    (Set.mem_univ x)

/-- The inverse stereographic projection does not reverse orientation. -/
theorem not_reverses_stereoInv :
    ¬ (Manifold.Orientation.euclidean 3).Reverses (Manifold.sphereOrientation 3) stereoInv :=
  fun h => (preserves_stereoInv 0).not_neg (h 0)

/-- The standard orientation of the 3-sphere is the only orientation of the 3-sphere for which
the inverse stereographic projection from `ℝ³`, with its standard orientation, preserves
orientation. -/
theorem preserves_stereoInv_iff
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (Manifold.Orientation.euclidean 3).Preserves o stereoInv ↔
      o = Manifold.sphereOrientation 3 := by
  constructor
  · intro h
    rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with h1 | h1
    · exact h1
    · subst h1
      exact absurd (h 0) (preserves_stereoInv 0).not_neg
  · rintro rfl
    exact preserves_stereoInv

end Knot
