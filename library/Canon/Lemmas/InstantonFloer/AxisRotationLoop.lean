/-
The loop of rotations about an axis is not null-homotopic in the rotation group of three-space.
-/
import Canon.Lemmas.InstantonFloer.KleinSection
import Canon.Lemmas.Manifold3.ProjectiveSpaceSign

/-!
# The loop of rotations about an axis

The rotation of three-space about the first axis by the angle of a point `z` of the circle is
covered, as `z` runs once around, by the path `cos (π t) + sin (π t) i` of unit quaternions, which
runs from `1` to `-1`.  So the loop is not null-homotopic in `SO(3)`.

## Main definitions and results

* `InstantonFloer.axisRotation`: the loop, as a map of the circle into `SO(3)`.
* `InstantonFloer.not_nullhomotopic_axisRotation`: it is not null-homotopic.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace InstantonFloer

/-- The matrix of the rotation about the first axis by the angle of `z`. -/
def axisRotationMatrix (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re]

/-- A point of the circle has coordinates with squares of sum one. -/
theorem circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  simpa [Complex.normSq_apply] using Circle.normSq_coe z

/-- The loop of rotations about the first axis, by the angle of the point of the circle. -/
def axisRotation : C(Circle, SO3) where
  toFun z := ⟨axisRotationMatrix z, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (by
      have h := circle_re_sq_add_im_sq z
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [axisRotationMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith),
      by
      have h := circle_re_sq_add_im_sq z
      simp [axisRotationMatrix, Matrix.det_fin_three]
      linarith⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    have hr : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have hi : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i <;> fin_cases j <;> simp [axisRotationMatrix] <;> fun_prop

/-- Conjugation by a quaternion in the plane of `1` and `i` turns the plane of `j` and `k`. -/
theorem conj_imaginary_of_plane (a b p q r : ℝ) :
    (⟨a, b, 0, 0⟩ : ℍ[ℝ]) * ⟨0, p, q, r⟩ * star (⟨a, b, 0, 0⟩ : ℍ[ℝ]) =
      ⟨0, (a * a + b * b) * p, (a * a - b * b) * q - 2 * (b * a) * r,
        2 * (b * a) * q + (a * a - b * b) * r⟩ := by
  ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> ring

/-- A loop of rotations that is null-homotopic has a null-homotopic image in projective space,
and the image of the loop about the first axis is covered by a path from `1` to `-1`. -/
theorem not_nullhomotopic_axisRotation : ¬ axisRotation.Nullhomotopic := by
  intro hnull
  let π₀ : C(SO3, Manifold3.SphereQuotient Quaternion.signSubgroup) :=
    ⟨fun g => Quaternion.adPairHomeomorph.symm ⟨colPair g, colPair_mem g⟩,
      Quaternion.adPairHomeomorph.symm.continuous.comp (continuous_colPair.subtype_mk _)⟩
  let γ := π₀.comp axisRotation
  let g := FundamentalGroup.circleClass γ
  have hg : FundamentalGroup.RepresentsLoop g γ := FundamentalGroup.representsLoop_circleClass γ
  obtain ⟨ξ, hξ⟩ := Manifold3.SphereQuotient.exists_monoidHom_signSubgroup (γ 1)
  have hone : g = 1 := hg.eq_one_iff_nullhomotopic.2 (hnull.comp_right π₀)
  have hc : ∀ t : ℝ, (⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0⟩ : ℍ[ℝ]) ∈
      sphere (0 : ℍ[ℝ]) 1 := fun t => mem_sphere_zero_iff_norm.2
    (norm_eq_one_of_coordinates _ (by simp))
  let c : C(unitInterval, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun t => ⟨_, hc t⟩, by
      refine Continuous.subtype_mk ?_ _
      have h : (fun t : unitInterval =>
          (⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0⟩ : ℍ[ℝ])) =
          fun t : unitInterval => Real.cos (Real.pi * t) • (1 : ℍ[ℝ]) +
            Real.sin (Real.pi * t) • (unitI : ℍ[ℝ]) := by
        funext t
        ext <;> simp [unitI] <;>
          first | exact mul_zero _ | exact (mul_zero _).symm | exact (mul_one _).symm
      rw [h]
      fun_prop⟩
  have h1 : ξ g = -1 := by
    refine hξ g γ c hg (fun t => ?_) (Subtype.ext ?_)
    · refine Quaternion.adPairHomeomorph.injective (Subtype.ext ?_)
      rw [Quaternion.coe_adPairHomeomorph_mk]
      simp only [γ, π₀, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Homeomorph.apply_symm_apply]
      have hcos : Real.cos (2 * Real.pi * t) =
          Real.cos (Real.pi * t) * Real.cos (Real.pi * t) -
            Real.sin (Real.pi * t) * Real.sin (Real.pi * t) := by
        rw [← Real.cos_add]; congr 1; ring
      have hsin : Real.sin (2 * Real.pi * t) =
          2 * (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) := by
        rw [← mul_assoc, ← Real.sin_two_mul]; congr 1; ring
      have hexp : (2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hre : (Complex.exp (2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I)).re =
          Real.cos (2 * Real.pi * t) := by
        rw [hexp, Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp (2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I)).im =
          Real.sin (2 * Real.pi * t) := by
        rw [hexp, Complex.exp_ofReal_mul_I_im]
      have hsq := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [sq, sq] at hsq
      have hsq' : Real.cos (Real.pi * t) * Real.cos (Real.pi * t) +
          Real.sin (Real.pi * t) * Real.sin (Real.pi * t) = 1 := by linarith [hsq]
      refine Prod.ext ((conj_imaginary_of_plane _ _ 1 0 0).trans ?_)
        ((conj_imaginary_of_plane _ _ 0 1 0).trans ?_) <;>
        ext <;> simp [colPair, axisRotation, axisRotationMatrix, hre, him, hcos, hsin, hsq']
    · ext <;> simp [c] <;> first | rfl | exact neg_zero.symm
  rw [hone, map_one] at h1
  exact absurd h1 (by decide)

end InstantonFloer
