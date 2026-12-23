/-
The disc collapsed onto the sphere, smoothly near its centre.
-/
import Canon.Lemmas.Lasagna.HandleClass.PlaneCollapse

/-!
# The collapse of a disc

The map `TransverseCount.diskCollapse` sends the disc of radius `3/4` of the plane onto the sphere,
its boundary and everything outside to one point.  It is smooth at the origin, with a bijective
differential, and takes its value there only once.

## Main definition and results

* `TransverseCount.diskCollapse`: the map.
* `TransverseCount.exists_preservesAt_diskCollapse`: it preserves an orientation at the origin.
-/

open Metric Module Set
open scoped Manifold ContDiff

noncomputable section

namespace TransverseCount

/-- The affine map of the plane to the complex plane with `0 ↦ 1` and derivative `4`. -/
private def shift (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (4 : ℝ) • Complex.orthonormalBasisOneI.repr.symm u + 1

private theorem contDiff_shift : ContDiff ℝ ∞ shift :=
  (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.const_smul _).add
    contDiff_const

/-- The plane collapsed outside the disc of radius `3/4` onto the sphere, smoothly at the origin. -/
def diskCollapse : C(EuclideanSpace ℝ (Fin 2), Lasagna.S2) :=
  Lasagna.planeCollapse.comp ⟨shift, contDiff_shift.continuous⟩

private theorem norm_smul_repr (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(4 : ℝ) • Complex.orthonormalBasisOneI.repr.symm u‖ = 4 * ‖u‖ := by
  rw [norm_smul, LinearIsometryEquiv.norm_map]
  norm_num

/-- The outside of the disc goes to the north pole. -/
theorem diskCollapse_of_le {u : EuclideanSpace ℝ (Fin 2)} (h : 3 / 4 ≤ ‖u‖) :
    diskCollapse u = Lasagna.northPole := by
  refine Lasagna.planeCollapse_of_two_le ?_
  have h1 := norm_sub_le_norm_add ((4 : ℝ) • Complex.orthonormalBasisOneI.repr.symm u) (1 : ℂ)
  rw [norm_smul_repr, norm_one] at h1
  exact le_trans (by linarith) h1

private theorem shift_zero : shift 0 = 1 := by simp [shift]

/-- Near the origin the collapse is one to one, with values that are taken nowhere else. -/
theorem eq_of_diskCollapse_eq {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 1 / 4)
    (h : diskCollapse v = diskCollapse u) : v = u := by
  have h1 : shift v = shift u := Lasagna.eq_of_planeCollapse_eq (by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul_repr, norm_one]
    linarith) h
  exact Complex.orthonormalBasisOneI.repr.symm.injective
    (smul_right_injective ℂ (four_ne_zero (α := ℝ)) (add_right_cancel h1))

/-- The value at the origin is taken only there. -/
theorem eq_zero_of_diskCollapse_eq {u : EuclideanSpace ℝ (Fin 2)}
    (h : diskCollapse u = diskCollapse 0) : u = 0 :=
  eq_of_diskCollapse_eq (by simp) h

private theorem contMDiffAt_planeCollapse_shift :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Lasagna.planeCollapse (shift 0) := by
  rw [shift_zero]
  exact Lasagna.contMDiffAt_planeCollapse one_ne_zero (by simp)

theorem mdifferentiableAt_diskCollapse : MDifferentiableAt (𝓡 2) (𝓡 2) diskCollapse 0 :=
  (contMDiffAt_planeCollapse_shift.comp 0 contDiff_shift.contMDiff.contMDiffAt).mdifferentiableAt
    (by simp)

/-- The collapse preserves an orientation at the origin. -/
theorem exists_preservesAt_diskCollapse : ∃ o : Manifold.Orientation (𝓡 2) Lasagna.S2,
    (Manifold.Orientation.euclidean 2).PreservesAt o diskCollapse 0 := by
  have hd : HasFDerivAt shift ((4 : ℝ) • (Complex.orthonormalBasisOneI.repr.symm :
      EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ).toContinuousLinearMap) 0 :=
    (((Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ).hasFDerivAt
      (x := 0)).const_smul (4 : ℝ)).add_const 1
  have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) diskCollapse 0) := by
    have hc := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))
      (g := Lasagna.planeCollapse) (f := shift)
      (contMDiffAt_planeCollapse_shift.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Lasagna.planeCollapse (shift 0)) := by
      rw [shift_zero]
      exact Lasagna.injective_mfderiv_planeCollapse one_ne_zero (by simp)
    have h2 : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) shift (0 : EuclideanSpace ℝ (Fin 2))) := by
      rw [mfderiv_eq_fderiv, hd.fderiv]
      exact fun a b hab => Complex.orthonormalBasisOneI.repr.symm.injective
        (smul_right_injective ℂ (four_ne_zero (α := ℝ)) hab)
    exact hc ▸ h1.comp h2
  have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) diskCollapse 0) := by
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) diskCollapse 0
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2)
    (Manifold.sphereOrientation 2) hbij with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

end TransverseCount
