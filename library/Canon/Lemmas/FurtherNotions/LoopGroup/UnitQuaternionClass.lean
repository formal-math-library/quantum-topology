import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpecialUnitaryClass

/-!
# A conjugacy class of `SU(2)` with nonzero two-form

The two-form of a conjugacy class pairs the generating fields of `ξ` and `η` to
`(1/2) ((Ad_c ξ, η) - (Ad_c η, ξ))`. For the unit quaternion `(3 + 4 i) / 5` this does not vanish.

## Main results

* `FurtherNotions.LoopGroup.imaginary_adjointRep`: the adjoint action of the unit quaternions is
  conjugation of imaginary quaternions.
* `FurtherNotions.LoopGroup.exists_pairing_ne`: the formula takes a value other than zero.
-/

open Metric
open scoped Quaternion Manifold ContDiff

noncomputable section

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

namespace FurtherNotions.LoopGroup

/-- The Lie algebra of the unit quaternions in the quaternions: the differential of the inclusion
at the unit. -/
def imaginary : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) →ₗ[ℝ] ℍ[ℝ] :=
  (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1).toLinearMap

/-- Every imaginary quaternion comes from the Lie algebra. -/
theorem exists_imaginary_eq (p : ℍ[ℝ]) (hp : p.re = 0) : ∃ a, imaginary a = p := by
  have h : p ∈ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Quaternion.inner_def]
    simpa using hp
  exact h

/-- The adjoint action of the unit quaternions is conjugation of imaginary quaternions. -/
theorem imaginary_adjointRep (P : sphere (0 : ℍ[ℝ]) 1)
    (Z : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) :
    imaginary (LieGroup.adjointRep (𝓡 3) P Z) = (P : ℍ[ℝ]) * (imaginary Z * (↑(P⁻¹) : ℍ[ℝ])) := by
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ] (P : ℍ[ℝ])).comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (↑(P⁻¹) : ℍ[ℝ]))
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : sphere (0 : ℍ[ℝ]) 1 => P * x * P⁻¹) 1 :=
    ((contMDiff_mul_right (I := 𝓡 3) (n := ∞) (a := P⁻¹)).comp
      (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := P))).contMDiffAt.mdifferentiableAt (by simp)
  have h2 : ∀ x : sphere (0 : ℍ[ℝ]) 1,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x := fun x =>
    ((contMDiff_coe_sphere (m := ∞)) x).mdifferentiableAt (by simp)
  have e := mfderiv_comp_apply (1 : sphere (0 : ℍ[ℝ]) 1) (h2 _) h1 Z
  rw [show ((↑) ∘ fun x : sphere (0 : ℍ[ℝ]) 1 => P * x * P⁻¹) = L ∘ ((↑) :
      sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) from funext fun x => by
    show ((P * x * P⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = (P : ℍ[ℝ]) * (x * (↑(P⁻¹) : ℍ[ℝ]))
    rw [unitSphere.coe_mul, unitSphere.coe_mul, mul_assoc],
    mfderiv_comp_apply (1 : sphere (0 : ℍ[ℝ]) 1) L.mdifferentiableAt (h2 _) Z,
    ContinuousLinearMap.mfderiv_eq, show P * 1 * P⁻¹ = 1 by simp] at e
  exact e.symm

/-- The unit quaternion `(3 + 4 i) / 5`. -/
def oblique : sphere (0 : ℍ[ℝ]) 1 := ⟨Quaternion.ofFour (3 / 5) (4 / 5) 0 0, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num⟩

/-- At `(3 + 4 i) / 5` the form of conjugacy classes is not zero, whatever the invariant form. -/
theorem exists_pairing_ne (m : LieGroup.OrthogonalStructure (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) :
    ∃ ξ η, m.form (LieGroup.adjointRep (𝓡 3) oblique ξ) η ≠
      m.form (LieGroup.adjointRep (𝓡 3) oblique η) ξ := by
  by_contra! h
  have hAd : ∀ ξ, LieGroup.adjointRep (𝓡 3) oblique (LieGroup.adjointRep (𝓡 3) oblique ξ) = ξ := by
    intro ξ
    rw [← sub_eq_zero]
    refine m.nondegenerate.1 _ fun η => ?_
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, h, m.adjoint_invariant]
    exact m.isSymm.eq _ _
  obtain ⟨b, hb⟩ := exists_imaginary_eq (Quaternion.ofFour 0 0 1 0) rfl
  have h2 := congrArg imaginary (hAd b)
  rw [imaginary_adjointRep, imaginary_adjointRep, hb] at h2
  have hinv : (↑(oblique⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) =
      Quaternion.ofFour (3 / 5) (-4 / 5) 0 0 := by
    rw [unitSphere.coe_inv]
    refine inv_eq_of_mul_eq_one_right ?_
    ext <;> simp [oblique] <;> norm_num
  rw [hinv] at h2
  have h3 := congrArg (fun x : ℍ[ℝ] => x.imJ) h2
  norm_num [oblique] at h3

end FurtherNotions.LoopGroup
