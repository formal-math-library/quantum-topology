/-
The Khovanov complex of a diagram with a circle added.
-/
import Canon.Lemmas.Khovanov.AddLoop
import Canon.Lemmas.Khovanov.KinkDecomposition

/-!
# The Khovanov complex of a diagram with a circle added

The bracket complex of a diagram `D` with a disjoint circle added is the tensor product of the one
of `D` and the module `V` on `1` and `x`, of degrees `1` and `-1`, with the differential of `D` on
the first factor.

* `KhovanovB.exists_linearEquiv_eq_circleTensor`
-/

universe u

open Diagram TensorProduct

namespace KhovanovB

variable (R : Type u) [CommRing R] (D : PD)

/-- **The complex of a diagram with a circle added.**  The map `KhovanovB.circleTensor` is an
isomorphism of bigraded complexes: it is bijective, commutes with the differentials, and carries
`y ⊗ 1 + z ⊗ x` into height `i` and degree `j` exactly when `y` and `z` have height `i` and the
degrees `j - 1` and `j + 1`. -/
theorem exists_linearEquiv_eq_circleTensor :
    ∃ e : (EnhancedState D → R) ⊗[R] DualNumber R ≃ₗ[R] (EnhancedState D.addLoop → R),
      (∀ t, e t = circleTensor R D t) ∧
      (∀ t, differential R D.addLoop (e t) = e ((differential R D).rTensor (DualNumber R) t)) ∧
      ∀ i j y z, e (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps) ∈ bracketPiece R D.addLoop i j ↔
        y ∈ bracketPiece R D i (j - 1) ∧ z ∈ bracketPiece R D i (j + 1) := by
  refine ⟨.ofBijective _ (circleTensor_bijective R D), fun _ => rfl, fun t => ?_,
    fun i j y z => ?_⟩
  · obtain ⟨y, z, rfl⟩ := exists_eq_tmul_one_add_tmul_eps R t
    rw [map_add (LinearMap.rTensor _ _), LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    refine funext fun S => ?_
    rw [← S.addLoop_removeLoop, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
      circleTensor_add_apply_addLoop, differential_apply, EnhancedState.sum_addLoop]
    simp only [circleTensor_add_apply_addLoop, incidence_addLoop, EnhancedState.loopLabel_addLoop,
      EnhancedState.removeLoop_addLoop]
    cases S.loopLabel <;> simp [differential_apply]
  · have hq : ∀ (x : EnhancedState D) (ℓ : Bool),
        (x.addLoop ℓ).qDegree = x.qDegree + if ℓ = true then -1 else 1 := fun x ℓ => by
      rw [EnhancedState.qDegree_eq_removeLoop, EnhancedState.removeLoop_addLoop,
        EnhancedState.loopLabel_addLoop]
    refine ⟨fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun ⟨h1, h2⟩ S hS => ?_⟩
    · have h1 := h (x.addLoop false) (by
        rwa [LinearEquiv.ofBijective_apply, circleTensor_add_apply_addLoop])
      rw [hq] at h1
      exact ⟨h1.1, by simpa using eq_sub_of_add_eq h1.2⟩
    · have h1 := h (x.addLoop true) (by
        rwa [LinearEquiv.ofBijective_apply, circleTensor_add_apply_addLoop])
      rw [hq] at h1
      exact ⟨h1.1, by simpa using eq_sub_of_add_eq h1.2⟩
    · rw [← S.addLoop_removeLoop, LinearEquiv.ofBijective_apply,
        circleTensor_add_apply_addLoop] at hS
      rw [← S.addLoop_removeLoop, hq]
      cases h : S.loopLabel
      · rw [h] at hS
        exact ⟨(h1 _ hS).1, by simp [(h1 _ hS).2]⟩
      · rw [h] at hS
        exact ⟨(h2 _ hS).1, by simp [(h2 _ hS).2]⟩

end KhovanovB
