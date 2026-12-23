/-
Solid tori with a given orientation.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ArcTube

/-!
# Solid tori with a given orientation

A solid torus in an oriented three-manifold preserves the orientation or reverses it everywhere.  In
the second case a reflection of the plane makes it preserve the orientation.

## Main result

* `FurtherProofs.SingularCube.exists_preserves_tonguePoint`
-/

open scoped ContDiff Manifold
open Manifold Module

noncomputable section

namespace FurtherProofs.SingularCube

/-- A solid torus or its mirror image preserves the orientation in the coordinates near the
tongue. -/
theorem exists_preserves_tonguePoint {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (o : Orientation (𝓡 3) M)
    {τ : Circle × ℂ → M} (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) :
    ∃ σ : ℂ ≃ₐ[ℝ] ℂ, (Orientation.euclidean 3).Preserves o
      fun p => τ ((tonguePoint 1 p).1, σ (tonguePoint 1 p).2) := by
  have hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun p => τ (tonguePoint 1 p) := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) _
      (SingularInstanton.ArcLink.isLocalDiffeomorph_tonguePoint p) (hτ _)
  rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.euclidean 3) o (n := ∞) (by simp)
    isPreconnected_univ fun p _ => hq p with ho | ho
  · exact ⟨.refl, fun p => ho p (Set.mem_univ p)⟩
  let S : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p 0, p 1, -p 2]
        invFun := fun p => !₂[p 0, p 1, -p 2]
        map_add' := fun a b => by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun r a => by ext i; fin_cases i <;> simp
        left_inv := fun p => by ext i; fin_cases i <;> simp
        right_inv := fun p => by ext i; fin_cases i <;> simp }
  have hS (p) : S p = !₂[p 0, p 1, -p 2] := rfl
  have h1 : (fun p => τ ((tonguePoint 1 p).1, Complex.conjAe (tonguePoint 1 p).2)) =
      (fun p => τ (tonguePoint 1 p)) ∘ S := funext fun p => congrArg τ (by
    simp [tonguePoint, hS, ← Complex.exp_conj, map_ofNat])
  refine ⟨Complex.conjAe, fun p => ?_⟩
  have h2 := Orientation.preservesAt_neg_neg_iff.2 (ho (S p) (Set.mem_univ _))
  rw [Orientation.neg_neg] at h2
  rw [h1]
  refine h2.comp (Orientation.euclidean_preservesAt_neg_of_det_neg ?_)
    (hq.mdifferentiable (by simp) _) S.differentiableAt.mdifferentiableAt
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, ContinuousLinearEquiv.fderiv, hS]

end FurtherProofs.SingularCube
