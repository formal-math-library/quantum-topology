/-
The torus of dimension one as the circle.
-/
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The torus of dimension one

## Main definition

* `FurtherProofs.InstantonKnot.circlePoint`: the points of the torus as complex numbers.

## Main result

* `FurtherProofs.InstantonKnot.exists_diffeomorph_circle`: it is a diffeomorphism.
-/

open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The points of the torus of dimension one as complex numbers. -/
def circlePoint (q : FlatTorus 1) : Circle :=
  AddCircle.toCircle (q 0)

/-- The torus of dimension one is the circle. -/
theorem exists_diffeomorph_circle :
    ∃ κ : FlatTorus 1 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle, ∀ q, κ q = circlePoint q := by
  have h1 : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun q : FlatTorus 1 => FlatTorus.toPiCircle q 0 :=
    fun q => by
      obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (FlatTorus.isLocalDiffeomorph_proj ∞ y) ?_
      let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
        (EuclideanSpace.equiv (Fin 1) ℝ).trans (.funUnique (Fin 1) ℝ ℝ)
      rw [show (fun q => FlatTorus.toPiCircle q 0) ∘ FlatTorus.proj =
        (fun t : ℝ => Circle.exp (2 * Real.pi * t)) ∘ L from
          funext fun y => congrFun (FlatTorus.toPiCircle_proj y) 0]
      exact (L.toDiffeomorph.isLocalDiffeomorph y).comp (𝓡 1) Circle
        (Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne' (L y))
  exact ⟨h1.diffeomorphOfBijective ⟨fun q q' h => FlatTorus.bijective_toPiCircle.1 (funext fun i =>
    Subsingleton.elim 0 i ▸ h), fun ζ => (FlatTorus.bijective_toPiCircle.2 fun _ => ζ).imp
      fun q h => congrFun h 0⟩, fun _ => rfl⟩

end FurtherProofs.InstantonKnot
