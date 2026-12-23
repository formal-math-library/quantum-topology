/-
Equations of the saddles which have the angles of the matrices of rank one.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeEquations
import Canon.Lemmas.FurtherProofs.SkeinTriangle.SaddleEquations
import Canon.Lemmas.FurtherProofs.SkeinTriangle.SaddleRadius

/-!
# Equations with the angles of the matrices of rank one

The surfaces of the changes of a crossing are given by the symmetric matrices of rank one, which
have a branched double cover.  So these matrices fix the angles around the surfaces.

## Main definition

* `FurtherProofs.SkeinTriangle.IsAngular h U f T`: the equations `T` have these angles.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isAngular`: there are such equations.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.Orbifold (IsRootAt)
open FurtherProofs.SingularCube (SaddleEquations)
open scoped Manifold ContDiff Topology
open Function Manifold Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The equations `T` of the pictures of a crossing and of their changes are the equations `f` of
the matrices of rank one on the open sets `U`, up to factors and conjugation.  These have square
roots on the double cover of the matrices. -/
structure IsAngular (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) {ι : Type}
    (U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))) (f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ)
    (T : SaddleEquations) : Prop where
  isSaddleRadius : IsSaddleRadius h
  isEquationSystem : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f
  subset_iUnion : cone ⊆ ⋃ i, U i
  exists_isRootAt (i : ι) (x : ℝ × ProjectivePlane) : 0 < x.1 → coneMap x ∈ U i →
    ∃ w, IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (f i) w x
  isConformalAt_moving {i : ι} {j : ZMod 3} {x : ℝ × EuclideanSpace ℝ (Fin 3)} :
    saddleMap h j x ∈ U i → IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (T.moving j)
      (f i ∘ saddleMap h j) x
  isConformalAt_still {i : ι} {j : ZMod 3} {q : EuclideanSpace ℝ (Fin 3)} :
    saddleMap h j (0, q) ∈ U i → IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (T.still j)
      (fun q => f i (saddleMap h j (0, q))) q

/-- **Equations with the angles of the matrices** exist. -/
theorem exists_isAngular : ∃ (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (ι : Type)
    (U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))) (f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ)
    (T : SaddleEquations), IsAngular h U f T := by
  obtain ⟨h, hh⟩ := exists_isSaddleRadius
  obtain ⟨ι, U, f, hf, hU, hw⟩ := exists_isEquationSystem_cone
  obtain ⟨T, hT⟩ := hh.exists_saddleEquations hf hU
  exact ⟨h, ι, U, f, T, hh, hf, hU, hw, fun {i j x} => (hT i j).1 x, fun {i j q} => (hT i j).2 q⟩

end FurtherProofs.SkeinTriangle
