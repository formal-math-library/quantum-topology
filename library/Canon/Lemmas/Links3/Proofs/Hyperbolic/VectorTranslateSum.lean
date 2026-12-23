/-
The sum of the translates of a vector field of the half-space as a sum in a representation.
-/
import Canon.Published3.Algebra.TranslateSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.Translates

/-!
# Sums of translates of vector fields on hyperbolic 3-space

A homomorphism from a group of isometries to `SL(2, ℂ)` makes `ℂ²` a representation of the group.
The sum of the translates of a vector field, written in the coordinates of the half-space, is the
sum of the translates of this function with values in that representation.
-/

open Hyperbolic Matrix
open scoped MatrixGroups

namespace Published3.Links.VectorTranslateSum

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The representation on `ℂ²` of a group with a homomorphism to `SL(2, ℂ)`. -/
def standard {G : Type*} [Group G] (L : G →* SL(2, ℂ)) : Representation ℂ G (Fin 2 → ℂ) where
  toFun γ := (L γ : Matrix (Fin 2) (Fin 2) ℂ).mulVecLin
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' γ δ := by simp [Matrix.mulVecLin_mul, Module.End.mul_eq_comp]

/-- At every point of the half-space the sum of the translates of a vector field in coordinates is
the sum of the translates of the field, as a function on hyperbolic 3-space with values in `ℂ²`. -/
theorem vectorTranslateSum_eq (L : Γ →* SL(2, ℂ)) (m : ℂ × ℝ → Fin 2 → ℂ) (p : UpperHalfSpace) :
    VolumeConjecture.Expansion.vectorTranslateSum L m (UpperHalfSpace.coords p) =
      translateSum (standard L) (fun q => m (UpperHalfSpace.coords q)) p :=
  VolumeConjecture.Expansion.vectorTranslateSum_coords L m p

end Published3.Links.VectorTranslateSum
