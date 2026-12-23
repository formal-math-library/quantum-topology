import Canon.JonesRep.PathModel
import Canon.Lemmas.JonesRep.PathModel
import Canon.Lemmas.Braid.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic

/-!
# The sectors of the path model as representations of the braid group

The braid matrices of the path model on the walks to a fixed vertex satisfy the relations of
the braid group and are unitary, so they define a homomorphism `JonesRep.sectorHom` from the
braid group to the unitary matrices indexed by these walks, and a representation
`JonesRep.sectorRep` on the functions on these walks, a sector of the path model.
-/

namespace JonesRep

open Braid

variable {r n ℓ : ℕ}

/-- The braid matrices of the path model on the walks from `1` to `ℓ` as a homomorphism from
the braid group to the group of unitary matrices indexed by these walks: the Artin generator
`σ i` goes to `braidMatrix r n ℓ i`. -/
noncomputable def sectorHom (r n ℓ : ℕ) :
    BraidGroup n →* Matrix.unitaryGroup (Path r n ℓ) ℂ :=
  BraidGroup.lift
    (fun i => (⟨braidMatrix r n ℓ i, braidMatrix_mem_unitaryGroup i⟩ :
      Matrix.unitaryGroup (Path r n ℓ) ℂ))
    (fun _ _ h => Subtype.ext (braidMatrix_comm_of_add_two_le h))
    (fun _ _ h => Subtype.ext (braidMatrix_braid h.symm))

/-- The action of the braid group `B_n` on the complex functions on the walks of `n` steps from
`1` to `ℓ`, a sector of the path model: the Artin generator `σ i` acts by multiplication of
column vectors by the matrix `braidMatrix r n ℓ i`. -/
noncomputable def sectorRep (r n ℓ : ℕ) :
    Representation ℂ (BraidGroup n) (Path r n ℓ → ℂ) where
  toFun b := Matrix.toLin' (sectorHom r n ℓ b : Matrix (Path r n ℓ) (Path r n ℓ) ℂ)
  map_one' := by
    rw [map_one, Matrix.UnitaryGroup.one_val, Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    rw [map_mul, Matrix.UnitaryGroup.mul_val, Matrix.toLin'_mul]
    rfl

/-- The unitary matrix of an Artin generator is the braid matrix. -/
@[simp]
theorem sectorHom_σ (i : Fin (n - 1)) :
    (sectorHom r n ℓ (BraidGroup.σ i) : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) =
      braidMatrix r n ℓ i := by
  unfold sectorHom
  rw [BraidGroup.lift_σ]

/-- The operator of a braid on a sector is multiplication by its unitary matrix. -/
theorem sectorRep_apply (b : BraidGroup n) :
    sectorRep r n ℓ b =
      Matrix.toLin' (sectorHom r n ℓ b : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) :=
  rfl

/-- An Artin generator acts on a sector by the braid matrix. -/
@[simp]
theorem sectorRep_σ (i : Fin (n - 1)) :
    sectorRep r n ℓ (BraidGroup.σ i) = Matrix.toLin' (braidMatrix r n ℓ i) := by
  rw [sectorRep_apply, sectorHom_σ]

end JonesRep
