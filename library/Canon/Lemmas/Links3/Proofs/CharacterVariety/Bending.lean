import Canon.Lemmas.Links2.Proofs.CharacterVariety.Bending
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Bending

/-!
# Bending along the diagonal torus

The proofs bend a representation in `SL(2, ℂ)` with the diagonal matrices, and ask besides that only
the elements of the intersection of the two subgroups go to matrices with a zero off the diagonal.
These data are the official `Published2.BendingData` of this kind.

## Main results

* `Bending.existsUnique_bendingData`: the data of the proofs are bending data for an amalgamated
  free product.
* `Bending.existsUnique_bending`: the converse.
-/

open Published2
open scoped MatrixGroups

namespace Published3.Links.Bending

variable {G : Type*} [Group G]

/-- The data of the proofs, written with the diagonal matrices of the library. -/
def equiv : Canon.CharacterVariety.CharacterRigidity.Bending G ≃
    Port.CharacterVariety.CharacterRigidity.Bending G where
  toFun B := ⟨B.side, B.sup_eq_top, B.fam, B.fam_fixed, B.fam_bent, B.nondegenerate⟩
  invFun B := ⟨B.side, B.sup_eq_top, B.fam, B.fam_fixed, B.fam_bent, B.nondegenerate⟩

/-- For two proper subgroups and every number `z`, the data of the proofs are official bending data
for exactly one amalgamated free product: the family of representations arises from its member at
`1` by bending with the diagonal matrices of the numbers `exp (t z)`. -/
theorem existsUnique_bendingData (B : Canon.CharacterVariety.CharacterRigidity.Bending G)
    (hB : ∀ i, B.side i ≠ ⊤) (z : ℂ) :
    ∃! D : BendingData G SL(2, ℂ), (∃ h, D.splitting = .amalgam B.side hB h) ∧
      D.param = diagonalSubgroup z ∧
        ∀ (t : ℝ) (u : ℂˣ), (u : ℂ) = Complex.exp (t * z) → D.bend t = B.fam u :=
  Published2.Links.CharacterVariety.existsUnique_bendingData (equiv B) hB z

/-- Conversely, official bending data of this kind are data of the proofs if, in the representation
that is bent, only the elements of the amalgamated subgroup have triangular matrices. -/
theorem existsUnique_bending (D : BendingData G SL(2, ℂ)) {K : Bool → Subgroup G} {hK h'}
    (hS : D.splitting = .amalgam K hK h') {z : ℂ} (hz : z ≠ 0) (hD : D.param = diagonalSubgroup z)
    (h : ∀ i, ∀ g ∈ K i, (D.rep g).1 0 1 = 0 ∨ (D.rep g).1 1 0 = 0 → g ∈ D.splitting.edge) :
    ∃! B : Canon.CharacterVariety.CharacterRigidity.Bending G, B.side = K ∧
      ∀ (t : ℝ) (u : ℂˣ), (u : ℂ) = Complex.exp (t * z) → D.bend t = B.fam u :=
  equiv.existsUnique_congr_left.2 <|
    Published2.Links.CharacterVariety.existsUnique_bending D hS hz hD h

end Published3.Links.Bending
