/-
Flags of a gluing of tetrahedra, their cells and the barycentric subdivision in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.PartiallyIdeal
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Barycentric
import Canon.Published2.GluingFlag.Subdivision
import Canon.Published2.GluingOrientation

/-!
# Flags and the barycentric subdivision of a gluing

`Canon.TetrahedralGluing` carries its flags, their moves, the cells of flags and the barycentric
subdivision.  For the official gluing with the same tetrahedra, face pairing and truncated corners
these are the official flags, involutions, cells and subdivision, and the signs of the tetrahedra
that orient the gluing are the same.  Every official gluing of truncated tetrahedra arises in this
way.

## Main results

* `Published2.Links.GluedTriangulation.flag_eq`, `Published2.Links.GluedTriangulation.move_eq`: the
  flags and their moves.
* `Published2.Links.GluedTriangulation.cellEquiv`: the cells.
* `Published2.Links.GluedTriangulation.truncatedGluing_barycentric`: the subdivision.
* `Published2.Links.GluedTriangulation.isSigned_iff`: the orientations.
-/

namespace Published2.Links.GluedTriangulation

open Published2.GluingFlag (adjacent)

variable (G : Canon.TetrahedralGluing)

/-- **Flags agree**: a flag of a gluing is an official flag of its tetrahedra. -/
theorem flag_eq : G.Flag = GluingFlag.Flag G.Tetrahedron := rfl

/-- **Moves agree**: the move with the number `j` is the official involution with this number. -/
theorem move_eq (j : Fin 4) : G.move j = adjacent (pairing G) j := rfl

/-- **Cells agree**: the flags up to the moves with numbers in `J` are the official orbits of the
flags under the involutions with numbers in `J`. -/
def cellEquiv (J : Finset (Fin 4)) : G.Cell J ≃ GluingFlag.Cell (pairing G) (J : Set (Fin 4)) where
  toFun := Canon.TetrahedralGluing.Cell.lift (GluingFlag.Cell.mk (pairing G) J) fun _ hj x =>
    GluingFlag.Cell.mk_adjacent hj x
  invFun := Quotient.lift (G.cell J) fun _ _ h =>
    GluingFlag.eq_of_mk_eq (g := pairing G) (J := J) (f := G.cell J)
      (fun _ hj x => G.cell_move hj x) (Quotient.sound h)
  left_inv c := by induction c using Quot.ind with | mk x => rfl
  right_inv c := by induction c using Quotient.ind with | _ x => rfl

/-- The bijection takes the cell of a flag to the official cell of the flag. -/
theorem cellEquiv_cell (J : Finset (Fin 4)) (x : G.Flag) :
    cellEquiv G J (G.cell J x) = GluingFlag.Cell.mk (pairing G) J x := rfl

/-- **Barycentric subdivisions agree**, with their ideal vertices. -/
theorem truncatedGluing_barycentric :
    truncatedGluing G.barycentric = GluingFlag.truncatedSubdivision (truncatedGluing G) := rfl

/-- **Orientations agree**: signs of the tetrahedra induce opposite orientations on glued faces
exactly when they orient the official gluing. -/
theorem isSigned_iff (σ : G.Tetrahedron → ℤˣ) :
    G.IsSigned σ ↔ GluingOrientation.IsOrientation (pairing G) σ :=
  forall_congr' fun f => by rw [neg_mul, mul_comm]

end Published2.Links.GluedTriangulation
