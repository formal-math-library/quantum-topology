import Canon.Lemmas.JonesRep.Rep
import Canon.Published.JonesRep.Sectors

/-!
# The Jones representation on one sector of the path model

The braid group `B_n` acts on the walks of `n` steps from the vertex `1` to the vertex `ℓ` by
unitary matrices, `Published.JonesRep.sector r n ℓ`. The homomorphism `JonesRep.sectorHom r n ℓ` is
the same one, and in the representation `JonesRep.sectorRep r n ℓ` on the functions on these walks a
braid acts by its unitary matrix.

## Main results

* `Published.Links.JonesSector.sectorHom_eq`: the two homomorphisms are equal.
* `Published.Links.JonesSector.sectorRep_eq`: the representation on functions is given by the
  unitary matrices, which it determines.
-/

namespace Published.Links.JonesSector

variable (r n ℓ : ℕ)

/-- **The homomorphisms to the unitary group agree.** `JonesRep.sectorHom` is
`Published.JonesRep.sector`, for every `r`, every number `n` of strands and every end `ℓ`. -/
theorem sectorHom_eq : _root_.JonesRep.sectorHom r n ℓ = JonesRep.sector r n ℓ :=
  rfl

/-- **The representations on functions agree.** In the representation `JonesRep.sectorRep` a braid
acts on the functions on the walks from `1` to `ℓ` by its matrix in `Published.JonesRep.sector`. -/
theorem sectorRep_eq (b : Braid.BraidGroup n) (f : _root_.JonesRep.Path r n ℓ → ℂ) :
    _root_.JonesRep.sectorRep r n ℓ b f =
      (JonesRep.sector r n ℓ b : Matrix _ _ ℂ).mulVec f :=
  rfl

/-- The matrix of a braid in the basis of the indicator functions of the walks is its matrix in
`Published.JonesRep.sector`, so `JonesRep.sectorRep` determines it. -/
theorem toMatrix_sectorRep (b : Braid.BraidGroup n) :
    LinearMap.toMatrix' (_root_.JonesRep.sectorRep r n ℓ b) =
      (JonesRep.sector r n ℓ b : Matrix _ _ ℂ) :=
  LinearMap.toMatrix'_toLin' _

end Published.Links.JonesSector
