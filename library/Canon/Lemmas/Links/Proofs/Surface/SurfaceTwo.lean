import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.QuantumRep.RightAngledHexagon

/-!
# The surface group of genus two in two alphabets

The surface group of genus two has the generators `a₁, b₁, a₂, b₂`, which are written as pairs, or
as a sum of two alphabets of two letters. The two presented groups are isomorphic.

## Main results

* `Published.Links.SurfaceTwo.equiv`: the isomorphism.
* `Published.Links.SurfaceTwo.equiv_generators`: it respects the standard generators.
-/

open QuantumRep.SUn.Hexagon

namespace Published.Links.SurfaceTwo

/-- The letter `(i, 0)` is the `i`-th letter `a`, the letter `(i, 1)` the `i`-th letter `b`. -/
def letterEquiv : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
  (Equiv.prodComm _ _).trans
    ((finTwoEquiv.prodCongr (Equiv.refl _)).trans (Equiv.boolProdEquivSum _))

/-- The relators agree. -/
theorem freeGroupCongr_letterEquiv :
    FreeGroup.freeGroupCongr letterEquiv (FreeGroup.mk (FlatConnection.surfaceWord 2)) =
      SurfaceGroup.relator 2 := rfl

/-- The group `QuantumRep.SUn.Hexagon.SurfaceTwo` is isomorphic to the group `SurfaceGroup 2`. -/
def equiv : SurfaceTwo ≃* SurfaceGroup 2 :=
  (PresentedGroup.equivPresentedGroup _ letterEquiv).trans <|
    QuotientGroup.quotientMulEquivOfEq <| by
      rw [Set.image_singleton, freeGroupCongr_letterEquiv]

/-- The isomorphism of `QuantumRep.SUn.Hexagon.SurfaceTwo` with `SurfaceGroup 2` carries the
standard generators `a₁, b₁, a₂, b₂` to the standard generators. -/
theorem equiv_generators :
    equiv a₁ = PresentedGroup.of (.inl 0) ∧ equiv b₁ = PresentedGroup.of (.inr 0) ∧
      equiv a₂ = PresentedGroup.of (.inl 1) ∧ equiv b₂ = PresentedGroup.of (.inr 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Published.Links.SurfaceTwo
