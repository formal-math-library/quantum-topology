/-
The cells of the Drinfeld centre of a monoidal bicategory are those of a braided monoidal one.
-/
import Canon.Lemmas.Supplements.FreeLinear.Laws

/-!
# The cells of the Drinfeld centre

The tensor product of two objects of the Drinfeld centre of a monoidal bicategory has a composite
half-braiding, whose monoidality cells are pasted from those of the factors.  With explicit cells
the associators and the braidings of the monoidal bicategory are 1-morphisms of the centre.

## Main results

* `HigherFusion.TwoHalfBraiding.cocycle_tensorMonoidality`: composite half-braidings are coherent.
* `HigherFusion.TwoHalfBraiding.isHom_associatorCell`: associators are 1-morphisms of the centre.
* `HigherFusion.TwoHalfBraiding.isHom_braidingCell`: braidings are 1-morphisms of the centre.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.TwoHalfBraiding

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {a b c : M}
  (h : TwoHalfBraiding C a) (k : TwoHalfBraiding C b) (l : TwoHalfBraiding C c)

/-- **Composite half-braidings are half-braidings**: with the monoidality cells
`tensorMonoidality` the composite half-braiding of `a ⊗ b` is coherent at three objects. -/
theorem cocycle_tensorMonoidality (x y z : M) :
    cocycleA C.pentagonator (tensorFamilySquares h.squares k.squares)
        (tensorMonoidality C.pentagonator h.monoidality k.monoidality) x y z =
      cocycleB C.pentagonator
        (tensorMonoidality C.pentagonator h.monoidality k.monoidality) x y z :=
  (Supplements.centreLaws C).cocycle h k x y z

/-- **Associators are 1-morphisms of the Drinfeld centre** with the cells `associatorCell`: these
are natural, and monoidal for the composite half-braidings. -/
theorem isHom_associatorCell :
    CellNatural (tensorFamilySquares (tensorFamilySquares h.squares k.squares) l.squares)
        (tensorFamilySquares h.squares (tensorFamilySquares k.squares l.squares))
        (associatorCell C.pentagonator h.app k.app l.app) ∧
      CellMonoidal
        (tensorMonoidality C.pentagonator
          (tensorMonoidality C.pentagonator h.monoidality k.monoidality) l.monoidality)
        (tensorMonoidality C.pentagonator h.monoidality
          (tensorMonoidality C.pentagonator k.monoidality l.monoidality))
        (associatorCell C.pentagonator h.app k.app l.app) :=
  ⟨associatorCell_cellNatural C.pentagonator _ _ _, (Supplements.centreLaws C).associator h k l⟩

/-- **Braidings are 1-morphisms of the Drinfeld centre** with the cells `braidingCell`: these are
natural, and monoidal for the composite half-braidings. -/
theorem isHom_braidingCell :
    CellNatural (tensorFamilySquares h.squares k.squares) (tensorFamilySquares k.squares h.squares)
        (braidingCell h.squares h.monoidality k.app) ∧
      CellMonoidal (tensorMonoidality C.pentagonator h.monoidality k.monoidality)
        (tensorMonoidality C.pentagonator k.monoidality h.monoidality)
        (braidingCell h.squares h.monoidality k.app) :=
  ⟨braidingCell_cellNatural h k.squares, (Supplements.centreLaws C).braiding h k⟩

end HigherFusion.TwoHalfBraiding
