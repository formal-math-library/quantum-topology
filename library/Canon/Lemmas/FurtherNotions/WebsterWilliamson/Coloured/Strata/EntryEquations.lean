import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedStack

/-!
# Entries of matrices as equations

The entries of the matrices of a web in a union of blocks are the equations of a closed substack.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations.comap φ E`: the inverse image of equations.
* `WebsterWilliamson.Web.entryEquations hE k`: the entries in a union of blocks.
-/

noncomputable section

namespace WebsterWilliamson

/-- The inverse image of equations. -/
def QuotientStack.Equations.comap {k : Type} [CommRing k] {S T : QuotientStack k} (φ : Map S T)
    (E : Equations T) : Equations S where
  ideal x := E.ideal (φ.onPoints x)
  map_ideal f x := (E.map_ideal f _).trans (congrArg E.ideal (φ.onPoints_mapPoint f x).symm)
  ideal_smul_le g x := (congrArg E.ideal (φ.onPoints_smul g x)).trans_le (E.ideal_smul_le _ _)

/-- The entries of the matrices of a web in a union of blocks. -/
def Web.entryEquations {N : ℕ} {W : Web N} {E : W.Vertex → Set (Fin N × Fin N)}
    (hE : W.IsBlockUnion E) (k : Type) [CommRing k] : QuotientStack.Equations (W.stack k) where
  ideal x := entryIdeal E x
  map_ideal f x := map_entryIdeal f x
  ideal_smul_le g x := entryIdeal_smul_le hE g x

end WebsterWilliamson
