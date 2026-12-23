import Canon.CobordismLurie.LabelledSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Elements

/-!
# Labelled simplices as simplices of a nerve

## Main results

* `CobordismLurie.LabelledSimplex.isEquivalence_toElements`: the category of simplices with labelled
  vertices is the category of simplices of the nerve of the indiscrete category on the labels.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace CobordismLurie.LabelledSimplex

variable {O : Type u}

/-- A labelled simplex as a simplex of the nerve of the indiscrete category on the labels. -/
def toElements : LabelledSimplex O ⥤ (nerve (Codiscrete O)).Elementsᵒᵖ where
  obj s := op ⟨op ⦋s.len⦌, Codiscrete.functor s.vert⟩
  map f := Quiver.Hom.op ⟨f.1.op, nerve.ext_of_isThin <| funext fun i =>
    congrArg Codiscrete.mk (f.2 i)⟩

/-- **Labelled simplices.**  The simplices with vertices labelled in `O` and the maps of simplices
that respect the labels are the category of simplices of the nerve of the indiscrete category on
`O`. -/
theorem isEquivalence_toElements :
    (toElements : LabelledSimplex O ⥤ (nerve (Codiscrete O)).Elementsᵒᵖ).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg (fun f => f.unop.1.unop) h)⟩
  full := ⟨fun f => ⟨⟨f.unop.1.unop, fun i =>
    congrArg Codiscrete.as (congrArg (fun F => F.obj i) f.unop.2)⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.unop.1.unop.len, fun i => (X.unop.2.obj i).as⟩, ⟨eqToIso rfl⟩⟩⟩

end CobordismLurie.LabelledSimplex
