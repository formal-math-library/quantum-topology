import Canon.LanglandsStatement.GlobalNode
import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples

/-!
# A scalar that acts on the module

## Main definitions

* `LanglandsStatement.HeckeExamples.scalarStep`: the operation by which one scalar acts.
* `LanglandsStatement.HeckeExamples.toScalar`: its map to the scalar by itself.
-/

noncomputable section

namespace LanglandsStatement.HeckeExamples

universe w

open CategoryTheory InfinityCat HeckeActionOperad

/-- A scalar acts on the module. -/
def scalarAction : obj.{w} 0 true 1 0 ⟶ obj 0 true 0 0 where
  points := forget 0 true true
  scalars := allAct.{w} 1
  act a := Fin.elim0 a
  index_of_act a := Fin.elim0 a
  cluster_of_act a := Fin.elim0 a
  label := id
  before a := Fin.elim0 a
  acting_of_before a := Fin.elim0 a
  before_irrefl a := Fin.elim0 a
  before_trans a := Fin.elim0 a
  before_total a := Fin.elim0 a

/-- The operation by which one scalar acts on the module. -/
abbrev scalarStep : ModuleOperation.{w} :=
  ⟨_, _, scalarAction⟩

/-- The scalar by itself. -/
abbrev scalar : ScalarOperation.{w} :=
  ⟨obj 0 true 1 0, obj 0 true 1 0, 𝟙 _, (0 : Fin 1)⟩

/-- The scalar is what acts. -/
def toScalar : scalarStep.{w}.toOperationObj ⟶ scalar.whole :=
  ⟨𝟙 _, scalarAction, (Category.id_comp _).trans (Category.id_comp _), rfl⟩

end LanglandsStatement.HeckeExamples

end
