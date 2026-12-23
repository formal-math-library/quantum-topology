/-
The switch and the associators of whiskers: exactly one map is each of them.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeExist
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeUnique

/-!
# The switch and the associators are determined

The switch and the associators of whiskers are defined by properties.  Exactly one map has them.

## Main results

* `FurtherTheory.ConformalNets.existsUnique_isSwitchMap`: the switch.
* `FurtherTheory.ConformalNets.existsUnique_isRightWhiskerAssociatorMap`,
  `FurtherTheory.ConformalNets.existsUnique_isLeftWhiskerAssociatorMap`,
  `FurtherTheory.ConformalNets.existsUnique_isMiddleWhiskerAssociatorMap`: the associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : FieldTheoryResults.ConformalNets.Operations} (Ω : VacuumFusion O) {A B C N : FiniteNet}

/-- **There is exactly one switch.** -/
theorem existsUnique_isSwitchMap {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
    (K : DefectSector E E') : ∃! f, IsSwitchMap O H K f :=
  let ⟨e, he⟩ := exists_isSwitchMap H K
  ⟨e.hom, he, fun _ hf => hf.unique he⟩

/-- **There is exactly one associator of two right whiskers.** -/
theorem existsUnique_isRightWhiskerAssociatorMap {D D' : Defect A B} (H : DefectSector D D')
    (E : Defect B C) (G : Defect C N) : ∃! f, IsRightWhiskerAssociatorMap O Ω H E G f :=
  let ⟨e, he⟩ := exists_isRightWhiskerAssociatorMap Ω H E G
  ⟨e.hom, he, fun _ hf => hf.unique he⟩

/-- **There is exactly one associator of two left whiskers.** -/
theorem existsUnique_isLeftWhiskerAssociatorMap (D : Defect A B) (E : Defect B C)
    {G G' : Defect C N} (K : DefectSector G G') :
    ∃! f, IsLeftWhiskerAssociatorMap O Ω D E K f :=
  let ⟨e, he⟩ := exists_isLeftWhiskerAssociatorMap Ω D E K
  ⟨e.hom, he, fun _ hf => hf.unique he⟩

/-- **There is exactly one associator of a left and a right whisker.** -/
theorem existsUnique_isMiddleWhiskerAssociatorMap (D : Defect A B) {E E' : Defect B C}
    (K : DefectSector E E') (G : Defect C N) : ∃! f, IsMiddleWhiskerAssociatorMap O D K G f :=
  have h := isMiddleWhiskerAssociatorMap_whiskerAssociator D K G
  ⟨_, h, fun _ hf => hf.unique h⟩

end FurtherTheory.ConformalNets

end
