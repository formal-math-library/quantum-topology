import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionSpace
import Canon.LanglandsStatement.GlobalNode
import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap

/-!
# The insertion of a colour before the Hecke map

The Hecke map and the projection differ by dropping the colour.

## Main definitions and results

* `LanglandsTheory.unitInsertion`: the stages, with `LanglandsTheory.unitSingle`.
* `LanglandsTheory.actingInputs_toForget`: no colour acts along the map that drops the colour.
* `LanglandsTheory.false_of_hom_colour`: no part with a colour as output lies under an operation
  with the module as output.
* `LanglandsTheory.label_toForget`: both maps move labels equally.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

open InsertionStage

/-- The colour. -/
abbrev onlyColour (n : ℕ) : Fin (heckeObject.{w} n).points.index.card :=
  ⟨0, Nat.one_pos⟩

/-- The position of the colour. -/
abbrev colourPosition (n : ℕ) : Fin (heckeObject.{w} n).positions :=
  Fin.castAdd _ (onlyColour.{w} n)

theorem positionsMap_projection_colour (n : ℕ) :
    positionsMap (projectionMap.{w} n) (colourPosition.{w} n) = none := by
  simp only [positionsMap, colourPosition]
  rfl

theorem positionsMap_hecke_colour (n : ℕ) :
    positionsMap (heckeMap.{w} n) (colourPosition.{w} n) =
      some (ModuleOperation.modulePosition (moduleObject.{w} (n + 1))) := by
  simp only [positionsMap, colourPosition]
  rfl

open Classical in
/-- The Hecke map and the projection as a map and one that drops a position. -/
def unitInsertion (n : ℕ) : InsertionData HeckeActionOperad.toFinPtd.{w} where
  source := heckeObject n
  target := moduleObject (n + 1)
  action := heckeMap n
  forget := projectionMap n
  drop a := if a = colourPosition n then none else some a
  drop_some {a b} h := by
    split_ifs at h with ha
    exact (Option.some_injective _ h).symm
  map_forget a := by
    change positionsMap (projectionMap n) a = _
    induction a using Fin.addCases with
    | left a =>
      obtain rfl : a = onlyColour n := Subsingleton.elim (α := Fin 1) _ _
      refine (positionsMap_projection_colour n).trans (Eq.symm ?_)
      simp only [colourPosition]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    | right i =>
      have hne : Fin.natAdd _ i ≠ colourPosition.{w} n := fun h => by
        have := congrArg Fin.val h
        simp at this
        exact absurd this.1 Nat.one_ne_zero
      refine Eq.trans ?_ (congrArg (fun o => Option.bind o _) (if_neg hne)).symm
      change _ = positionsMap (heckeMap n) _
      simp only [positionsMap, Fin.addCases_right]
      rfl

variable (n : ℕ)

/-- One colour is inserted. -/
def unitSingle : (unitInsertion.{w} n).SingleInsertion where
  inserted := colourPosition.{w} n
  drop_inserted := if_pos rfl
  eq_inserted c h := by
    by_contra hc
    exact Option.some_ne_none c ((if_neg hc).symm.trans h)
  output := ModuleOperation.modulePosition (moduleObject.{w} (n + 1))
  eq_output r := Subsingleton.elim (α := Fin 1) _ _
  map_inserted := positionsMap_hecke_colour.{w} n

/-- Along the stages that avoid the insertion no colour acts when the colour is dropped. -/
theorem actingInputs_toForget {x y : InsertionStage.{w}} (f : x ⟶ y)
    (a : Fin ((unitInsertion.{w} n).baseObj x).points.index.card) :
    ¬ (((unitInsertion.{w} n).toForget.map f).act a).isSome := by
  rcases x with _ | _ <;> rcases y with _ | _
  all_goals first
    | exact Bool.false_ne_true
    | (rename_i b; exact absurd f.down (by cases b <;> simp [rank]))

/-- Both maps move labels equally. -/
theorem label_toForget {x y : InsertionStage.{w}} (f : x ⟶ y) :
    HeckeActionOperad.Hom.label ((unitInsertion.{w} n).toForget.map f) =
      HeckeActionOperad.Hom.label ((unitInsertion.{w} n).toBase.map f) := by
  rcases x with _ | _ <;> rcases y with _ | _
  all_goals rfl

/-- Along maps that drop the colour only the module goes to the module, so no part with a colour
as output lies under an operation with the module as output. -/
theorem false_of_hom_colour {a b : (unitInsertion.{w} n).AvoidsInsertion.FullSubcategory}
    (f : a ⟶ b)
    (ha : (a.obj.root : Fin ((unitInsertion.{w} n).baseObj a.obj.tgt).positions) =
      ModuleOperation.modulePosition _)
    (hb : (b.obj.root : Fin ((unitInsertion.{w} n).baseObj b.obj.tgt).positions) ≠
      ModuleOperation.modulePosition _) : False := by
  obtain ⟨-, ⟨hpost⟩, -, hroot⟩ := f.hom
  obtain ⟨⟨sa, ta, ma, ra⟩, _, hta⟩ := a
  obtain ⟨⟨sb, tb, mb, rb⟩, _, htb⟩ := b
  rcases ta with ⟨_ | _⟩ | _ <;> rcases tb with ⟨_ | _⟩ | _
  all_goals first
    | exact absurd rfl hta
    | exact absurd rfl htb
    | (simp [rank] at hpost; done)
    | exact absurd ((Option.some_injective _ hroot).trans ha) hb
    | skip
  have key : ∀ r : Fin (heckeObject.{w} n).positions,
      r ≠ ModuleOperation.modulePosition _ → r = colourPosition.{w} n := fun r hr => by
    induction r using Fin.addCases with
    | left i => exact congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) i _)
    | right i => exact absurd (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) i _)) hr
  have h := (congrArg (positionsMap (projectionMap n)) (key _ hb)).trans
    (positionsMap_projection_colour n)
  exact Option.some_ne_none _ (hroot.symm.trans h)

end LanglandsTheory

end
