import Canon.Lemmas.LanglandsTheory.Family.KeptPositions
import Canon.Lemmas.LanglandsTheory.Family.RetractedPosition
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Operations
import Canon.LanglandsStatement.GlobalNode
import Canon.LanglandsStatement.HeckeActionOperad.AlgebraPart

/-!
# Operators that forget the colours

An operator from a tuple without scalars to a module alone in which no colour acts sends the
module to the module and every colour nowhere.  So each of its parts has one position at its level,
and the positions of its source are the colours and the module, onto which the end retracts.

See more: Gaitsgory's outline of geometric Langlands for GL(2), section 4.

## Main results

* `LanglandsTheory.card_leaves_forgetting`: every part has one position at its level.
* `LanglandsTheory.bijective_keptPosition_forgetting`: the positions of the source.
* `LanglandsTheory.startRoot_forgetting`: the end retracts onto the module.
* `LanglandsTheory.act_forgetFirst_comp_forgetHecke`, `LanglandsTheory.bijective_label_forgetHecke`
  and their companions: the operations that forget colours are of this kind.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsSpectral (lowerPart)

noncomputable section

namespace LanglandsTheory

variable {Y : HeckeActionOperad.{w}} {t : ℕ} (f : Y ⟶ moduleObject t)

/-- A module alone has one position. -/
theorem subsingleton_positions_moduleObject (r r' : Fin (moduleObject.{w} t).positions) :
    r = r' := by
  have h : ∀ r r' : Fin (0 + (0 + 1)), r = r' := fun r r' => Fin.ext (by omega)
  exact h r r'

variable (hY : Y.scalars.card = 0)

include hY in
/-- A position of a tuple without scalars is a colour or the module. -/
theorem eq_colour_or_modulePosition (p : Fin Y.positions) :
    (∃ a : Fin Y.points.index.card, p = Fin.castAdd _ a) ∨
      p = ModuleOperation.modulePosition Y := by
  induction p using Fin.addCases with
  | left a => exact Or.inl ⟨a, rfl⟩
  | right i =>
    refine Or.inr (congrArg (Fin.natAdd _) ?_)
    induction i using Fin.lastCases with
    | last => rfl
    | cast b => exact (Fin.cast hY b).elim0

variable (hact : ∀ a, f.act a = none)

include hY hact in
/-- Only the module goes to the module. -/
theorem positionsMap_forgetting_iff (p : Fin Y.positions) (q : Fin (moduleObject.{w} t).positions) :
    positionsMap f p = some q ↔ p = ModuleOperation.modulePosition Y := by
  refine ⟨fun h => ?_, fun h => h ▸ (ModuleOperation.positionsMap_modulePosition f).trans
    (congrArg some (subsingleton_positions_moduleObject _ q))⟩
  obtain ⟨a, rfl⟩ | h' := eq_colour_or_modulePosition hY p
  · rw [positionsMap, Fin.addCases_left, if_neg (fun h' => Bool.false_ne_true
      ((congrArg Option.isSome (hact a)).symm.trans h')), Option.map_eq_some_iff] at h
    exact h.choose.elim0
  · exact h'

include hY hact in
/-- **Every part of a forgetting operator has one position at its level.** -/
theorem card_leaves_forgetting (x : SubOperation toFinPtd.{w} (ComposableArrows.mk₁ f)) :
    x.leaves.card = 1 := by
  obtain ⟨a, l, b, ha, hl, r⟩ := x
  have hid : ∀ (X : HeckeActionOperad.{w}) (p q : Fin X.positions),
      positionsMap (𝟙 X) p = some q ↔ p = q := fun X p q => by
    rw [positionsMap_id, Option.some_inj]
  fin_cases l <;> fin_cases b
  · exact Finset.card_eq_one.2 ⟨r, Finset.ext fun p => SubOperation.mem_leaves.trans
      ((hid Y p r).trans Finset.mem_singleton.symm)⟩
  · exact Finset.card_eq_one.2 ⟨ModuleOperation.modulePosition Y, Finset.ext fun p =>
      SubOperation.mem_leaves.trans
        ((positionsMap_forgetting_iff f hY hact p r).trans Finset.mem_singleton.symm)⟩
  · exact absurd hl (by decide)
  · exact Finset.card_eq_one.2 ⟨r, Finset.ext fun p => SubOperation.mem_leaves.trans
      ((hid _ p r).trans Finset.mem_singleton.symm)⟩

include hY in
/-- **The positions of the source are the colours and the module.** -/
theorem bijective_keptPosition_forgetting :
    Function.Bijective (Sum.elim
      (keptPosition algebraEmbedding.{w} (levelTuple (ComposableArrows.mk₁ f) 0))
      fun _ : PUnit.{1} => ModuleOperation.modulePosition Y) := by
  have h : Function.Bijective (Sum.elim (algebraEmbedding.{w}.toFun Y)
      fun _ : PUnit.{1} => ModuleOperation.modulePosition Y) := by
    have hne : ∀ b, algebraEmbedding.{w}.toFun Y b ≠ ModuleOperation.modulePosition Y :=
      fun b h => Nat.ne_of_lt (Nat.lt_add_right Y.scalars.card b.2) (congrArg Fin.val h)
    refine ⟨?_, fun p => ?_⟩
    · rintro (a | ⟨⟩) (a' | ⟨⟩) h
      · exact congrArg Sum.inl ((algebraEmbedding.{w}.strictMono Y).injective h)
      · exact absurd h (hne a)
      · exact absurd h.symm (hne a')
      · rfl
    · obtain ⟨a, rfl⟩ | rfl := eq_colour_or_modulePosition hY p
      exacts [⟨.inl a, rfl⟩, ⟨.inr ⟨⟩, rfl⟩]
  exact h

/-- The end of the operator has one position. -/
theorem eq_modulePosition_forgetting
    (r : Fin (toFinPtd.{w}.obj ((levelTuple (ComposableArrows.mk₁ f) 1).obj 0)).card) :
    r = ModuleOperation.modulePosition (moduleObject.{w} t) :=
  subsingleton_positions_moduleObject.{w} (t := t) r _

/-- **The end retracts onto the module of the start.** -/
theorem startRoot_forgetting
    (hleaf : ∀ x : SubOperation toFinPtd.{w} (ComposableArrows.mk₁ f), x.leaves.card = 1) :
    startRoot hleaf (levelPart (σ := ComposableArrows.mk₁ f) 1
        (ModuleOperation.modulePosition (moduleObject.{w} t))) =
      ModuleOperation.modulePosition Y :=
  (eq_startRoot hleaf (x := levelPart (σ := ComposableArrows.mk₁ f) 1
    (ModuleOperation.modulePosition (moduleObject.{w} t)))
    (ModuleOperation.positionsMap_modulePosition f)).symm

/-- The operation of the part at the end has the module as output. -/
theorem root_levelPart_forgetting
    (r : Fin (toFinPtd.{w}.obj ((levelTuple (ComposableArrows.mk₁ f) 1).obj 0)).card) :
    ((SubOperation.toOperation (ComposableArrows.mk₁ f)).obj (levelPart 1 r)).root =
      ModuleOperation.modulePosition
        ((SubOperation.toOperation (ComposableArrows.mk₁ f)).obj (levelPart 1 r)).tgt :=
  eq_modulePosition_forgetting f r

/-- So does that of the part lowered from it. -/
theorem root_lowerPart_forgetting
    (r : Fin (toFinPtd.{w}.obj ((levelTuple (ComposableArrows.mk₁ f) 1).obj 0)).card) :
    ((SubOperation.toOperation (ComposableArrows.mk₁ f)).obj
        (lowerPart const_zero_le (levelPart 1 r))).root =
      ModuleOperation.modulePosition ((SubOperation.toOperation (ComposableArrows.mk₁ f)).obj
        (lowerPart const_zero_le (levelPart 1 r))).tgt :=
  eq_modulePosition_forgetting f r

section Instances

variable (n m : ℕ)

/-- No colour acts when the colour beside the module without labels is forgotten. -/
theorem act_forgetHecke (a) : (forgetHecke.{w} n).act a = none :=
  rfl

/-- No colour acts when the colour beside a module with labels is forgotten. -/
theorem act_forgetLater (a) : (forgetLater.{w} n m).act a = none :=
  rfl

/-- No colour acts when both colours are forgotten. -/
theorem act_forgetFirst_comp_forgetHecke (a : Fin 2) :
    (forgetFirst.{w} 0 n ≫ forgetHecke n).act a = none := by
  match a with
  | 0 => exact (compAct_of_none (forgetFirst 0 n) (forgetHecke n) (a := (0 : Fin 2)) rfl).trans rfl
  | 1 =>
    exact (compAct_of_index (forgetFirst 0 n) (forgetHecke n) (a := (1 : Fin 2))
      (b := (0 : Fin 1)) rfl).trans rfl

/-- Forgetting the colour keeps the labels of the module. -/
theorem bijective_label_forgetHecke : Function.Bijective (forgetHecke.{w} n).label :=
  Function.bijective_id

/-- Forgetting the later colour keeps the labels of the module. -/
theorem bijective_label_forgetLater : Function.Bijective (forgetLater.{w} n m).label :=
  Function.bijective_id

/-- Forgetting both colours keeps the labels of the module. -/
theorem bijective_label_forgetFirst_comp_forgetHecke :
    Function.Bijective (forgetFirst.{w} 0 n ≫ forgetHecke n).label :=
  Function.bijective_id

end Instances

end LanglandsTheory

end
