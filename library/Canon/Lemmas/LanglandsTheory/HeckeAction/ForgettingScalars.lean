import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ForgettingOperator

/-!
# Operators that forget colours and scalars

An operator to a module alone in which no colour and no scalar acts sends the module to the module
and every other position nowhere.  So each of its parts has one position at its level, and the
positions of its source are the colours, the scalars and the module.

## Main results

* `LanglandsTheory.card_leaves_forgettingScalars`: every part has one position at its level.
* `LanglandsTheory.bijective_keptPosition_forgettingScalars`: the positions of the source.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {Y : HeckeActionOperad.{w}} {t : ℕ} (f : Y ⟶ moduleObject t)

section

variable (hact : ∀ a, f.act a = none) (hscalars : ∀ i, f.scalars i ≠ MarkedPos.marked ())

include hact hscalars

/-- Only the module goes to the module. -/
theorem positionsMap_forgettingScalars_iff (p : Fin Y.positions)
    (q : Fin (moduleObject.{w} t).positions) :
    positionsMap f p = some q ↔ p = ModuleOperation.modulePosition Y := by
  refine ⟨fun h => ?_, fun h => h ▸ (ModuleOperation.positionsMap_modulePosition f).trans
    (congrArg some (subsingleton_positions_moduleObject _ q))⟩
  induction p using Fin.addCases with
  | left a =>
    rw [positionsMap, Fin.addCases_left, if_neg (fun h' => Bool.false_ne_true
      ((congrArg Option.isSome (hact a)).symm.trans h')), Option.map_eq_some_iff] at h
    exact h.choose.elim0
  | right i =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast b =>
      rw [positionsMap, Fin.addCases_right, MarkedPos.keepMap, Fin.lastCases_castSucc] at h
      rcases hb : f.scalars b with _ | ⟨⟩ | l <;> rw [hb] at h
      · cases h
      · exact (hscalars b hb).elim
      · exact l.elim0

/-- **Every part of such an operator has one position at its level.** -/
theorem card_leaves_forgettingScalars
    (x : SubOperation toFinPtd.{w} (ComposableArrows.mk₁ f)) : x.leaves.card = 1 := by
  obtain ⟨a, l, b, ha, hl, r⟩ := x
  have hid : ∀ (X : HeckeActionOperad.{w}) (p q : Fin X.positions),
      positionsMap (𝟙 X) p = some q ↔ p = q := fun X p q => by
    rw [positionsMap_id, Option.some_inj]
  fin_cases l <;> fin_cases b
  · exact Finset.card_eq_one.2 ⟨r, Finset.ext fun p => SubOperation.mem_leaves.trans
      ((hid Y p r).trans Finset.mem_singleton.symm)⟩
  · exact Finset.card_eq_one.2 ⟨ModuleOperation.modulePosition Y, Finset.ext fun p =>
      SubOperation.mem_leaves.trans
        ((positionsMap_forgettingScalars_iff f hact hscalars p r).trans Finset.mem_singleton.symm)⟩
  · exact absurd hl (by decide)
  · exact Finset.card_eq_one.2 ⟨r, Finset.ext fun p => SubOperation.mem_leaves.trans
      ((hid _ p r).trans Finset.mem_singleton.symm)⟩

end

/-- The positions of a tuple are its first `n`, the next `m` and the last one. -/
theorem bijective_sumElim_positions (n m : ℕ) :
    Function.Bijective (Sum.elim (fun a : Fin n => Fin.castAdd (m + 1) a)
      (Sum.elim (fun b : Fin m => Fin.natAdd n b.castSucc)
        fun _ : PUnit.{1} => Fin.natAdd n (Fin.last m))) := by
  refine ⟨?_, fun p => ?_⟩
  · rintro (a | b | ⟨⟩) (a' | b' | ⟨⟩) h <;> simp [Fin.ext_iff] at h ⊢ <;> omega
  · induction p using Fin.addCases with
    | left a => exact ⟨.inl a, rfl⟩
    | right i =>
      induction i using Fin.lastCases with
      | last => exact ⟨.inr (.inr ⟨⟩), rfl⟩
      | cast b => exact ⟨.inr (.inl b), rfl⟩

/-- **The positions of the source are the colours, the scalars and the module.** -/
theorem bijective_keptPosition_forgettingScalars :
    Function.Bijective (Sum.elim
      (keptPosition algebraEmbedding.{w} (levelTuple (ComposableArrows.mk₁ f) 0))
      (Sum.elim (keptPosition scalarEmbedding.{w} (levelTuple (ComposableArrows.mk₁ f) 0))
        fun _ : PUnit.{1} => ModuleOperation.modulePosition Y)) :=
  bijective_sumElim_positions Y.points.index.card Y.scalars.card

end LanglandsTheory

end
