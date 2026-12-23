import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts
import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# The runs of two steps

The convolution of two steps with one label has three runs, the two steps and both, and one split,
the first step before the second; its part at the output has one run, under both steps, and the
part at a step has the run of that step, under it.

## Main results

* `LanglandsTheory.UnitAssociative.isSplit_twoSteps`, `eq_twoSteps`, `eq_of_isSplit_twoSteps`
* `LanglandsTheory.UnitAssociative.isComap_bothSteps`, `eq_outputRun`
* `LanglandsTheory.UnitAssociative.isComap_stepRun`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation)

namespace LanglandsTheory.UnitAssociative

/-- Steps are before one another in their order only. -/
theorem lt_of_precedes {p : ℕ} {a b : Fin (p + 1)} (h : Precedes (stepsOperation.{u} p) a b) :
    a < b :=
  h.choose_spec.2.2

/-- A chain of steps goes forward. -/
theorem lt_of_transGen {p : ℕ} {a b : Fin (p + 1)}
    (h : Relation.TransGen (Precedes (stepsOperation.{u} p)) a b) : a < b := by
  revert h
  suffices key : ∀ x y : Fin (stepsOperation.{u} p).src.index.card,
      Relation.TransGen (Precedes (stepsOperation.{u} p)) x y → (x : ℕ) < y from fun h =>
    key a b h
  intro x y h
  induction h with
  | single h => exact lt_of_precedes h
  | tail _ h ih => exact ih.trans (lt_of_precedes h)

/-- The run of a step. -/
def stepRun (i : Fin 2) : RootSet (stepsOperation.{u} 1) where
  carrier := {i}
  subset_heckeInputs _ _ := (Translations.heckeInputs_stepsOperation 1).ge trivial
  nonempty := Set.singleton_nonempty i
  mem_of_between {a b _} (ha : a = i) (hb : b = i) h₁ h₂ := by
    subst ha hb
    exact absurd (lt_of_transGen (h₁.trans h₂)) (lt_irrefl _)

/-- The run of both steps. -/
def bothSteps : RootSet (stepsOperation.{u} 1) where
  carrier := Set.univ
  subset_heckeInputs := (Translations.heckeInputs_stepsOperation 1).ge
  nonempty := ⟨(0 : Fin 2), trivial⟩
  mem_of_between _ _ _ _ := trivial

/-- The only run of the part at the output. -/
def outputRun : RootSet (Hecke.outputPart (stepsOperation.{u} 1)) where
  carrier := Set.univ
  subset_heckeInputs _ _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  nonempty := ⟨(0 : Fin 1), trivial⟩
  mem_of_between _ _ _ _ := trivial

/-- **Both steps are the first before the second.** -/
theorem isSplit_twoSteps :
    RootSet.IsSplit (stepRun.{u} 0) (stepRun 1) bothSteps where
  union_eq := Set.eq_univ_of_forall fun (a : Fin 2) => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  disjoint := Set.disjoint_singleton.2 (show (0 : Fin 2) ≠ 1 by decide)
  not_precedes {a b} (ha : a = (0 : Fin 2)) (hb : b = (1 : Fin 2)) h := by
    subst ha hb
    exact absurd (lt_of_precedes h) (by decide)

/-- **There are three runs.** -/
theorem eq_twoSteps (D : RootSet (stepsOperation.{u} 1)) :
    D = stepRun 0 ∨ D = stepRun 1 ∨ D = bothSteps := by
  obtain ⟨x, hx⟩ := D.nonempty
  change Fin 2 at x
  by_cases h₀ : (0 : Fin 2) ∈ D.carrier <;> by_cases h₁ : (1 : Fin 2) ∈ D.carrier
  · refine Or.inr (Or.inr (RootSet.ext (Set.eq_univ_of_forall fun (a : Fin 2) => ?_)))
    fin_cases a
    exacts [h₀, h₁]
  · refine Or.inl (RootSet.ext (Set.ext fun (a : Fin 2) => ?_))
    fin_cases a
    · exact iff_of_true h₀ rfl
    · exact iff_of_false h₁ (show (1 : Fin 2) ≠ 0 by decide)
  · refine Or.inr (Or.inl (RootSet.ext (Set.ext fun (a : Fin 2) => ?_)))
    fin_cases a
    · exact iff_of_false h₀ (show (0 : Fin 2) ≠ 1 by decide)
    · exact iff_of_true h₁ rfl
  · fin_cases x
    exacts [absurd hx h₀, absurd hx h₁]

/-- **There is one split.** -/
theorem eq_of_isSplit_twoSteps {a b c : RootSet (stepsOperation.{u} 1)}
    (h : RootSet.IsSplit a b c) : a = stepRun 0 ∧ b = stepRun 1 ∧ c = bothSteps := by
  have key : ∀ (x : Fin 2), x ∈ a.carrier → x = 0 := by
    intro x hx
    obtain ⟨y, hy⟩ := b.nonempty
    change Fin 2 at y
    fin_cases x
    · rfl
    · exfalso
      fin_cases y
      · exact h.not_precedes hx hy (Translations.precedes_stepsOperation (by decide))
      · exact Set.disjoint_left.1 h.disjoint hx hy
  obtain ⟨x, hx⟩ := a.nonempty
  obtain rfl := key x hx
  have ha : a = stepRun 0 := RootSet.ext (Set.ext fun y => ⟨key y, fun (e : y = (0 : Fin 2)) =>
    e ▸ hx⟩)
  obtain ⟨y, hy⟩ := b.nonempty
  change Fin 2 at y
  have hb₀ : (0 : Fin 2) ∉ b.carrier := Set.disjoint_left.1 h.disjoint hx
  have hb : b = stepRun 1 := by
    refine RootSet.ext (Set.ext fun (z : Fin 2) => ?_)
    fin_cases z
    · exact iff_of_false hb₀ (show (0 : Fin 2) ≠ 1 by decide)
    · refine iff_of_true ?_ rfl
      fin_cases y
      exacts [absurd hy hb₀, hy]
  refine ⟨ha, hb, RootSet.ext ?_⟩
  rw [← h.union_eq, ha, hb]
  exact isSplit_twoSteps.union_eq

/-- **The run of the output is under both steps.** -/
theorem isComap_bothSteps :
    RootSet.IsComap (Hecke.toOutputPart (stepsOperation.{u} 1)) bothSteps outputRun :=
  ((Translations.heckeInputs_stepsOperation 1).symm.trans
    (Hecke.inputsBelow_toOutputPart _).symm :)

/-- **The part at the output has one run.** -/
theorem eq_outputRun (D : RootSet (Hecke.outputPart (stepsOperation.{u} 1))) : D = outputRun :=
  RootSet.ext (Set.eq_univ_of_forall fun x => by
    obtain ⟨y, hy⟩ := D.nonempty
    exact (Subsingleton.elim (α := Fin 1) y x) ▸ hy)

/-- The run of the part at a step. -/
def stepPartRun (i : Fin 2) : RootSet (stepPart.{u} (p := 1) i) where
  carrier := {i}
  subset_heckeInputs _ (ha : _ = i) := ⟨rfl, congrArg some ha⟩
  nonempty := Set.singleton_nonempty i
  mem_of_between {a b c} _ _ h _ := by
    obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 h
    obtain ⟨_, hd⟩ := hd
    exact hd.elim

/-- **The run of a step is over that of the part at the step.** -/
theorem isComap_stepRun (i : Fin 2) :
    RootSet.IsComap (toStepPart.{u} (p := 1) i) (stepRun i) (stepPartRun i) :=
  Set.ext fun a => ⟨fun (ha : a = i) => ⟨rfl, i, rfl, congrArg some ha, rfl⟩,
    fun ⟨_, _, (hx : _ = i), hax, _⟩ => (Option.some_injective _ hax).trans hx⟩

end LanglandsTheory.UnitAssociative

end
