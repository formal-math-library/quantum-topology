import Canon.Lemmas.Complexity.OracleClean
import Canon.Lemmas.Links2.Proofs.Complexity.OracleMachine
import Canon.Published3.Complexity.OracleOutput

/-!
# The output of an oracle machine

In the proofs about oracle machines a machine outputs what stands on its output stack when it
halts. Officially the other stacks are empty then. A machine with the official output has that
output in the proofs as well, and a machine of the proofs can clean up its stacks.

## Main results

* `Published3.Links.OracleOutput.oracleOutputsWithin_iff`: the official output of a machine.
* `Published3.Links.OracleOutput.exists_outputsWithin_iff`: the machine that cleans up.
-/

open Canon.Complexity Complexity StateTransition Turing

namespace Published3.Links.OracleOutput

variable (M : OracleProgram) (O : List Bool → List Bool)

/-- The oracle for the letters of the stacks of a program: it answers every word. -/
abbrev letterOracle (w : List (M.tm.Γ M.queryStack)) : Option (List (M.tm.Γ M.answerStack)) :=
  some ((O (w.map M.queryAlphabet)).map M.answerAlphabet.symm)

/-- The official run of a program on a word of bits. -/
abbrev RunsTo (x : List Bool) (n : ℕ) (c : M.tm.Cfg) : Prop :=
  StepsTo (oracleStep M.tm M.queryStack M.answerStack M.queryLabel M.resumeLabel
    (letterOracle M O)) n (initList M.tm (x.map M.inputAlphabet.symm)) c

variable {M O} {x y : List Bool} {t : ℕ}

/-- A program outputs `y` when it halts with `y` on the output stack. -/
theorem outputsWithin_iff : M.OutputsWithin O x y t ↔ ∃ c : M.tm.Cfg, c.l = none ∧
    c.stk M.tm.k₁ = y.map M.outputAlphabet.symm ∧ ∃ n ≤ t, RunsTo M O x n c := by
  rw [OracleProgram.OutputsWithin, Published2.Links.OracleMachine.step_eq_oracleStep]
  refine exists_congr fun c => and_congr_right fun _ => and_congr ⟨?_, fun h => ?_⟩
    nonempty_evalsToInTime_iff
  · rintro rfl
    simp
  · simp [h]

/-- A halted machine makes no step. -/
theorem oracleStep_eq_none {tm : FinTM2} {kq ka : tm.K} {qs as : tm.Λ}
    {O : List (tm.Γ kq) → Option (List (tm.Γ ka))} {c : tm.Cfg} (h : c.l = none) :
    oracleStep tm kq ka qs as O c = none := by
  obtain ⟨l, v, S⟩ := c
  obtain rfl : l = none := h
  rfl

/-- **The official output** of a program is its output in the proofs, when its run ends with the
other stacks empty. -/
theorem oracleOutputsWithin_iff :
    OracleOutputsWithin M.tm M.queryStack M.answerStack M.queryLabel M.resumeLabel
        (letterOracle M O) (x.map M.inputAlphabet.symm) (y.map M.outputAlphabet.symm) t ↔
      M.OutputsWithin O x y t ∧ ∃ n v, RunsTo M O x n (haltList M.tm v) := by
  rw [outputsWithin_iff, OracleOutputsWithin, nonempty_evalsToInTime_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨⟨_, rfl, FinTM2.haltList_stk_k₁ _ _, n, hn, h⟩, n, _, h⟩
  · rintro ⟨⟨c, hc, hy, n, hn, h⟩, m, v, h'⟩
    obtain ⟨rfl, rfl⟩ := h.halt_unique (oracleStep_eq_none hc) h' (oracleStep_eq_none rfl)
    rw [FinTM2.haltList_stk_k₁] at hy
    exact ⟨n, hn, hy ▸ h⟩

variable (hq : M.queryStack ≠ M.tm.k₁) (ha : M.answerStack ≠ M.tm.k₁)
  (hl : M.queryLabel ≠ M.resumeLabel)
include hq ha hl

/-- A program that has halted can empty its stacks: one more question replaces a long answer, and
the other stacks are short. -/
theorem oracleOutputsWithin_cleanMachine (h : M.OutputsWithin O x y t) :
    OracleOutputsWithin (cleanMachine M.tm M.queryStack M.queryLabel []) M.queryStack M.answerStack
      (.inl M.queryLabel) (.inl M.resumeLabel) (letterOracle M O) (x.map M.inputAlphabet.symm)
      (y.map M.outputAlphabet.symm)
      (t + 2 * (x.length + TM2.opsBound M.tm * t) + (O []).length + 4) := by
  obtain ⟨c, hc, hy, n, hn, h⟩ := outputsWithin_iff.1 h
  have hlen (k : M.tm.K) (hk : k ≠ M.answerStack) :
      (c.stk k).length ≤ x.length + TM2.opsBound M.tm * t := by
    refine (length_le_of_stepsTo_oracleStep _ _ _ _ _ _ h hk).trans
      (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hn))
    rw [TM2.length_initList_stk]
    split_ifs <;> simp
  obtain ⟨m, hm, h'⟩ := cleanMachine_stepsTo M.tm M.queryStack M.answerStack M.queryLabel
    M.resumeLabel [] (letterOracle M O) hl hq ha h hc
    (N := x.length + TM2.opsBound M.tm * t + (O []).length) fun k hk => by
      simp only [lastStacks, List.map_nil]
      by_cases h1 : k = M.answerStack
      · subst h1
        simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : k = M.queryStack
        · subst h2
          simp
        · rw [Function.update_of_ne h2]
          exact (hlen k h1).trans (Nat.le_add_right _ _)
  have := hlen _ M.queryStack_ne_answerStack
  exact nonempty_evalsToInTime_iff.2 ⟨m, by omega, hy ▸ h'⟩

/-- **Programs that clean up.**  A program whose questions and answers do not stand on the output
stack has an output in the proofs exactly when the machine that empties the other stacks at the end
has it officially. -/
theorem exists_outputsWithin_iff : (∃ t, M.OutputsWithin O x y t) ↔
    ∃ t, OracleOutputsWithin (cleanMachine M.tm M.queryStack M.queryLabel []) M.queryStack
      M.answerStack (.inl M.queryLabel) (.inl M.resumeLabel) (letterOracle M O)
      (x.map M.inputAlphabet.symm) (y.map M.outputAlphabet.symm) t := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨_, oracleOutputsWithin_cleanMachine hq ha hl h⟩
  · rintro ⟨t, h⟩
    obtain ⟨n, -, h⟩ := nonempty_evalsToInTime_iff.1 h
    have key (m : ℕ) : (∃ c, RunsTo M O x m c) ∨ ∃ c k, c.l = none ∧ RunsTo M O x k c := by
      induction m with
      | zero => exact .inl ⟨_, .refl _ _⟩
      | succ m ih =>
        refine ih.elim ?_ .inr
        rintro ⟨⟨_ | l, v, S⟩, hc⟩
        · exact .inr ⟨_, m, rfl, hc⟩
        · obtain ⟨c, h⟩ : ∃ c, oracleStep M.tm M.queryStack M.answerStack M.queryLabel
              M.resumeLabel (letterOracle M O) ⟨some l, v, S⟩ = some c := by
            by_cases h : l = M.queryLabel
            · subst h
              exact ⟨_, oracleStep_of_answered _ _ _ _ _ _ v S rfl⟩
            · exact ⟨_, oracleStep_of_ne _ _ _ _ _ _ h v S⟩
          exact .inl ⟨c, hc.trans (.single h)⟩
    obtain ⟨c, hc⟩ | ⟨c, k, hc, hk⟩ := key n
    · -- the cleaning machine follows the program and has not halted
      have h' := hc.map (cleanCfg M.tm M.queryStack M.queryLabel []) fun _ _ =>
        cleanStep_cleanCfg M.tm M.queryStack M.answerStack M.queryLabel M.resumeLabel [] _
      exact absurd (congrArg TM2.Cfg.l (h'.unique h)) (Option.some_ne_none _)
    · have h' : M.OutputsWithin O x ((c.stk M.tm.k₁).map M.outputAlphabet) k :=
        outputsWithin_iff.2 ⟨c, hc, by simp, k, le_rfl, hk⟩
      obtain ⟨m, -, hm⟩ := nonempty_evalsToInTime_iff.1
        (oracleOutputsWithin_cleanMachine hq ha hl h')
      have e := congrArg (fun c => c.stk M.tm.k₁)
        (hm.halt_unique (oracleStep_eq_none rfl) h (oracleStep_eq_none rfl)).2
      exact ⟨k, M.outputAlphabet.symm.injective.list_map (((FinTM2.haltList_stk_k₁
        (cleanMachine M.tm M.queryStack M.queryLabel []) _).symm.trans e).trans
          (FinTM2.haltList_stk_k₁ _ _)) ▸ h'⟩

end Published3.Links.OracleOutput
