/-
An oracle machine that asks one question.
-/
import Canon.Complexity.OracleStep

/-!
# An oracle machine that asks one question

* `Published3.Links.AskMachine.askMachine`: the machine that asks the oracle for its input and gives
  the answer as its output.
* `Published3.Links.AskMachine.askMachine_step`: its first step.
* `Published3.Links.AskMachine.askMachine_run`: its first two steps, after which it has halted.
-/

namespace Published3.Links.AskMachine

open Turing Complexity

/-- The machine that asks the oracle for its input and gives the answer as its output.  The query
stack is the input stack and the answer stack is the output stack. -/
def askMachine (A : Type) [Fintype A] : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := A
  Λ := Bool
  main := false
  σ := Unit
  initialState := ()
  m _ := TM2.Stmt.halt

/-- The step at the query state. -/
theorem oracleStep_query {tm : FinTM2} {kq ka : tm.K} {qs as : tm.Λ}
    {O : List (tm.Γ kq) → Option (List (tm.Γ ka))} {v : tm.σ} {S : ∀ k, List (tm.Γ k)}
    {u : List (tm.Γ ka)} (h : O (S kq) = some u) :
    oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ =
      some ⟨some as, v, Function.update (Function.update S kq []) ka u⟩ := by
  simp only [oracleStep, if_true, h]

/-- The step at any other state. -/
theorem oracleStep_of_ne {tm : FinTM2} {kq ka : tm.K} {qs as l : tm.Λ}
    {O : List (tm.Γ kq) → Option (List (tm.Γ ka))} {v : tm.σ} {S : ∀ k, List (tm.Γ k)}
    (h : l ≠ qs) :
    oracleStep tm kq ka qs as O ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) := by
  simp only [oracleStep, if_neg h]
  rfl

/-- The first step of the asking machine. -/
theorem askMachine_step {A : Type} [Fintype A] {O : List A → Option (List A)} {w u : List A}
    (h : O w = some u) :
    oracleStep (askMachine A) false true false true O (initList (askMachine A) w) =
      some ⟨some true, (), fun k => cond k u []⟩ := by
  refine (oracleStep_query (tm := askMachine A) (kq := false) (ka := true) (qs := false)
    (as := true) (v := ()) (S := (initList (askMachine A) w).stk) h).trans ?_
  have hS : Function.update (Function.update (initList (askMachine A) w).stk false []) true u =
      fun k => cond k u [] := by
    funext k
    cases k <;> rfl
  rw [hS]
  rfl

/-- The first two steps of the asking machine. -/
theorem askMachine_run {A : Type} [Fintype A] {O : List A → Option (List A)} {w u : List A}
    (h : O w = some u) :
    (flip bind (oracleStep (askMachine A) false true false true O))^[2]
      (some (initList (askMachine A) w)) = some (haltList (askMachine A) u) := by
  change (oracleStep (askMachine A) false true false true O (initList (askMachine A) w)).bind
    (oracleStep (askMachine A) false true false true O) = _
  rw [askMachine_step h]
  refine (oracleStep_of_ne (tm := askMachine A) (kq := false) (ka := true) (qs := false)
    (as := true) (l := true) (O := O) (v := ()) (S := fun k => cond k u []) nofun).trans ?_
  have hS : (haltList (askMachine A) u).stk = fun k => cond k u [] := by
    funext k
    cases k <;> rfl
  change _ = some (⟨none, (), (haltList (askMachine A) u).stk⟩ : (askMachine A).Cfg)
  rw [hS]
  rfl

end Published3.Links.AskMachine
