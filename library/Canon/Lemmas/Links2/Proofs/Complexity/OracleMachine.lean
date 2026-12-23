import Canon.Complexity.OracleStep
import Canon.Other.Proofs.Complexity.Oracle

/-!
# The oracle machines of the proofs

An oracle machine of the proofs (`Canon.Complexity.OracleProgram`) is a stack machine with a query
stack and an answer stack, two labels and letters named by bits. It is run with a function on bit
strings as its oracle. A step of it is a step `Complexity.oracleStep` of the official oracle
machines, whose oracle is a partial function on the words over the alphabets of the two stacks.

## Main results

* `Published2.Links.OracleMachine.step_eq_oracleStep`: the two step functions are equal.
* `Published2.Links.OracleMachine.step_mk_eq_oracleStep`: every official oracle machine with two
  different stacks for queries and answers, all words being bit strings, is of this kind.
-/

open Canon.Complexity Turing

namespace Published2.Links.OracleMachine

/-- The oracle machines of the proofs step as the official ones do, with the total oracle that
answers the query `q`, read as a bit string, by `O q`. -/
theorem step_eq_oracleStep (M : OracleProgram) (O : List Bool → List Bool) :
    M.step O = Complexity.oracleStep M.tm M.queryStack M.answerStack M.queryLabel M.resumeLabel
      fun q => some ((O (q.map M.queryAlphabet)).map M.answerAlphabet.symm) := by
  funext ⟨l, v, S⟩
  cases l with
  | none => exact if_neg (Option.some_ne_none _).symm
  | some l =>
    by_cases h : l = M.queryLabel
    · exact (if_pos (congrArg some h)).trans (if_pos h).symm
    · exact (if_neg fun e => h (Option.some.inj e)).trans (if_neg h).symm

/-- Every official oracle machine that reads and writes bit strings and has different stacks for
queries and answers is an oracle machine of the proofs. -/
theorem step_mk_eq_oracleStep (A : TM2ComputableAux Bool Bool) {kq ka : A.tm.K} (h : kq ≠ ka)
    (e₂ : A.tm.Γ kq ≃ Bool) (e₃ : A.tm.Γ ka ≃ Bool) (qs as : A.tm.Λ) (O : List Bool → List Bool) :
    OracleProgram.step ⟨A, kq, ka, h, e₂, e₃, qs, as⟩ O =
      Complexity.oracleStep A.tm kq ka qs as fun q => some ((O (q.map e₂)).map e₃.symm) :=
  step_eq_oracleStep _ O

end Published2.Links.OracleMachine
