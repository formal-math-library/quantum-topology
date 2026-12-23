import Canon.Lemmas.Links2.Complexity.TotalOracle
import Canon.Lemmas.Links2.Proofs.Complexity.OracleMachine
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Other.Proofs.Lemmas.Complexity.Oracle

/-!
# The two notions of a polynomial-time Turing reduction

In the proofs a Turing reduction (`Canon.Complexity.PolyTimeTuringReducible`) is a machine with a
total oracle that may give an answer of its oracle as its output and may leave its stacks as they
are at the end. The official `Complexity.PolyTimeTuringReducible` is about functions on coded
instances. Its machines have stacks for input, output, queries and answers, all different, empty all
but the output stack, and have to cope with a partial oracle. For problems that ask for the value of
a function on coded instances the two agree, as soon as the values are polynomially long. They are
in every official reduction, but not in the proofs: there every problem reduces to itself.

## Main results

* `Published2.Links.TuringReduction.polyTimeTuringReducible_iff`: the official reductions are those
  of the proofs with polynomially long values.
* `Published2.Links.TuringReduction.exists_reducible_not_reducible`: an example that separates them.
-/

open Complexity Turing

namespace Published2.Links.TuringReduction

variable {α₁ β₁ α₂ β₂ : Type} {enc₁ : α₁ → List Bool} {out₁ : β₁ → List Bool} {f₁ : α₁ → β₁}
  {enc₂ : α₂ → List Bool} {out₂ : β₂ → List Bool} {f₂ : α₂ → β₂}

/-- For functions on coded instances the reductions of the proofs are those by the official oracle
machines, with total oracles and with different stacks for queries and answers. -/
theorem reducible_ofEncoded_iff (h₁ : Function.Injective enc₁) (h₂ : Function.Injective enc₂) :
    Canon.Complexity.PolyTimeTuringReducible (.ofEncoded enc₁ h₁ out₁ f₁)
      (.ofEncoded enc₂ h₂ out₂ f₂) ↔ HasTotalReduction enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  constructor
  · rintro ⟨M, p, hM⟩
    refine ⟨M.toTM2ComputableAux, M.queryStack, M.answerStack, M.queryLabel, M.resumeLabel,
      M.queryAlphabet, M.answerAlphabet, p, M.queryStack_ne_answerStack, fun O hO a => ?_⟩
    obtain ⟨y, hy, c, hc, hout, hev⟩ := hM O
      (by rintro _ ⟨b, rfl⟩ b' e; rw [hO, h₂ e]) (enc₁ a) ⟨a, rfl⟩
    exact ⟨c, hc, hout.trans (hy a rfl), OracleMachine.step_eq_oracleStep M O ▸ hev⟩
  · rintro ⟨A, kq, ka, qs, as, e₂, e₃, p, hqa, hrun⟩
    refine ⟨⟨A, kq, ka, hqa, e₂, e₃, qs, as⟩, p, fun O hO x ⟨a, ha⟩ => ?_⟩
    subst ha
    obtain ⟨c, hc, hout, hev⟩ := hrun O (fun b => hO _ ⟨b, rfl⟩ b rfl) a
    exact ⟨out₁ (f₁ a), fun b hb => by rw [h₁ hb], c, hc, hout,
      OracleMachine.step_eq_oracleStep _ O ▸ hev⟩

/-- **The two notions of a Turing reduction.** For functions on instances that are coded by bit
strings, the second one with an instance, the official reductions are the reductions of the proofs
between functions of which the first has polynomially long values. -/
theorem polyTimeTuringReducible_iff [Nonempty α₂] (h₁ : Function.Injective enc₁)
    (h₂ : Function.Injective enc₂) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ ↔
      Canon.Complexity.PolyTimeTuringReducible (.ofEncoded enc₁ h₁ out₁ f₁)
        (.ofEncoded enc₂ h₂ out₂ f₂) ∧
      ∃ b : Polynomial ℕ, ∀ a, (out₁ (f₁ a)).length ≤ b.eval (enc₁ a).length :=
  (polyTimeTuringReducible_iff_hasTotalReduction fun b b' e => by rw [h₂ e]).trans
    (and_congr_left' (reducible_ofEncoded_iff h₁ h₂).symm)

/-- In the proofs a function with exponentially long values reduces to itself, but officially it
does not. -/
theorem exists_reducible_not_reducible : ∃ f : List Bool → List Bool,
    Canon.Complexity.PolyTimeTuringReducible (.ofEncoded id Function.injective_id id f)
      (.ofEncoded id Function.injective_id id f) ∧
    ¬ PolyTimeTuringReducible (id : List Bool → List Bool) (id : List Bool → List Bool) f
      (id : List Bool → List Bool) (id : List Bool → List Bool) f := by
  refine ⟨fun w => List.replicate (2 ^ w.length) true,
    Canon.Complexity.polyTimeTuringReducible_refl _, fun h => ?_⟩
  obtain ⟨b, hb⟩ := exists_length_le_of_polyTimeTuringReducible h
  obtain ⟨n, hn⟩ := b.exists_eval_lt_two_pow
  have := hb (List.replicate n true)
  simp only [id, List.length_replicate] at this
  omega

end Published2.Links.TuringReduction
