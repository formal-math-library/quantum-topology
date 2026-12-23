import Canon.Complexity.Oracle
import Canon.Lemmas.Complexity.OracleClean
import Canon.Lemmas.Links2.Complexity.SeparateStacks

/-!
# Turing reductions with total oracles

In a reduction `Complexity.PolyTimeTuringReducible` the machine has stacks for input, output,
queries and answers, all different; its oracle is a partial function; and it empties all stacks but
the output stack. `Published2.HasTotalReduction` asks for less: the stacks for queries and answers
are different, the oracle answers every query, and the machine halts with the value on its output
stack. For functions on bit strings this makes a difference only for the length of the values, since
an answer of the oracle may be given as the output.

## Main results

* `Published2.polyTimeTuringReducible_iff_hasTotalReduction`: the comparison.
-/

open Complexity StateTransition Turing

namespace Published2

variable {α₁ β₁ α₂ β₂ : Type}

/-- An oracle machine with different stacks for queries and answers computes the first function in
polynomial time, whatever total oracle for the second function it is given. -/
def HasTotalReduction (enc₁ : α₁ → List Bool) (out₁ : β₁ → List Bool) (f₁ : α₁ → β₁)
    (enc₂ : α₂ → List Bool) (out₂ : β₂ → List Bool) (f₂ : α₂ → β₂) : Prop :=
  ∃ (A : TM2ComputableAux Bool Bool) (kq ka : A.tm.K) (qs as : A.tm.Λ) (e₂ : A.tm.Γ kq ≃ Bool)
    (e₃ : A.tm.Γ ka ≃ Bool) (p : Polynomial ℕ), kq ≠ ka ∧
    ∀ O : List Bool → List Bool, (∀ b, O (enc₂ b) = out₂ (f₂ b)) →
      ∀ a, ∃ c : A.tm.Cfg, c.l = none ∧ (c.stk A.tm.k₁).map A.outputAlphabet = out₁ (f₁ a) ∧
        Nonempty (EvalsToInTime
          (oracleStep A.tm kq ka qs as fun q => some ((O (q.map e₂)).map e₃.symm))
          (initList A.tm ((enc₁ a).map A.inputAlphabet.symm)) (some c) (p.eval (enc₁ a).length))

variable {enc₁ : α₁ → List Bool} {out₁ : β₁ → List Bool} {f₁ : α₁ → β₁} {enc₂ : α₂ → List Bool}
  {out₂ : β₂ → List Bool} {f₂ : α₂ → β₂}

/-- A reduction works with total oracles. -/
theorem HasTotalReduction.of_polyTimeTuringReducible
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) :
    HasTotalReduction enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, ⟨hqa, -⟩, -, hrun⟩ := h
  refine ⟨⟨tm, e₀, e₁⟩, kq, ka, qs, as, e₂, e₃, p, hqa, fun O hO a =>
    ⟨haltList tm ((out₁ (f₁ a)).map e₁.symm), rfl, ?_,
      hrun (fun q => some (O q)) (fun b => ⟨b, rfl, congrArg some (hO b)⟩) a⟩⟩
  rw [FinTM2.haltList_stk_k₁]
  simp [List.map_map, Function.comp_def]

/-- The values of a reducible function are polynomially long: the answers of the oracle have to be
moved to the output letter by letter. -/
theorem exists_length_le_of_polyTimeTuringReducible
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) :
    ∃ b : Polynomial ℕ, ∀ a, (out₁ (f₁ a)).length ≤ b.eval (enc₁ a).length := by
  classical
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, ⟨-, -, -, -, ha₁, -⟩, -, hrun⟩ := h
  refine ⟨.X + .C (TM2.opsBound tm) * p, fun a => ?_⟩
  obtain ⟨n, hn, r⟩ := nonempty_evalsToInTime_iff.1 (hrun
    (fun w => if h : ∃ b, enc₂ b = w then some (out₂ (f₂ h.choose)) else none)
    (fun b => have h : ∃ b', enc₂ b' = enc₂ b := ⟨b, rfl⟩
      ⟨h.choose, h.choose_spec, dif_pos h⟩) a)
  have h₁ := length_output_le_of_stepsTo_oracleStep tm kq ka qs as _ ha₁ r
  have h₂ := Nat.mul_le_mul_left (TM2.opsBound tm) hn
  simp only [List.length_map] at h₁
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- If the second function has an argument, it is enough that the machine halts with the value on
its output stack: it can ask for the value at this argument once more, which replaces a long answer
by a short one, and then empty its stacks. -/
theorem polyTimeTuringReducible_of_halts [Nonempty α₂]
    (h₂ : ∀ b b', enc₂ b = enc₂ b' → out₂ (f₂ b) = out₂ (f₂ b')) (tm : FinTM2) {kq ka : tm.K}
    {qs as : tm.Λ} (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool) (e₂ : tm.Γ kq ≃ Bool)
    (e₃ : tm.Γ ka ≃ Bool) (p : Polynomial ℕ)
    (hk : kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as)
    (hrun : ∀ O : List Bool → Option (List Bool), (∀ b, O (enc₂ b) = some (out₂ (f₂ b))) →
      ∀ a, ∃ (c : tm.Cfg) (n : ℕ), c.l = none ∧ (c.stk tm.k₁).map e₁ = out₁ (f₁ a) ∧
        n ≤ p.eval (enc₁ a).length ∧ StepsTo
          (oracleStep tm kq ka qs as fun x => (O (x.map e₂)).map (List.map e₃.symm)) n
          (initList tm ((enc₁ a).map e₀.symm)) c) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  obtain ⟨b₀⟩ := ‹Nonempty α₂›
  refine ⟨cleanMachine tm kq qs ((enc₂ b₀).map e₂.symm), kq, ka, .inl qs, .inl as, e₀, e₁, e₂, e₃,
    p + 2 * (.X + .C (TM2.opsBound tm) * p) + .C ((out₂ (f₂ b₀)).length + 4),
    ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun h => hk.2.2.2.2.2 (Sum.inl.inj h)⟩,
    inferInstance, fun O hO a => ?_⟩
  replace hO : ∀ b, O (enc₂ b) = some (out₂ (f₂ b)) := fun b => by
    obtain ⟨b', hb', hO⟩ := hO b
    rw [hO, h₂ b' b hb']
  obtain ⟨c, n, hc, hout, hn, r⟩ := hrun O hO a
  have hlast : (O (((enc₂ b₀).map e₂.symm).map e₂)).map (List.map e₃.symm) =
      some ((out₂ (f₂ b₀)).map e₃.symm) := by
    simp [List.map_map, Function.comp_def, hO]
  have hlen : ∀ k, k ≠ ka → (c.stk k).length ≤
      (enc₁ a).length + TM2.opsBound tm * p.eval (enc₁ a).length := fun k hk =>
    (length_le_of_stepsTo_oracleStep tm kq ka qs as _ r hk).trans (Nat.add_le_add (by
      rw [TM2.length_initList_stk]
      split_ifs <;> simp) (Nat.mul_le_mul_left _ hn))
  obtain ⟨m, hm, r'⟩ := cleanMachine_stepsTo tm kq ka qs as ((enc₂ b₀).map e₂.symm)
    (fun x => (O (x.map e₂)).map (List.map e₃.symm)) hk.2.2.2.2.2 hk.2.2.1 hk.2.2.2.2.1 r hc
    (N := (enc₁ a).length + TM2.opsBound tm * p.eval (enc₁ a).length + (out₂ (f₂ b₀)).length)
    fun k _ => by
      simp only [lastStacks, hlast]
      by_cases h : k = ka
      · subst h
        simp
      · rw [Function.update_of_ne h]
        by_cases h' : k = kq
        · subst h'
          simp
        · rw [Function.update_of_ne h']
          exact (hlen k h).trans (Nat.le_add_right _ _)
  rw [show c.stk tm.k₁ = (out₁ (f₁ a)).map e₁.symm by
    simp [← hout, List.map_map, Function.comp_def]] at r'
  refine nonempty_evalsToInTime_iff.2 ⟨m, ?_, r'⟩
  have := hlen kq hk.1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

/-- When the values are polynomially long and the second function has an argument, a reduction with
total oracles gives one with partial oracles. -/
theorem HasTotalReduction.polyTimeTuringReducible [Nonempty α₂]
    (h₂ : ∀ b b', enc₂ b = enc₂ b' → out₂ (f₂ b) = out₂ (f₂ b'))
    (h : HasTotalReduction enc₁ out₁ f₁ enc₂ out₂ f₂) {b : Polynomial ℕ}
    (hb : ∀ a, (out₁ (f₁ a)).length ≤ b.eval (enc₁ a).length) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  obtain ⟨A, kq, ka, qs, as, e₂, e₃, p, hqa, hrun⟩ := h
  obtain ⟨b₀⟩ := id ‹Nonempty α₂›
  refine polyTimeTuringReducible_of_halts h₂
    (separateMachine A.tm kq qs as A.inputAlphabet A.outputAlphabet ((enc₂ b₀).map e₂.symm))
    (kq := .inr (.inl kq)) (ka := .inr (.inl ka)) (qs := .inl qs) (as := .inr .back)
    (Equiv.refl Bool) (Equiv.refl Bool) e₂ e₃
    (2 * (.X + 1) + p * (.X + .C (TM2.opsBound A.tm) * p + 4) + 2 * (b + 1))
    ⟨fun h => hqa (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => Sum.inl_ne_inr (Sum.inr.inj h), Sum.inr_ne_inl,
      fun h => Sum.inl_ne_inr (Sum.inr.inj h), Sum.inl_ne_inr⟩ fun O hO a => ?_
  obtain ⟨c, hc, hout, hev⟩ := hrun (fun q => (O q).getD (out₂ (f₂ b₀)))
    (fun b => by simp [hO]) a
  obtain ⟨n, hn, r⟩ := nonempty_evalsToInTime_iff.1 hev
  have hstep : (fun q : List (A.tm.Γ kq) => some
      (((O (q.map e₂)).getD (out₂ (f₂ b₀))).map e₃.symm)) = fun q =>
        some (((O (q.map e₂)).map (List.map e₃.symm)).getD ((out₂ (f₂ b₀)).map e₃.symm)) := by
    funext q
    cases O (q.map e₂) <;> rfl
  rw [hstep] at r
  obtain ⟨m, hm, c', hc', hout', r'⟩ := separateMachine_stepsTo A.tm kq ka qs as A.inputAlphabet
    A.outputAlphabet ((enc₂ b₀).map e₂.symm) (fun q => (O (q.map e₂)).map (List.map e₃.symm)) hqa
    (u₀ := (out₂ (f₂ b₀)).map e₃.symm) (by simp [List.map_map, Function.comp_def, hO]) hc r
  refine ⟨c', m, hc', (List.map_id _).trans (hout'.trans hout), ?_,
    (List.map_id (enc₁ a)).symm ▸ r'⟩
  have h₃ : (c.stk A.tm.k₁).length ≤ b.eval (enc₁ a).length := by
    simpa [← hout] using hb a
  have h₄ : n * ((enc₁ a).length + TM2.opsBound A.tm * n + 4) ≤ p.eval (enc₁ a).length *
      ((enc₁ a).length + TM2.opsBound A.tm * p.eval (enc₁ a).length + 4) := by gcongr
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

/-- **Reductions with total oracles.** If the second function has an argument, and the code of an
argument determines the value, then the first function is reducible to the second exactly when it
has a reduction with total oracles and polynomially long values. -/
theorem polyTimeTuringReducible_iff_hasTotalReduction [Nonempty α₂]
    (h₂ : ∀ b b', enc₂ b = enc₂ b' → out₂ (f₂ b) = out₂ (f₂ b')) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ ↔
      HasTotalReduction enc₁ out₁ f₁ enc₂ out₂ f₂ ∧
      ∃ b : Polynomial ℕ, ∀ a, (out₁ (f₁ a)).length ≤ b.eval (enc₁ a).length :=
  ⟨fun h => ⟨.of_polyTimeTuringReducible h, exists_length_le_of_polyTimeTuringReducible h⟩,
    fun ⟨h, _, hb⟩ => h.polyTimeTuringReducible h₂ hb⟩

end Published2
