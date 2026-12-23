import Canon.Complexity.Counting
import Canon.Lemmas.JonesCounting.QueryList

/-!
# Reductions by a list of questions, as a property

A reduction of a counting function to a function problem often has one shape: a list of
questions is written in polynomial time, the oracle is asked each of them, and the value is
computed in polynomial time from the input and the answers
(`Complexity.polyTimeTuringReducible_of_polyTime_queryList`). This file names the existence of
such questions and of such a computation, `Complexity.QueryReducible`, so that a reduction can
be carried from one way of writing the instances and the values of a problem to another before
any machine is built: an oracle machine that is known only to exist cannot be given another
oracle problem, because it may ask words that code no instance.

* `Complexity.QueryReducible g enc out f`: the function `g` is computed in polynomial time from
  the answers to a list of questions to the problem `f`, written in polynomial time.
* `Complexity.QueryReducible.polyTimeTuringReducible`,
  `Complexity.sharpPHard_of_queryReducible`: such a reduction is a polynomial-time Turing
  reduction.
* `Complexity.QueryReducible.transfer`: the questions are translated into codes of instances of
  another problem, from whose values the values of the first problem are computed.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {α β α' β' : Type} {g : List Bool → ℕ} {enc : α → List Γ'} {out : β → List Γ'}
  {f : α → β}

/-- The function `g` on words of bits is computed by questions to the function problem `f`,
whose instances `a` are written as the words `enc a` and whose values as the words `out (f a)`:
a list `Q x` of codes of instances is computed in polynomial time from `x`, the words of the
values of the instances with these codes are no longer than a polynomial in the length of `x`,
and a function `P`, computed in polynomial time, sends `x` and the list of these words to
`g x`. -/
def QueryReducible (g : List Bool → ℕ) (enc : α → List Γ') (out : β → List Γ') (f : α → β) :
    Prop :=
  ∃ (Q : List Bool → List (List Γ')) (P : List Bool × List (List Γ') → ℕ) (B : Polynomial ℕ),
    PolyTime Q ∧ PolyTime P ∧ (∀ x, ∀ q ∈ Q x, ∃ a, enc a = q) ∧
      (∀ x a, enc a ∈ Q x → (out (f a)).length ≤ B.eval x.length) ∧
      ∀ x (l : List α), l.map enc = Q x → P (x, l.map fun a => out (f a)) = g x

/-- A function computed by questions to a problem is polynomial-time Turing reducible to it. -/
theorem QueryReducible.polyTimeTuringReducible (h : QueryReducible g enc out f) :
    PolyTimeTuringReducible (fun x : List Bool => x) encodeNat g enc out f := by
  obtain ⟨Q, P, B, hQ, hP, hinst, hlen, hback⟩ := h
  exact polyTimeTuringReducible_of_polyTime_queryList hQ hP B hinst hlen hback

/-- A problem to which every function of #P is reduced by questions is #P-hard. -/
theorem sharpPHard_of_queryReducible
    (h : ∀ g : List Bool → ℕ, SharpP g → QueryReducible g enc out f) : SharpPHard enc out f :=
  fun g hg => (h g hg).polyTimeTuringReducible

/-- A list of words each of which is the code of an instance is the list of the codes of a list
of instances. -/
theorem exists_map_eq_of_forall_mem {enc : α → List Γ'} :
    ∀ L : List (List Γ'), (∀ q ∈ L, ∃ a, enc a = q) → ∃ l : List α, l.map enc = L
  | [], _ => ⟨[], rfl⟩
  | q :: L, h => by
    obtain ⟨a, ha⟩ := h q List.mem_cons_self
    obtain ⟨l, hl⟩ := exists_map_eq_of_forall_mem L fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    exact ⟨a :: l, by rw [List.map_cons, ha, hl]⟩

/-- **A reduction by questions is carried to another problem.** Let `g` be computed by questions
to the problem `f`. Let `S`, computed in polynomial time, send the code of every instance `a`
of `f` to the code of an instance of a second problem `f'`, and let `C`, computed in polynomial
time, send the code of `a` and the word of the value of any instance of `f'` with the code
`S (enc a)` to the word of the value of `a`; let these words of values of `f'` be no longer
than a polynomial in the length of the code of `a`. Then `g` is computed by questions to
`f'`: the questions are translated by `S` and the answers by `C`. -/
theorem QueryReducible.transfer {enc' : α' → List Γ'} {out' : β' → List Γ'} {f' : α' → β'}
    (h : QueryReducible g enc out f) {S : List Γ' → List Γ'} (hS : PolyTime S)
    {C : List Γ' × List Γ' → List Γ'} (hC : PolyTime C) (B' : Polynomial ℕ)
    (hinst : ∀ a, ∃ a', enc' a' = S (enc a))
    (hlen : ∀ a a', enc' a' = S (enc a) → (out' (f' a')).length ≤ B'.eval (enc a).length)
    (hval : ∀ a a', enc' a' = S (enc a) → C (enc a, out' (f' a')) = out (f a)) :
    QueryReducible g enc' out' f' := by
  obtain ⟨Q, P, B, hQ, hP, hQinst, -, hback⟩ := h
  obtain ⟨qs, hqs⟩ := hQ.size_le
  have hQ' : PolyTime fun x => (Q x).map S :=
    PolyTime.map (g := fun _ q => S q) (hS.comp PolyTime.snd') hQ
  have hP' : PolyTime fun p : List Bool × List (List Γ') =>
      P (p.1, List.zipWith (fun q u => C (q, u)) (Q p.1) p.2) :=
    hP.comp (PolyTime.fst'.prodMk (PolyTime.zipWith (g := fun _ q u => C (q, u))
      (hC.comp PolyTime.snd') (hQ.comp PolyTime.fst') PolyTime.snd'))
  refine ⟨_, _, B'.comp (qs.comp (Polynomial.C 2 * Polynomial.X)), hQ', hP',
    fun x q' hq' => ?_, fun x a' ha' => ?_, fun x l' hl' => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨a, rfl⟩ := hQinst x q hq
    exact hinst a
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 ha'
    obtain ⟨a, rfl⟩ := hQinst x q hq
    refine (hlen a a' e.symm).trans ?_
    rw [Polynomial.eval_comp]
    refine Polynomial.eval_mono_nat B' ?_
    have h₁ := hqs x
    have h₂ : size (enc a) ≤ size (Q x) := size_le_of_mem hq
    have h₃ := length_le_size (enc a)
    rw [size_list_bool] at h₁
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  · obtain ⟨l, hl⟩ := exists_map_eq_of_forall_mem (Q x) (hQinst x)
    rw [← hback x l hl]
    refine congrArg (fun v => P (x, v)) ?_
    rw [← hl] at hl' ⊢
    clear hl hback hQinst hqs hQ' hP'
    induction l generalizing l' with
    | nil =>
      cases l' with
      | nil => rfl
      | cons a' l' => cases hl'
    | cons a l ih =>
      cases l' with
      | nil => cases hl'
      | cons a' l' =>
        rw [List.map_cons, List.map_cons, List.map_cons] at hl'
        obtain ⟨h₁, h₂⟩ := List.cons.inj hl'
        rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.map_cons, hval a a' h₁,
          ih l' h₂]

end Complexity
