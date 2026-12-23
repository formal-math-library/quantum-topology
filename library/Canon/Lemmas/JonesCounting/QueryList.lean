import Canon.Lemmas.Complexity.QueryList
import Canon.Lemmas.JonesCounting.Post

/-!
# A reduction by a list of questions, for functions of the typed layer

The reduction of `Canon.Lemmas.Complexity.QueryList` asks a list of queries and computes with
its input and the list of the answers. Here the queries and the answers are words over Mathlib's
machine alphabet, the input is a word of bits and the value a natural number; the list of the
queries and the computation on the input and the answers are functions of the typed layer
`Complexity.PolyTime`.

* `Complexity.filterMap_unnestLetter_enc`, `Complexity.flatMap_nestLetter`: the code of a list of
  words and the word that writes the list with one separator before each word are translated
  into each other letter by letter.
* `Complexity.polyTimeTuringReducible_of_polyTime_queryList`: the reduction.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The letter that a letter of the code of a list of words leaves in the word that writes the
list with one separator before each word: the separators before the words and the letters
stay, the separators before the letters go. -/
def unnestLetter : Option (Option Γ') → Option (Option Γ')
  | none => some none
  | some none => none
  | some (some x) => some (some x)

/-- The letters by which the code of a pair of a word of bits and a list of words writes a
letter of the word of bits followed by the words of the list, a separator before each: a
separator is added before each bit and before each letter. -/
def nestLetter : Bool ⊕ Option Γ' → List (Option Bool ⊕ Option (Option Γ'))
  | Sum.inl b => [Sum.inl none, Sum.inl (some b)]
  | Sum.inr none => [Sum.inr none]
  | Sum.inr (some x) => [Sum.inr (some none), Sum.inr (some (some x))]

/-- The code of a list of words without the separators before the letters is the word that
writes the list with one separator before each word. -/
theorem filterMap_unnestLetter_enc (L : List (List Γ')) :
    (enc L : List (Option (Option Γ'))).filterMap unnestLetter =
      L.flatMap fun q => none :: q.map some := by
  have hword : ∀ q : List Γ', ((enc q : List (Option Γ')).map some).filterMap unnestLetter =
      q.map some := by
    intro q
    rw [enc_list_machineLetter]
    induction q with
    | nil => rfl
    | cons x q ih =>
      rw [List.flatMap_cons, List.map_append, List.filterMap_append, ih]
      rfl
  induction L with
  | nil => rfl
  | cons q L ih =>
    change ((none : Option (Option Γ')) :: ((enc q).map some ++ encList L)).filterMap
      unnestLetter = _
    rw [List.flatMap_cons, List.filterMap_cons_some (f := unnestLetter) (a := none)
      (b := none) rfl, List.filterMap_append, hword, List.cons_append]
    exact congrArg (fun v => none :: (q.map some ++ v)) ih

/-- The word of bits `x` followed by the words of the list `L`, a separator before each, is
translated letter by letter into the code of the pair of `x` and `L`. -/
theorem flatMap_nestLetter (x : List Bool) (L : List (List Γ')) :
    (x.map Sum.inl ++ (L.flatMap fun u => none :: u.map some).map Sum.inr :
      List (Bool ⊕ Option Γ')).flatMap nestLetter = enc (x, L) := by
  change _ = (enc x).map Sum.inl ++ (enc L).map Sum.inr
  rw [List.flatMap_append]
  congr 1
  · rw [enc_list_bool]
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.map_cons, List.flatMap_cons, ih, List.flatMap_cons, List.map_append]
      rfl
  · have hword : ∀ u : List Γ', ((u.map some).map Sum.inr :
        List (Bool ⊕ Option Γ')).flatMap nestLetter =
        ((enc u : List (Option Γ')).map some).map Sum.inr := by
      intro u
      rw [enc_list_machineLetter]
      induction u with
      | nil => rfl
      | cons c u ih =>
        rw [List.map_cons, List.map_cons, List.flatMap_cons, ih, List.flatMap_cons,
          List.map_append, List.map_append]
        rfl
    induction L with
    | nil => rfl
    | cons u L ih =>
      change ((Sum.inr none : Bool ⊕ Option Γ') ::
        ((u.map some ++ L.flatMap fun u => none :: u.map some).map Sum.inr)).flatMap
        nestLetter = ((none : Option (Option Γ')) :: ((enc u).map some ++ encList L)).map Sum.inr
      rw [List.flatMap_cons, List.map_append, List.flatMap_append, hword, ih, List.map_cons,
        List.map_append]
      rfl

/-- **A reduction by a list of questions.** Let `Q x` be a list of words over the machine
alphabet, each the code of an instance of the second problem, and let `P` send the word of bits
`x` and the list of the words of the values of instances with the codes `Q x` to `g x`. If `Q`
and `P` are computed in polynomial time and the words of these values are no longer than a
polynomial in the length of `x`, then the problem of computing `g` is polynomial-time Turing
reducible to the second problem: the oracle machine writes the questions `Q x`, asks them in
turn and computes `P` of `x` and the answers. -/
theorem polyTimeTuringReducible_of_polyTime_queryList {α₂ β₂ : Type} {enc₂ : α₂ → List Γ'}
    {out₂ : β₂ → List Γ'} {f₂ : α₂ → β₂} {g : List Bool → ℕ} {Q : List Bool → List (List Γ')}
    {P : List Bool × List (List Γ') → ℕ} (hQ : PolyTime Q) (hP : PolyTime P) (B : Polynomial ℕ)
    (hinst : ∀ x, ∀ q ∈ Q x, ∃ a, enc₂ a = q)
    (hlen : ∀ x a, enc₂ a ∈ Q x → (out₂ (f₂ a)).length ≤ B.eval x.length)
    (hback : ∀ x (l : List α₂), l.map enc₂ = Q x → P (x, l.map fun a => out₂ (f₂ a)) = g x) :
    PolyTimeTuringReducible (fun x : List Bool => x) encodeNat g enc₂ out₂ f₂ := by
  obtain ⟨G, hG, hG'⟩ := hQ
  obtain ⟨H, hH, hH'⟩ := hP
  -- the questions, a separator before each
  have hF : PolyFunOn Set.univ fun x : List Bool =>
      (Q x).flatMap fun q => none :: q.map some := by
    have h₁ : PolyFunOn Set.univ fun x : List Bool => G (enc x) :=
      hG.comp (polyFun_enc_list_bool.polyFunOn _) fun x _ => ⟨x, rfl⟩
    have h₂ : PolyFun (List.filterMap unnestLetter) := polyFun_filterMap _
    exact (h₂.comp_polyFunOn h₁).congr fun x _ => by
      rw [hG', filterMap_unnestLetter_enc]
  -- the computation on the input and the answers
  have hPost : PolyFunOn {w : List (Bool ⊕ Option Γ') | ∃ (x : List Bool) (L : List (List Γ')),
      w = x.map Sum.inl ++ (L.flatMap fun u => none :: u.map some).map Sum.inr}
      fun w => H (w.flatMap nestLetter) :=
    hH.comp ((polyFun_flatMap nestLetter).polyFunOn _) (by
      rintro _ ⟨x, L, rfl⟩
      exact ⟨(x, L), (flatMap_nestLetter x L).symm⟩)
  have e : ∀ l : List α₂, (l.flatMap fun b => none :: (out₂ (f₂ b)).map some) =
      (l.map fun b => out₂ (f₂ b)).flatMap fun u => none :: u.map some := fun l => by
    rw [List.flatMap_map]
  refine polyTimeTuringReducible_of_queryList_post (enc₁ := fun x : List Bool => x) hF hPost B
    (fun _ => Set.mem_univ _) hinst hlen (fun x l _ => ⟨x, l.map fun b => out₂ (f₂ b), by
      rw [e]⟩) fun x l hl => ?_
  rw [e, flatMap_nestLetter, hH', hback x l hl]
  exact (encodeNat_eq_bits _).symm

end Complexity
