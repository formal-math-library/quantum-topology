import Canon.Lemmas.JonesCounting.Post

/-!
# Functional problems on words over the machine alphabet, from the typed layer

A functional problem whose instances and values are written as words over Mathlib's machine
alphabet lies in FP as soon as one function of the typed layer `Complexity.PolyTime`, on words
over that alphabet, sends the word of every instance to the word of its value.

* `Complexity.filterMap_enc_list_machineLetter`: the code of a word over the machine alphabet
  without its separators is the word.
* `Complexity.inFP_of_polyTime_word`: from the typed layer to one machine.
-/

namespace Complexity

open Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- Removing the separators from the code of a word over the machine alphabet gives the word
back. -/
theorem filterMap_enc_list_machineLetter (u : List Γ') :
    (PCode.enc u : List (Option Γ')).filterMap (fun x => x) = u := by
  rw [enc_list_machineLetter]
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    rfl

/-- **From the typed layer to one machine.** Let the instances and the values of a functional
problem `f` be written as words over the machine alphabet by injective codes `enc` and `out`. If
a function `F` on words, computed in polynomial time in the typed layer, sends the word of every
instance to the word of its value, then `f` lies in FP. -/
theorem inFP_of_polyTime_word {α β : Type} {enc : α → List Γ'} {out : β → List Γ'} {f : α → β}
    (henc : Function.Injective enc) (hout : Function.Injective out) {F : List Γ' → List Γ'}
    (hF : PolyTime F) (h : ∀ a, F (enc a) = out (f a)) : InFP enc out f := by
  obtain ⟨g, hg, hg'⟩ := hF
  have h₁ : PolyFun fun u : List Γ' => u.flatMap fun x => [none, some x] := polyFun_flatMap _
  have h₂ : PolyFun (List.filterMap fun x : Option Γ' => x) := polyFun_filterMap _
  obtain ⟨M, p, hM⟩ : PolyFunOn Set.univ fun u : List Γ' =>
      (g (u.flatMap fun x => [none, some x])).filterMap fun x => x :=
    h₂.comp_polyFunOn (hg.comp (h₁.polyFunOn _) fun u _ => ⟨u, enc_list_machineLetter u⟩)
  refine ⟨henc, hout, M, p, fun a => ?_⟩
  have ha : OutputsWithin M (enc a) ((g (PCode.enc (enc a))).filterMap fun x => x)
      (p.eval (enc a).length) := by
    rw [enc_list_machineLetter]
    exact hM (enc a) trivial
  rwa [hg', filterMap_enc_list_machineLetter, h] at ha

end Complexity
