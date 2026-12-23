import Canon.Complexity.Encoding
import Canon.Lemmas.Complexity.PolyTime.Raw

/-!
# Writing a list of natural numbers in polynomial time

The record code of a link diagram is the word `Complexity.natListCode` of a list of natural
numbers: their binary numerals, highest digit first, a comma after each. When the list is
computed in polynomial time from a word of bits, in the typed sense of `Complexity.PolyTime`, the
word that writes it is computed in polynomial time by a stack machine on the raw words.

## Main results

* `JonesCounting.polyFun_natListCode`: the word of a list of natural numbers computed in
  polynomial time is a word function computed in polynomial time.
-/

namespace JonesCounting

open Complexity PCode Computability

/-- The word that writes a list of natural numbers, computed in polynomial time from the input,
is a word function computed in polynomial time. -/
theorem polyFun_natListCode {f : List Bool → List ℕ} (hf : PolyTime f) :
    PolyFun fun x => Complexity.natListCode (f x) := by
  let _ : PCode Γ' := PCode.ofFintype Γ'
  have key : ∀ bit : Bool → Γ', PolyTime bit → PolyTime fun x => (f x).flatMap fun n =>
      (if n = 0 then [bit false] else (n.bits.map bit).reverse) ++ [Γ'.comma] := by
    intro bit hbit
    fun_prop
  obtain ⟨g, hg, hg'⟩ := key Γ'.bit (PolyTime.of_bool _)
  have h₁ : PolyFunOn Set.univ fun w : List Bool => g (enc w) :=
    hg.comp (polyFun_enc_list_bool.polyFunOn _) fun w _ => ⟨w, rfl⟩
  have h₂ : PolyFun (List.filterMap fun x : Option Γ' => x) := polyFun_filterMap _
  refine (h₂.comp_polyFunOn h₁).congr fun w _ => ?_
  have hv : ∀ v : List Γ', (enc v).filterMap (fun x : Option Γ' => x) = v := by
    intro v
    induction v with
    | nil => rfl
    | cons c v ih =>
      change ((none : Option Γ') :: ([some c] ++ encList v)).filterMap (fun x => x) = c :: v
      rw [List.filterMap_cons_none rfl, List.filterMap_append]
      exact congrArg (c :: ·) ih
  rw [hg']
  exact hv _

end JonesCounting
