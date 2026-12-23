/-
Reductions by a list of questions as truth-table reductions.
-/
import Canon.Lemmas.Complexity.QueryReducibleBits
import Canon.Lemmas.Links2.Complexity.BoundedRun
import Canon.Published2.TruthTable

/-!
# Reductions by a list of questions and truth-table reductions

In the proofs a function on words of bits is computed by questions to a function problem
(`Complexity.QueryReducible`) if a list of questions and then the value can be found in polynomial
time, where questions and answers are words.  Officially the questions are instances and the answers
are values (`Published2.TruthTable.PolyTimeReducible`), written by injective codes.

## Main result

* `Published2.Links.QueryReduction.polyTimeReducible_iff`
-/

open Complexity Computability PCode Published2.TruthTable
open Function (Injective)

attribute [local instance] Complexity.instPCodeMachineLetter

namespace Published2.Links.QueryReduction

variable {α β Γ : Type} {enc : α → List Γ} {out : β → List Γ}

/-- The code of lists is the code of the list of the words. -/
theorem listCode_eq (enc : α → List Γ) (l : List α) :
    listCode enc l = (l.map enc).flatMap fun q => none :: q.map some := by
  rw [listCode, List.flatMap_map]

/-- The code of lists is injective exactly if the code of the members is. -/
theorem injective_listCode_iff [Fintype Γ] [DecidableEq Γ] :
    Injective (listCode enc) ↔ Injective enc :=
  ⟨fun h a b hab => List.head_eq_of_cons_eq (h (a₁ := [a]) (a₂ := [b]) (by simp [listCode, hab])),
    fun h => @encList_injective α ⟨Γ, inferInstance, inferInstance, enc, h⟩⟩

/-- The code of a word of bits with a list of answers is injective exactly if the code of the
answers is. -/
theorem injective_withAnswers_iff [Fintype Γ] [DecidableEq Γ] :
    Injective (withAnswers (fun x : List Bool => x) out) ↔ Injective out :=
  Iff.trans ⟨fun h a b hab => (Prod.ext_iff.1 (h (a₁ := ([], a)) (a₂ := ([], b))
      (by simp [withAnswers, hab]))).2,
    fun h => (@instProd (List Bool) (List β)
      ⟨Bool, inferInstance, inferInstance, fun x => x, Function.injective_id⟩
      ⟨Option Γ, inferInstance, inferInstance, listCode out, h⟩).enc_injective⟩
    injective_listCode_iff

/-- The code of a word of bits with a list of words as answers is found in polynomial time. -/
theorem polyTime_withAnswers [PCode (Bool ⊕ Option Γ')] :
    PolyTime (withAnswers (fun x : List Bool => x) fun u : List Γ' => u) := by
  refine ((PolyTime.map (g := fun _ b => Sum.inl b) (.comp (.of_finite Sum.inl) .snd') .fst').append
    (PolyTime.flatMap (g := fun _ u => Sum.inr none :: u.map (Sum.inr ∘ some)) ?_ .snd')).congr
      fun p => ?_
  · exact (polyTime_const _).cons (PolyTime.map (g := fun _ x => (Sum.inr ∘ some) x)
      (.comp (.of_finite (Sum.inr ∘ some)) .snd') .snd')
  · simp [withAnswers, listCode, List.map_flatMap]

/-- A list of words is found in polynomial time if the word that writes it is. -/
theorem polyTime_of_polyFun_flatMap {Q : List Bool → List (List Γ')}
    (h : PolyFun fun x => (Q x).flatMap fun q => none :: q.map some) : PolyTime Q := by
  have h1 : PolyFun (List.filterMap fun x : Option Bool => x) := polyFun_filterMap _
  have h2 : PolyFun (List.map (Sum.inr : Option Γ' → Bool ⊕ Option Γ')) := polyFun_map _
  have h3 : PolyFun (List.filterMap (Sum.getRight? : Option Bool ⊕ Option (Option Γ') → _)) :=
    polyFun_filterMap _
  refine PolyTime.of_polyFun (h3.comp ((polyFun_flatMap nestLetter).comp (h2.comp (h.comp h1))))
    fun x => ?_
  have h4 := flatMap_nestLetter [] (Q x)
  rw [List.map_nil, List.nil_append] at h4
  rw [filterMap_enc_list_bool, h4]
  exact filterMap_getRight?_enc_prod (([] : List Bool), Q x)

/-- **Truth-table reductions of functions on words of bits**, for all problems `f` and all codes:
the problem of finding the number `g x` for a word `x` of bits is polynomial-time truth-table
reducible to `f` if and only if the codes of the instances and of the values of `f` are injective
and `g` is computed by questions to `f` in the sense of the proofs. -/
theorem polyTimeReducible_iff (g : List Bool → ℕ) (enc : α → List Γ') (out : β → List Γ')
    (f : α → β) : PolyTimeReducible (fun x : List Bool => x) encodeNat g enc out f ↔
      Injective enc ∧ Injective out ∧ QueryReducible g enc out f := by
  constructor
  · rintro ⟨queries, evaluate, ⟨-, h1, M, q, hM⟩, ⟨h2, -, N, r, hN⟩, ⟨p, hp⟩, hf⟩
    have henc := injective_listCode_iff.1 h1
    let _ : PCode (Bool ⊕ Option Γ') := ofFintype _
    obtain ⟨run, hrun, hrunN⟩ := exists_polyTime_run N
    obtain ⟨word, hword⟩ : ∃ word : List Bool × List (List Γ') → List (Bool ⊕ Option Γ'),
      word = withAnswers (fun x => x) fun u => u := ⟨_, rfl⟩
    refine ⟨henc, injective_withAnswers_iff.1 h2, fun x => (queries x).map enc,
      fun y => TM2.bitsVal ((run (word y, List.replicate (r.eval (word y).length) ())).getD []), p,
      polyTime_of_polyFun_flatMap ⟨M, q, fun x _ => by simpa only [listCode_eq] using hM x⟩, ?_,
      fun x y hy => ?_, fun x a ha => ?_, fun x l hl => ?_⟩
    · have h3 : PolyTime word := hword ▸ polyTime_withAnswers
      have h4 : PolyTime fun y => List.replicate (r.eval (word y).length) () :=
        ((polyTime_unary_eval r).comp h3.length).congr fun y => by rw [List.length_replicate]
      exact (polyTime_bitsVal_reverse.comp
        ((hrun.comp (h3.prodMk h4)).getD (polyTime_const [])).reverse).congr fun y => by
          rw [List.reverse_reverse]
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨a, rfl⟩
    · obtain ⟨b, hb, hab⟩ := List.mem_map.1 ha
      exact henc hab ▸ hp x b hb
    · obtain rfl := List.map_injective_iff.2 henc hl
      have h3 : word (x, (queries x).map fun a => out (f a)) =
          withAnswers (fun x => x) out (x, (queries x).map f) := by
        simp [hword, withAnswers, listCode, List.flatMap_map]
      have h4 := (hrunN _ (List.replicate _ ()) _).2
        (by rw [List.length_replicate]; exact hN (x, (queries x).map f))
      beta_reduce
      rw [h3, h4, Option.getD_some, encodeNat_eq_bits, TM2.bitsVal_bits, hf]
  · rintro ⟨henc, hout, Q, P, B, ⟨G, hG, hG'⟩, ⟨H, hH, hH'⟩, hinst, hlen, hback⟩
    choose queries hqueries using fun x => exists_map_eq_of_forall_mem (Q x) (hinst x)
    refine ⟨queries, fun p => P (p.1, p.2.map out),
      ⟨Function.injective_id, injective_listCode_iff.2 henc, ?_⟩,
      ⟨injective_withAnswers_iff.2 hout, Function.LeftInverse.injective decode_encodeNat, ?_⟩,
      ⟨B, fun x b hb => hlen x b (hqueries x ▸ List.mem_map_of_mem hb)⟩, fun x => ?_⟩
    · have h1 : PolyFunOn Set.univ fun x : List Bool => G (PCode.enc x) :=
        hG.comp (polyFun_enc_list_bool.polyFunOn _) fun x _ => ⟨x, rfl⟩
      have h2 : PolyFun (List.filterMap unnestLetter) := polyFun_filterMap _
      obtain ⟨M, p, hM⟩ := h2.comp_polyFunOn h1
      refine ⟨M, p, fun x => ?_⟩
      have h3 := hM x trivial
      beta_reduce at h3
      rwa [hG', filterMap_unnestLetter_enc, ← hqueries, ← listCode_eq] at h3
    · have h1 : ∀ y, (withAnswers (fun x : List Bool => x) out y).flatMap nestLetter =
          PCode.enc (y.1, y.2.map out) := fun y => by
        rw [withAnswers, listCode_eq]
        exact flatMap_nestLetter _ _
      obtain ⟨M, p, hM⟩ := hH.comp (D := Set.range (withAnswers (fun x : List Bool => x) out))
        ((polyFun_flatMap nestLetter).polyFunOn _) (by
          rintro _ ⟨y, rfl⟩
          exact ⟨_, (h1 y).symm⟩)
      refine ⟨M, p, fun y => ?_⟩
      have h2 := hM _ ⟨y, rfl⟩
      beta_reduce at h2
      rwa [h1, hH', show PCode.enc (P (y.1, y.2.map out)) = _ from (encodeNat_eq_bits _).symm] at h2
    · show g x = P (x, ((queries x).map f).map out)
      rw [List.map_map]
      exact (hback x (queries x) (hqueries x)).symm

end Published2.Links.QueryReduction
