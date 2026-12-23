/-
Cumulants of moments that differ by combinations of other moments.
-/
import Canon.Lemmas.LMOV.Cumulant.Recursion
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-!
# Differences of cumulants

When two moments agree on the sets that miss one element, or one of two elements, and differ on the
others by a combination of further moments, their cumulants differ by the combination of the
cumulants of these; if one of the further moments has the element in two parts, its cumulant comes
in as the split cumulants.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Cumulant.cumulant_sub_eq_sum`: one element.
* `LMOV.Cumulant.cumulant_sub_pair_eq_sum`: two elements merged into one.
* `LMOV.Cumulant.cumulant_sub_eq_split_add_sum`: one element split into two parts.
-/

namespace LMOV.Cumulant

open Finset

variable {ι K : Type*} [DecidableEq ι] [CommRing K] {κ : Type*}

/-- The moments that are `V₀` away from `c` and a combination of `V j` at `c`. -/
private def combine (c : ι) (V₀ : Finset ι → K) (s : Finset κ) (r : κ → K)
    (V : κ → Finset ι → K) (T : Finset ι) : K :=
  if c ∈ T then ∑ j ∈ s, r j * V j T else V₀ T

/-- The cumulant of a combination is the combination of the cumulants. -/
private theorem cumulant_combine {V₀ : Finset ι → K} (hV : V₀ ∅ = 1) {S : Finset ι} {c : ι}
    (hc : c ∉ S) (r : κ → K) (V : κ → Finset ι → K) :
    ∀ s : Finset κ, (∀ j ∈ s, ∀ T ⊆ S, V j T = V₀ T) →
      cumulant (combine c V₀ s r V) (insert c S) = ∑ j ∈ s, r j * cumulant (V j) (insert c S) := by
  classical
  intro s
  have he : ∀ (s : Finset κ), ∀ T ⊆ S, combine c V₀ s r V T = V₀ T :=
    fun s T hT => if_neg fun h => hc (hT h)
  have h0 : ∀ s : Finset κ, combine c V₀ s r V ∅ = 1 :=
    fun s => (he s ∅ (empty_subset S)).trans hV
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [cumulant_insert_of_mul (h0 ∅) hc 0 fun T _ => by simp [combine]]
    simp
  | insert j s hj ih =>
    intro hVs
    rw [cumulant_insert_linear (h0 _) hc (r j) 1 (V₁ := V j) (V₂ := combine c V₀ s r V)
      (fun T hT => (hVs j (mem_insert_self j s) T hT).trans (he _ T hT).symm)
      (fun T hT => (he s T hT).trans (he _ T hT).symm)
      (fun T _ => by simp [combine, sum_insert hj]),
      ih fun i hi => hVs i (mem_insert_of_mem hi), sum_insert hj, one_mul]

/-- **One element**: moments that differ at `c` by a combination. -/
theorem cumulant_sub_eq_sum [Fintype κ] {VP VM : Finset ι → K} (hV : VM ∅ = 1) {S : Finset ι}
    {c : ι} (hc : c ∉ S) (r : κ → K) (V : κ → Finset ι → K) (hPM : ∀ T ⊆ S, VP T = VM T)
    (hVs : ∀ j, ∀ T ⊆ S, V j T = VM T)
    (h : ∀ T ⊆ S, VP (insert c T) - VM (insert c T) = ∑ j, r j * V j (insert c T)) :
    cumulant VP (insert c S) - cumulant VM (insert c S) =
      ∑ j, r j * cumulant (V j) (insert c S) := by
  rw [cumulant_insert_linear (V := VP) (V₁ := VM) (V₂ := combine c VM univ r V)
    ((hPM ∅ (empty_subset S)).trans hV) hc 1 1 (fun T hT => (hPM T hT).symm)
    (fun T hT => (if_neg fun h => hc (hT h)).trans (hPM T hT).symm) fun T hT => ?_,
    one_mul, one_mul, cumulant_combine hV hc r V univ fun j _ => hVs j, add_sub_cancel_left]
  rw [one_mul, one_mul, combine, if_pos (mem_insert_self c T), ← h T hT, add_sub_cancel]

/-- **Two elements merged**: moments that differ only on the sets with `a` and `b`, by a
combination of moments with these merged into `c`. -/
theorem cumulant_sub_pair_eq_sum [Fintype κ] {VP VM : Finset ι → K} (hV : VM ∅ = 1)
    {S : Finset ι} {a b c : ι} (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hab : a ≠ b) (r : κ → K)
    (V : κ → Finset ι → K) (hS : ∀ T ⊆ S, VP T = VM T)
    (haS : ∀ T ⊆ S, VP (insert a T) = VM (insert a T))
    (hbS : ∀ T ⊆ S, VP (insert b T) = VM (insert b T))
    (hVs : ∀ j, ∀ T ⊆ S, V j T = VM T)
    (h : ∀ T ⊆ S, VP (insert a (insert b T)) - VM (insert a (insert b T)) =
      ∑ j, r j * V j (insert c T)) :
    cumulant VP (insert a (insert b S)) - cumulant VM (insert a (insert b S)) =
      ∑ j, r j * cumulant (V j) (insert c S) := by
  rw [cumulant_skein_mixed hV 1 (V₀ := combine c VM univ r V) ha hb hc hab hS haS hbS
    (fun T hT => if_neg fun h => hc (hT h)) (fun T hT => ?_), one_mul,
    cumulant_combine hV hc r V univ fun j _ => hVs j]
  rw [one_mul, combine, if_pos (mem_insert_self c T), h T hT]

/-- **One element split**: moments that differ at `a` by a moment with `a` in two parts `a` and `b`
and a combination. -/
theorem cumulant_sub_eq_split_add_sum [Fintype κ] {VP VM V₀ : Finset ι → K} (hV : VM ∅ = 1)
    {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) (r : κ → K)
    (V : κ → Finset ι → K) (hPM : ∀ T ⊆ S, VP T = VM T) (h₀ : ∀ T ⊆ S, V₀ T = VM T)
    (hVs : ∀ j, ∀ T ⊆ S, V j T = VM T)
    (h : ∀ T ⊆ S, VP (insert a T) - VM (insert a T) =
      V₀ (insert a (insert b T)) + ∑ j, r j * V j (insert a T)) :
    cumulant VP (insert a S) - cumulant VM (insert a S) =
      cumulant V₀ (insert a (insert b S)) +
        ∑ U ∈ S.powerset, cumulant V₀ (insert a U) * cumulant V₀ (insert b (S \ U)) +
      ∑ j, r j * cumulant (V j) (insert a S) := by
  let M : Finset ι → K := fun T =>
    if a ∈ T then V₀ (insert a (insert b (T.erase a))) else V₀ T
  have hM : ∀ T ⊆ S, M T = V₀ T := fun T hT => if_neg fun h => ha (hT h)
  have hM' : ∀ T ⊆ S, M (insert a T) = V₀ (insert a (insert b T)) := fun T hT => by
    simp only [M, mem_insert_self, if_true, erase_insert fun h => ha (hT h)]
  rw [← cumulant_merge ((h₀ ∅ (empty_subset S)).trans hV) ha hb ha hab hM hM',
    cumulant_sub_eq_sum (κ := Option κ) hV ha (fun j => j.elim 1 r) (fun j => j.elim M V) hPM
      (fun j T hT => ?_) (fun T hT => ?_), Fintype.sum_option]
  · simp
  · cases j with
    | none => exact (hM T hT).trans (h₀ T hT)
    | some j => exact hVs j T hT
  · rw [Fintype.sum_option, h T hT]
    simp [hM' T hT]

end LMOV.Cumulant
