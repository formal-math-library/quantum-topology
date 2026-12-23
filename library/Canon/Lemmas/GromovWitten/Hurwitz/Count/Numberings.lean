/-
Numberings of the classes of an equivalence relation.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Numberings of classes

The classes of an equivalence relation are numbered by maps onto `{0, …, n - 1}`.  There are `n!`
numberings when there are `n` classes, and none otherwise.

## Main definitions

* `GromovWitten.numberings`: the numberings of the classes.

## Main results

* `GromovWitten.sum_card_numberings`: numberings count once when divided by their number.
* `GromovWitten.sum_card_numbered_graphs`: so do graphs with numbered vertices and edges.
-/

open Finset Function
open scoped Nat

namespace GromovWitten

variable {β : Type*} [Fintype β] [DecidableEq β]

open Classical in
/-- The maps onto `{0, …, n - 1}` whose fibres are the classes. -/
noncomputable def numberings (s : Setoid β) (n : ℕ) : Finset (β → Fin n) :=
  {f | Surjective f ∧ ∀ x y, f x = f y ↔ s x y}

theorem mem_numberings {s : Setoid β} {n : ℕ} {f : β → Fin n} :
    f ∈ numberings s n ↔ Surjective f ∧ ∀ x y, f x = f y ↔ s x y := by
  simp [numberings]

omit [Fintype β] [DecidableEq β] in
/-- The classes of a map onto a type. -/
theorem card_quotient_of_surjective {γ : Type*} {s : Setoid β} {f : β → γ} (hf : Surjective f)
    (h : ∀ x y, f x = f y ↔ s x y) : Nat.card (Quotient s) = Nat.card γ := by
  obtain rfl : Setoid.ker f = s := Setoid.ext fun x y => h x y
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)

/-- There are `n!` numberings of `n` classes. -/
theorem card_numberings (s : Setoid β) (n : ℕ) :
    #(numberings s n) = if Nat.card (Quotient s) = n then n ! else 0 := by
  classical
  split_ifs with h
  · have e : Quotient s ≃ Fin n := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h)
    have hn : n ! = Fintype.card (Quotient s ≃ Fin n) := by
      rw [Fintype.card_equiv e, Fintype.card_congr e, Fintype.card_fin]
    rw [hn, ← card_univ]
    refine (card_bij (fun e _ x => e ⟦x⟧) (fun e _ => mem_numberings.2 ⟨?_, fun x y => ?_⟩)
      (fun e _ e' _ h => ?_) fun f hf => ?_).symm
    · exact e.surjective.comp Quotient.mk_surjective
    · exact e.injective.eq_iff.trans Quotient.eq
    · exact Equiv.ext fun q => Quotient.inductionOn q (congrFun h)
    · obtain ⟨h1, h2⟩ := mem_numberings.1 hf
      refine ⟨.ofBijective (Quotient.lift f fun x y => (h2 x y).2) ⟨fun q q' => ?_, fun i => ?_⟩,
        mem_univ _, rfl⟩
      · exact Quotient.inductionOn₂ q q' fun x y h => Quotient.sound ((h2 x y).1 h)
      · obtain ⟨x, rfl⟩ := h1 i
        exact ⟨⟦x⟧, rfl⟩
  · refine card_eq_zero.2 (eq_empty_of_forall_notMem fun f hf => h ?_)
    obtain ⟨h1, h2⟩ := mem_numberings.1 hf
    rw [card_quotient_of_surjective h1 h2, Nat.card_fin]

/-- Numberings count once when each is divided by their number. -/
theorem sum_card_numberings (K : Type*) [Field K] [CharZero K] {s : Setoid β} {m : ℕ}
    (h : Nat.card (Quotient s) < m) : ∑ n ∈ range m, (#(numberings s n) : K) / n ! = 1 := by
  rw [sum_eq_single_of_mem _ (mem_range.2 h) fun n _ hn => ?_, card_numberings, if_pos rfl,
    div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  rw [card_numberings, if_neg hn.symm, Nat.cast_zero, zero_div]

/-- Numberings of the classes by way of those of smaller classes. -/
theorem card_filter_comp_mem_numberings {s t : Setoid β} (h : t ≤ s) {e : ℕ} {c : β → Fin e}
    (hc : c ∈ numberings t e) (a : ℕ) :
    #{p : Fin e → Fin a | p ∘ c ∈ numberings s a} = #(numberings s a) := by
  obtain ⟨h1, h2⟩ := mem_numberings.1 hc
  refine card_bij (fun p _ => p ∘ c) (fun p hp => (mem_filter.1 hp).2)
    (fun p _ q _ h => h1.injective_comp_right h) fun f hf => ?_
  have hf' : ∀ x, f (surjInv h1 (c x)) = f x := fun x =>
    ((mem_numberings.1 hf).2 _ _).2 (h ((h2 _ _).1 (surjInv_eq h1 _)))
  have hc : (f ∘ surjInv h1) ∘ c = f := funext hf'
  exact ⟨f ∘ surjInv h1, mem_filter.2 ⟨mem_univ _, hc.symm ▸ hf⟩, hc⟩

/-- **Numbered graphs count once** when each is divided by the number of its numberings: the edges
are the classes of `t`, and the vertices of the two kinds those of `s₁` and `s₂`. -/
theorem sum_card_numbered_graphs (K : Type*) [Field K] [CharZero K] {t s₁ s₂ : Setoid β}
    (h₁ : t ≤ s₁) (h₂ : t ≤ s₂) {d : ℕ} (hd : Nat.card β ≤ d) :
    ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
      (∑ c ∈ numberings t e, #{f : Fin e → Fin a × Fin b | Prod.fst ∘ f ∘ c ∈ numberings s₁ a ∧
        Prod.snd ∘ f ∘ c ∈ numberings s₂ b} : K) / (a ! * b ! * e ! : ℕ) = 1 := by
  have hcard {s : Setoid β} (h : t ≤ s) : Nat.card (Quotient s) ≤ Nat.card (Quotient t) :=
    Nat.card_le_card_of_surjective (Quotient.map' id h) fun q =>
      Quotient.inductionOn q fun x => ⟨⟦x⟧, rfl⟩
  have hprod {e : ℕ} {c : β → Fin e} (hc : c ∈ numberings t e) (a b : ℕ) :
      #{f : Fin e → Fin a × Fin b | Prod.fst ∘ f ∘ c ∈ numberings s₁ a ∧
        Prod.snd ∘ f ∘ c ∈ numberings s₂ b} = #(numberings s₁ a) * #(numberings s₂ b) := by
    rw [← card_filter_comp_mem_numberings h₁ hc, ← card_filter_comp_mem_numberings h₂ hc,
      ← card_product]
    exact card_equiv (Equiv.arrowProdEquivProdArrow _ _ _) fun f => by simp; rfl
  have hsum {e : ℕ} : ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
      (∑ c ∈ numberings t e, #{f : Fin e → Fin a × Fin b | Prod.fst ∘ f ∘ c ∈ numberings s₁ a ∧
        Prod.snd ∘ f ∘ c ∈ numberings s₂ b} : K) / (a ! * b ! * e ! : ℕ) =
      #(numberings t e) / e ! := by
    by_cases h : Nat.card (Quotient t) = e
    · have h1 := sum_card_numberings K (s := s₁) (m := e + 2) (by have := hcard h₁; omega)
      have h2 := sum_card_numberings K (s := s₂) (m := e + 2) (by have := hcard h₂; omega)
      have h3 := congrArg₂ (· * ·) h1 h2
      rw [sum_mul_sum, mul_one] at h3
      rw [← mul_one (_ / _ : K), ← h3]
      simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [sum_congr rfl fun c hc => congrArg Nat.cast (hprod hc a b), sum_const, nsmul_eq_mul]
      push_cast
      ring
    · have h0 : numberings t e = ∅ := by rw [← card_eq_zero, card_numberings, if_neg h]
      simp [h0]
  rw [sum_congr rfl fun e _ => hsum]
  exact sum_card_numberings K ((Nat.lt_succ_of_le ((Nat.card_le_card_of_surjective _
    Quotient.mk_surjective).trans hd)))

end GromovWitten
