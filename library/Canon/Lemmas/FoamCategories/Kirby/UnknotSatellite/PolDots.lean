/-
Dots on parallel strands in the polynomial representation.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotCabling

/-!
# Dots in the polynomial representation

In the polynomial representation a dot on a strand adds the strand to a subset, so every monomial
comes from the empty subset by dots, and dots take it to the full subset.

## Main results

* `FoamCat.ShiftedDottedTL.exists_dots`: dots on the strands of a subset.
-/

open CategoryTheory

noncomputable section

namespace FoamCat

open DottedTL

variable {k : Type} [Field k]

/-- A dot on a strand moves the strand out of a subset. -/
theorem DottedTL.flat_dot : ∀ {n : ℕ} (a b : ℕ) (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = n) (i : Fin n) (_ : (i : ℕ) = a)
    (F : (pol k).obj (DottedTL.obj k n)) (y : Fin n → Bool),
    flat n ((pol k).map (DottedTL.gen .dot a b hn hm) F) y =
      if y i then flat n F (Function.update y i false) else 0
  | 0, _, _, _, _, i, _, _, _ => i.elim0
  | n + 1, 0, b, hn, hm, i, hi, F, y => by
    obtain rfl : i = 0 := Fin.ext hi
    rw [flat_succ, flat_succ, slice_dot_zero, Fin.tail_update_zero, Function.update_self]
    split_ifs
    · rfl
    · rw [map_zero]; rfl
  | n + 1, a + 1, b, hn, hm, i, hi, F, y => by
    obtain ⟨i, rfl⟩ : ∃ j : Fin n, i = j.succ := ⟨⟨a, by omega⟩, Fin.ext hi⟩
    have hn' : a + DottedTLGen.dot.dom + b = n := by omega
    have hm' : a + DottedTLGen.dot.cod + b = n := by omega
    rw [flat_succ, flat_succ, slice_gen_succ .dot a b hn' hm',
      flat_dot a b hn' hm' i (by simpa using hi), Fin.tail_update_succ]
    rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    rfl

/-- Dots on the strands of a subset. -/
theorem ShiftedDottedTL.exists_dots {n : ℕ} (s : Finset (Fin n)) {t u : ℤ}
    (hu : u = t - 2 * s.card) : ∃ f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k u n,
      ∀ (F : (pol k).obj (DottedTL.obj k n)) (y : Fin n → Bool), flat n ((pol k).map f.1 F) y =
        if ∀ i ∈ s, y i then flat n F (fun i => y i && i ∉ s) else 0 := by
  induction s using Finset.induction generalizing t with
  | empty =>
    obtain rfl : u = t := by simpa using hu
    refine ⟨𝟙 _, fun F y => ?_⟩
    refine (congrArg (fun G : (pol k).obj (DottedTL.obj k n) ⟶ _ => flat n (G F) y)
      ((pol k).map_id _)).trans ?_
    simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hu
    obtain ⟨f, hf⟩ := ih (t := t - 2) (by push_cast at hu; omega)
    have hn : (a : ℕ) + DottedTLGen.dot.dom + (n - 1 - a) = n := by
      simp only [DottedTLGen.dom]
      omega
    refine ⟨ShiftedDottedTL.gen .dot a (n - 1 - a) hn hn (by simp [DottedTLGen.degree]) ≫ f,
      fun F y => ?_⟩
    refine (congrArg (fun G : (pol k).obj (DottedTL.obj k n) ⟶ _ => flat n (G F) y)
      ((pol k).map_comp _ _)).trans ((hf _ y).trans ?_)
    refine (if_congr Iff.rfl (flat_dot a _ hn hn a rfl F _) rfl).trans ?_
    have e : Function.update (fun i => y i && decide (i ∉ s)) a false =
        fun i => y i && decide (i ∉ insert a s) := funext fun i => by
      rcases eq_or_ne i a with rfl | h
      · simp
      · simp [h]
    simp only [e, Finset.forall_mem_insert, ha]
    by_cases h₁ : y a = true <;> by_cases h₂ : ∀ i ∈ s, y i = true <;> simp [h₁, h₂]

end FoamCat

end
