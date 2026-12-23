/-
The colouring count as the number of closed choices at the letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylCountRules
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylLevels
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The count of closed choices

The entries of the product of the letter matrices count the choices from one level to another
without two equal values at a letter, so the trace counts the closed choices.

* `GlFoam.Vinyl.card_choices`: the entries of the product.
* `GlFoam.Vinyl.card_closedChoices`: the trace.
-/

namespace GlFoam

namespace Vinyl

variable {N k : ℕ}

/-- The choices from the level `y` to the level `z` without equal values at a letter. -/
abbrev ChoiceBetween (v : List ℕ) (y z : Fin k → Fin N) : Type :=
  {bs : List Bool // bs.length = v.length ∧ bottomLevel v y bs = z ∧ ¬ HasEqualLetter v y bs}

instance (v : List ℕ) (y z : Fin k → Fin N) : Finite (ChoiceBetween v y z) :=
  ((List.finite_length_eq Bool v.length).subset fun _ h => h.1).to_subtype

/-- **The entries of the product of the letter matrices count choices.** -/
theorem card_choices : ∀ (v : List ℕ), (∀ x ∈ v, x + 1 < k) → ∀ y z : Fin k → Fin N,
    Nat.card (ChoiceBetween v y z) = (v.map (letterMatrix N k)).prod y z
  | [], _, y, z => by
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs with h
    · have : Unique (ChoiceBetween [] y z) :=
        ⟨⟨⟨[], rfl, h, id⟩⟩, fun b => Subtype.ext (List.length_eq_zero_iff.1 b.2.1)⟩
      exact Nat.card_unique
    · have : IsEmpty (ChoiceBetween [] y z) := ⟨fun b => h b.2.2.1⟩
      exact Nat.card_of_isEmpty
  | a :: v, hv, y, z => by
    have ha := hv a List.mem_cons_self
    have ih := card_choices v fun x hx => hv x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.prod_cons, letterMatrix_mul_apply ha]
    split_ifs with he
    · have : IsEmpty (ChoiceBetween (a :: v) y z) := ⟨fun b => b.2.2.2 (.inl ⟨ha, he⟩)⟩
      exact Nat.card_of_isEmpty
    · rw [← ih, ← ih, ← Nat.card_sum]
      have hf : crossLevel a false y = y := by simp [crossLevel, ha]
      have ht : crossLevel a true y = y ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
        simp [crossLevel, ha]
      let g : ChoiceBetween v y z ⊕ ChoiceBetween v
          (y ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) z → ChoiceBetween (a :: v) y z :=
        Sum.elim
          (fun b => ⟨false :: b.1, by simp [b.2.1], by simp [bottomLevel, hf, b.2.2.1], by
            rintro (⟨_, h⟩ | h)
            · exact he h
            · exact b.2.2.2 (by simpa [hf] using h)⟩)
          fun b => ⟨true :: b.1, by simp [b.2.1], by simp [bottomLevel, ht, b.2.2.1], by
            rintro (⟨_, h⟩ | h)
            · exact he h
            · exact b.2.2.2 (by simpa [ht] using h)⟩
      refine (Nat.card_eq_of_bijective g ⟨?_, ?_⟩).symm
      · rintro (⟨b, _⟩ | ⟨b, _⟩) (⟨b', _⟩ | ⟨b', _⟩) h <;>
          simp [g, Subtype.ext_iff] at h ⊢ <;> exact h
      · rintro ⟨bs, hl, hb, hn⟩
        obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' :=
          List.exists_cons_of_length_eq_add_one hl
        simp only [bottomLevel, HasEqualLetter, List.headD_cons, List.tail_cons, not_or] at hb hn
        cases b
        · exact ⟨.inl ⟨bs, by simpa using hl, by rwa [← hf], by rw [← hf]; exact hn.2⟩, rfl⟩
        · exact ⟨.inr ⟨bs, by simpa using hl, by rwa [← ht], by rw [← ht]; exact hn.2⟩, rfl⟩

/-- **The colouring count is the number of closed choices.** -/
theorem card_closedChoices (v : List ℕ) (hv : ∀ x ∈ v, x + 1 < k) :
    Nat.card {p : (Fin k → Fin N) × List Bool // p.2.length = v.length ∧
      bottomLevel v p.1 p.2 = p.1 ∧ ¬ HasEqualLetter v p.1 p.2} = vinylCount N k v := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (y : Fin k → Fin N) bs =>
    bs.length = v.length ∧ bottomLevel v y bs = y ∧ ¬ HasEqualLetter v y bs), Nat.card_sigma]
  exact Finset.sum_congr rfl fun y _ => card_choices v hv y y

end Vinyl

end GlFoam
