/-
The partial Kauffman states of a minimum among the generators of the iterated product.
-/
import Canon.Lemmas.BorderedKnot.MinimumBimodule

/-!
# The partial Kauffman states of a minimum in the iterated product

The iterated product that gives a minimum has a generator over each of its partial Kauffman states,
with the same states on either side and with both gradings zero: the contributions of the two
crossings of a step cancel there.

## Main results

* `FurtherTheory.exists_inclusion_minimumOver`: the inclusion.
-/

namespace FurtherTheory

open BorderedKnot MinimumStack

variable {m k : ℕ} {S₂ : Finset ℕ}

/-- The generators of the model of a minimum are among those of the iterated product, with their
states on either side and their gradings. -/
theorem exists_inclusion_minimumOver : ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S : Finset ℕ,
    (c ∈ S ↔ c + 1 ∉ S) →
      ∃ i : (reducedMinimumOver m k S₂ c S).Gen → (minimumOver m k S₂ c S).Gen,
        Function.Injective i ∧ ∀ g,
          (minimumOver m k S₂ c S).left (i g) = (reducedMinimumOver m k S₂ c S).left g ∧
          (minimumOver m k S₂ c S).right (i g) = (reducedMinimumOver m k S₂ c S).right g ∧
          (minimumOver m k S₂ c S).maslov (i g) = (reducedMinimumOver m k S₂ c S).maslov g ∧
          (minimumOver m k S₂ c S).alexander (i g) = (reducedMinimumOver m k S₂ c S).alexander g := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have e : minimumOver m k S₂ (0 + 1) S = reducedMinimumOver m k S₂ (0 + 1) S := by
        simp only [minimumOver, reducedMinimumOver, reducedMinimumOp]
      rw [e]
      exact ⟨id, fun _ _ h => h, fun g => ⟨rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨j, -, hj⟩ := ih hp (by omega) (innerPoints p S) (innerPoints_legs hone)
      have e : minimumOver m k S₂ (p + 1) S =
          MinimumStack.stack (minimumOver m k S₂ p (innerPoints p S)) := by
        obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
        simp only [minimumOver]
      rw [e]
      choose g hg ht using fun x : (reducedMinimumOver m k S₂ (p + 1) S).Gen =>
        exists_unpaired (S := S) (f := reducedMinimumOp m k S₂ p (innerPoints p S)) hp x.1 x.2
      refine ⟨fun x => ⟨(⟨(j (g x).1.1.1.1, (g x).1.1.1.2), (hj _).2.1.trans (g x).1.1.2⟩,
        (g x).1.2), (g x).2⟩, fun x y h => Subtype.ext ?_, fun x => ⟨?_, ht x, ?_, ?_⟩⟩
      · rw [← ht x, ← ht y]
        exact congrArg (fun h => CrossingState.upper h.1.2) h
      · have h : ∀ (y z : IdemState m k) (hy : IsPreferred m (p + 1) y.1)
            (hz : IsPreferred m (p + 1) z.1), y = z → belowMinimum y hy = belowMinimum z hz := by
          rintro y _ _ _ rfl
          rfl
        exact (hj _).1.trans ((left_unpaired hp hm (hg x)).trans (h _ _ _ x.2 (ht x)))
      · exact (congrArg (· + _ + _) (hj _).2.2.1).trans (unpaired_gradings hone (hg x)).1
      · exact (congrArg (· + _ + _) (hj _).2.2.2).trans (unpaired_gradings hone (hg x)).2

end FurtherTheory
