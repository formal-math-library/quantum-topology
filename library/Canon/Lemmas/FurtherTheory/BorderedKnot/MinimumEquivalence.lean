/-
The model of a minimum on preferred states is homotopy equivalent to the iterated product.
-/
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.MinimumBimodule
import Canon.Lemmas.FurtherTheory.BorderedKnot.BoxMorphisms
import Canon.Lemmas.FurtherTheory.BorderedKnot.CancelledEquivalence

/-!
# The two descriptions of a minimum

By induction on the position: the model at `p + 1` is what remains of the model at `p` with two
crossings above it after pairs are cancelled, cancelling pairs is a homotopy equivalence, and so is
the box tensor product of one with the two crossings.

## Main results

* `FurtherTheory.minimum_homotopyEquivalent`: the model of a minimum on preferred states and the
  iterated box tensor product.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations MinimumStack

attribute [local instance] Classical.propDecidable

variable {m k p : ℕ} {S S₂ : Finset ℕ}

/-- Two crossings above a minimum respect homotopy equivalence. -/
theorem DAHomotopyEquivalent.stack {M M' : DAOperations (m - 2) (k - 1) S₂ m k (innerPoints p S)}
    (h : DAHomotopyEquivalent M M') (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) :
    DAHomotopyEquivalent (MinimumStack.stack M) (MinimumStack.stack M') := by
  have hr : ∀ i, RunsThrough m m (crossingArcs i) := fun i =>
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  exact (h.box positiveCrossing_isDABimodule (positiveCrossing_isGradedBy (by omega) hm)
    (hr (p + 1))).box positiveCrossing_isDABimodule (positiveCrossing_isGradedBy hp (by omega))
      (hr p)

/-- The next minimum is homotopy equivalent to the minimum before it with two crossings above. -/
theorem nextMinimum_homotopyEquivalent
    {f : {z : IdemState m k // IsPreferred m p z.1} → List (PureElement m k (innerPoints p S)) →
      {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}
    (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S)
    (hM : (inner S f).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) :
    DAHomotopyEquivalent (nextMinimum (inner S f)) (MinimumStack.stack (inner S f)) := by
  have hX := stack_isDABimodule hp hm positiveCrossing_isDABimodule positiveCrossing_isDABimodule hM
  have hP := isCancellable hp hm hM hX hflat hswap
  let e := Equiv.ofBijective _ (nextGen_bijective (f := f) (S := S) hp hm)
  have hN := nextMinimum_laws hp hm hone positiveCrossing_isDABimodule
    positiveCrossing_isDABimodule hM hflat hswap
  refine (DAHomotopyEquivalent.of_equiv (hP.isDABimodule_cancel hX) hN.1 e (fun g => ?_)
    (fun g => rfl) (fun g => ?_) (fun g => ?_) fun g as h =>
      nextMinimum_op hp hm g h as).symm.trans (.cancel hP hX)
  · exact (left_unpaired hp hm ((isUnpaired_iff hp hm g.1).1 g.2)).symm
  · exact (unpaired_gradings hone ((isUnpaired_iff hp hm g.1).1 g.2)).1.symm
  · exact (unpaired_gradings hone ((isUnpaired_iff hp hm g.1).1 g.2)).2.symm

/-- The model of a minimum on preferred states is homotopy equivalent to the iterated box tensor
product. -/
theorem minimum_homotopyEquivalent : ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m →
    (c ∈ S ↔ c + 1 ∉ S) → DAHomotopyEquivalent (reducedMinimumOver m k (minimumPoints c S) c S)
      (minimum m k c S) := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have h := minimum_one_isDABimodule (k := k) hS hm hone
      have e : minimum m k 1 S = reducedMinimumOver m k (minimumPoints 1 S) 1 S := by
        simp only [minimum, minimumOver, reducedMinimumOver, reducedMinimumOp]
      show DAHomotopyEquivalent _ (minimum m k 1 S)
      rw [e]
      exact .refl h
    · have h := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
        (innerPoints_legs hone)
      obtain ⟨h1, h2, h3⟩ := minimum_laws (k := k) (fun _ _ _ _ => positiveCrossing_isDABimodule)
        p hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm) (innerPoints_legs hone)
      have e : minimum m k (p + 1) S = MinimumStack.stack
          (minimumOver m k (minimumPoints (p + 1) S) p (innerPoints p S)) := by
        obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
        simp only [minimum, minimumOver]
      unfold minimum at h
      rw [minimumPoints_innerPoints] at h h1 h2 h3
      rw [e, minimum_succ p hp]
      refine DAHomotopyEquivalent.trans ?_ (h.stack hp hm)
      obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
      rw [hf] at h1 h2 h3 ⊢
      exact nextMinimum_homotopyEquivalent hp hm hone h1 h2 h3

end FurtherTheory
