/-
Pairs of families of circles whose null combinations are even.
-/
import Canon.Lemmas.Topology.CircleDegree

/-!
# Even pairs of families of circles

The boundary of a periodic domain of a Heegaard diagram is a combination of the lower and upper
circles that is null in homology.  If each of its two sums of coefficients is even, then a sign
that is the same for all lower circles, and one that is the same for all upper circles, drop out
along the boundary.

## Main definition

* `FloerTheory.TorsionNonvanishing.IsEvenPair`: in each null combination of two families of circles
  the coefficients of each family have an even sum.
-/

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- Two families of circles are an *even pair* if in each combination of them that turns no map to
the circle in total the coefficients of each family have an even sum. -/
def IsEvenPair {S : Type} [TopologicalSpace S] {g : ℕ} (a b : Fin g → Circle → S) : Prop :=
  ∀ (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) (x y : Fin g → ℤ),
    (∀ u : C(S, Circle), ∑ i, x i * Circle.degree (u.comp ⟨a i, ha i⟩) +
      ∑ i, y i * Circle.degree (u.comp ⟨b i, hb i⟩) = 0) → Even (∑ i, x i) ∧ Even (∑ i, y i)

/-- The order of the two families does not matter. -/
theorem IsEvenPair.symm {S : Type} [TopologicalSpace S] {g : ℕ} {a b : Fin g → Circle → S}
    (h : IsEvenPair a b) : IsEvenPair b a :=
  fun hb ha x y hxy => (h ha hb y x fun u => (add_comm _ _).trans (hxy u)).symm

end FloerTheory.TorsionNonvanishing

end
