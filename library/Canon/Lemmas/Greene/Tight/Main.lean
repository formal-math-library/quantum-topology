/-
The standard bases with a tight vector.
-/
import Canon.Lemmas.Greene.Tight.Bridge
import Canon.Lemmas.Greene.Tight.Eight
import Canon.Lemmas.Greene.Tight.BreakableMany
import Canon.Lemmas.Greene.Tight.BreakableOne

/-!
# The standard bases with a tight vector

Section 8 of Greene's paper on the lens space realisation problem: if the lattice orthogonal to a
changemaker with a tight index is isometric to a sum of linear lattices, then the supports of the
standard basis have one of the shapes listed in `Tight.IsTightShape`.

## Main statements

* `Greene.Tight.IsTightGraph.isTightShape`: the statement for the pairing graph.
* `Greene.Tight.isTightShape`: the statement for the changemaker.
-/

namespace Greene.Tight

open Finset Gappy

/-- The supports underlying a graph as in `Tight.IsTightGraph` have one of the shapes of
Section 8. -/
theorem IsTightGraph.isTightShape {supp : ℕ → Finset ℕ} {t n : ℕ} {Adj : ℕ → ℕ → Prop}
    {In : ℕ → Prop} (G : IsTightGraph supp t n Adj In) : IsTightShape supp t n := by
  classical
  by_cases hex : ∃ i, 1 ≤ i ∧ i < t ∧ Heavy supp i
  · exact Or.inl (G.isEightShape hex)
  have hn := G.le
  have hsmall : ∀ i, 1 ≤ i → i < t → supp i = {i - 1} := fun i h1 h2 =>
    (G.small_or_heavy ⟨h1, by omega, h2.ne⟩).resolve_right fun h => hex ⟨i, h1, h2, h⟩
  by_cases hI : ∀ i, ¬ In i
  · exact Or.inr (Or.inl (G.isExpandedShape hsmall hI))
  obtain ⟨i, hi⟩ := not_forall_not.1 hI
  have hmin : ∀ x, x < Nat.find ⟨i, hi⟩ → ¬ In x := fun x hx => Nat.find_min _ hx
  have hg : In (Nat.find ⟨i, hi⟩) := Nat.find_spec ⟨i, hi⟩
  rcases eq_or_lt_of_le G.one_le with rfl | ht
  · exact Or.inr (Or.inr ((G.isBreakableShape_one hg hmin).imp_right Or.inl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (G.isBreakableShape₃ hsmall ht hg hmin))))

/-- **Greene, Section 8**: the standard basis of a changemaker with a tight index whose orthogonal
lattice is isometric to a sum of linear lattices has one of the listed shapes. -/
theorem isTightShape {n : ℕ} {σ : Fin (n + 1) → ℤ} (M : LinearModel σ) (h : IsChangemaker σ)
    (T : Idx n) (hT : IsTightAt σ T) :
    IsTightShape (supports σ) ((T : Fin (n + 1)) : ℕ) n :=
  (isTightGraph M h T hT).isTightShape

end Greene.Tight
