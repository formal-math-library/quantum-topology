/-
From even owners to pairings of sampled chains.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.EvenOwners
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CoverComposition

/-!
# Pairings from even owners

Sampled chains give paired chains in two steps: moves at rims and at corners of the curve after
an even refinement give owners with evenly many vertices in every piece, and an odd refinement with
bumps on flat spots then pairs all vertices off the curve.

## Main definitions

* `FloerLinks.Lattice.HasEvenOwnedChain`, `FloerLinks.Lattice.EvenOwnersExist`
* `FloerLinks.Lattice.EvenOwnersPair`

## Main results

* `FloerLinks.Lattice.pairingsExist`
-/

noncomputable section

open Grid.Cubical
open scoped Manifold
open FloerLinks.Detection

namespace FloerLinks.Lattice

/-- A sampled chain in the class of the link has even owners, and `c` is the count of its first
level. -/
def HasEvenOwnedChain {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : ℚ) :
    Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι),
    HasCurveClass a.S a.next L ∧ IsSampledChain lo hi a.S a.next sq a.τ a.lev ∧ a.S.Nonempty ∧
      HasEvenOwners a.S a.next sq a.τ ∧ firstLevelCount a.S sq a.lev = c

/-- Sampled chains give chains with even owners, after refinements and moves that keep the
class and the count of the first level. -/
def EvenOwnersExist : Prop :=
  ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ι : Type) [Fintype ι] (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι),
    IsSampledChain lo hi a.S a.next sq a.τ a.lev → a.S.Nonempty →
      HasCurveClass a.S a.next L → HasEvenOwnedChain L (firstLevelCount a.S sq a.lev)

/-- Sampled chains with even owners give paired chains, after refinements and bumps that keep
the class and the count of the first level. -/
def EvenOwnersPair : Prop :=
  ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ι : Type) [Fintype ι] (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι),
    IsSampledChain lo hi a.S a.next sq a.τ a.lev → a.S.Nonempty →
      HasCurveClass a.S a.next L → HasEvenOwners a.S a.next sq a.τ →
        HasPairedChain L (firstLevelCount a.S sq a.lev)

/-- **Sampled chains have pairings**, granted even owners and their pairings. -/
theorem pairingsExist (hown : EvenOwnersExist) (hpair : EvenOwnersPair) : PairingsExist := by
  intro n L ι _ lo hi sq a h hS hL
  obtain ⟨ι', _, lo', hi', sq', a', hL', h', hS', heven, hcount⟩ := hown L ι lo hi sq a h hS hL
  exact hcount ▸ hpair L ι' lo' hi' sq' a' h' hS' hL' heven

end FloerLinks.Lattice

end
