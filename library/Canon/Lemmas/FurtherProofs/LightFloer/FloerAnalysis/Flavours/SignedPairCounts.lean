/-
Lemmas of `SignedPairCounts`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.PairCounts

/-!
# Weighted composable pairs

The lemmas of `FloerAnalysis.Flavours.SignedPairCounts` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.DiscLevels.nonempty_of_weightCount_ne_zero'`
* `FloerAnalysis.DiscLevels.weightCount'`
-/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.DiscLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {R : Type*} [CommRing R]

/-- The sum of the weights of the points of multiplicity `n`. -/
def weightCount' {A : Gen α β → Gen α β → Type*} (f : ∀ x y, A x y → Cls α β x y)
    (w : ∀ x y, A x y → R) (z : S) (x y : Gen α β) (n : ℤ) : R :=
  ∑ᶠ a : Counted f z x y n, w x y a.1

variable {z : S} {A B A' B' : Gen α β → Gen α β → Type*}
  {f : ∀ x y, A x y → Cls α β x y} {g : ∀ x y, B x y → Cls α β x y}
  {f' : ∀ x y, A' x y → Cls α β x y} {g' : ∀ x y, B' x y → Cls α β x y}
  {wA : ∀ x y, A x y → R} {wB : ∀ x y, B x y → R}
  {wA' : ∀ x y, A' x y → R} {wB' : ∀ x y, B' x y → R}

omit [RiemannSurface S] [Nonempty S] in
/-- A multiplicity with a weighted count that is not zero has a point. -/
theorem nonempty_of_weightCount_ne_zero' {x y : Gen α β} {n : ℤ}
    (h : weightCount' f wA z x y n ≠ 0) : Nonempty (Counted f z x y n) := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  exact h (finsum_of_isEmpty _)

end FloerAnalysis.DiscLevels
