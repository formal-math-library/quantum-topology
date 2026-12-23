/-
Sequences of maps which compare the foliations of two flat covers.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Height

/-!
# Comparing two flat covers

If `Φ` and `Ψ` stretch two flat covers `D` and `D'` of one space and act in the same way on the
deck transformations, the maps `Φ ^ n ∘ Ψ ^ (-n)` converge for the vertical distance of `D`, and
their limit carries the vertical measure of `D'` to a multiple of that of `D`.  This is the notion
for such a sequence of maps.

* `FurtherTheorems.PseudoAnosov.Approximates`: the notion.

This file contains a helper definition only.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- The maps `T n` stay close to the identity and converge for the vertical distance of `D`; in the
limit they shrink the horizontal segments of `D'` and multiply its vertical lengths by `k`. -/
structure Approximates (D D' : FlatCover G X) (T : ℕ → X → X) (k : ℝ) : Prop where
  pos : 0 < k
  bounded : ∃ K, ∀ n x, vdist D (T n x) x ≤ K
  cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, vdist D (T m x) (T n x) ≤ ε
  hseg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ g a, 0 ≤ a → D'.IsHSeg g (Icc 0 a) →
    vdist D (T n (g 0)) (T n (g a)) ≤ ε
  vseg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ g a, 0 ≤ a → D'.IsVSeg g (Icc 0 a) →
    |vdist D (T n (g 0)) (T n (g a)) - k * a| ≤ ε

end FurtherTheorems.PseudoAnosov
