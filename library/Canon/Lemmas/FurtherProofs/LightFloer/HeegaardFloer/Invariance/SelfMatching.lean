/-
Lemmas of `SelfMatching`, with lighter imports.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Independence of the path on one diagram

The lemmas of `HeegaardFloer.Invariance.Proofs.SelfMatching`
that the proofs of the Floer groups use.

## Main results

* `HeegaardFloer.bddBelow_levels_of_neg_one_notMem'`
-/

open scoped Manifold ContDiff Polynomial ENNReal

open Set

noncomputable section

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

variable {D}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The levels of hat and `+` are bounded below. -/
theorem bddBelow_levels_of_neg_one_notMem' {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    BddBelow f.levels := by
  rcases f.levels_eq with h | h | h | h
  · exact h ▸ bddBelow_singleton
  · exact h ▸ bddBelow_Ici
  · exact absurd (show (-1 : ℤ) ∈ f.levels by rw [h]; exact mem_Iio.2 (by norm_num)) hf
  · exact absurd (show (-1 : ℤ) ∈ f.levels by rw [h]; trivial) hf

end HeegaardFloer
