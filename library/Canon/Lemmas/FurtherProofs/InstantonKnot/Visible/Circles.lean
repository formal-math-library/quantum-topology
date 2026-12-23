/-
Closed curves in three-manifolds and the parity of maps to the circle along them.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Closed curves in three-manifolds

The bundle of instanton homology is given by a closed curve, a finite union of disjoint smooth
circles.  A map to the circle is odd on it when its degrees along the circles have an odd sum.  Then
the curve crosses each transverse fibre an odd number of times.

## Main definitions

* `FurtherProofs.InstantonKnot.IsCircles`
* `FurtherProofs.InstantonKnot.IsLocalCurve`
* `FurtherProofs.InstantonKnot.IsOdd`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The set `w` is the union of the disjoint smooth circles `c`. -/
structure IsCircles (w : Set N) {n : ℕ} (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) : Prop where
  isEmbedding : ∀ k, IsEmbedding (c k)
  pairwise_disjoint : Pairwise fun k l => Disjoint (range (c k)) (range (c l))
  eq_iUnion : w = ⋃ k, range (c k)
  mfderiv_ne_zero : ∀ k (t : ℝ),
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) ≠ 0

/-- Next to each of its points the set `w` is the zero set of a submersion to the plane. -/
def IsLocalCurve (w : Set N) : Prop :=
  ∀ x ∈ w, ∃ f : N → ℝ × ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ f x ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f x) ∧ ∀ᶠ y in 𝓝 x, y ∈ w ↔ f y = 0

/-- The curve `w` is odd on the fibres of the map `E` to the circle. -/
def IsOdd (w : Set N) (E : N → ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) (m : Fin n → ℤ), IsCircles w c ∧
    (∀ k, HasDegree E (fun t => c k (Circle.exp (2 * Real.pi * t))) (m k)) ∧ Odd (∑ k, m k)

end FurtherProofs.InstantonKnot
