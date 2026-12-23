/-
Homology cobordism read backwards.
-/
import Canon.Manifold.HomologyCobordant
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# The reversed homology cobordism

Exchanging the ends and reversing the orientation of the four-manifold makes a homology cobordism
from the second manifold to the first, so a map in one direction for every cobordism gives maps in
both.

## Main results

* `FloerTheory.InvolutiveCobordism.areHomologyCobordant_symm`: symmetry.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

namespace FloerTheory.InvolutiveCobordism

variable {R : Type} [CommRing R] {n : ℕ}
  {Y₀ : Type} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀]
  {Y₁ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁]
  {o₀ : Manifold.Orientation (𝓡 n) Y₀} {o₁ : Manifold.Orientation (𝓡 n) Y₁}

/-- Homology cobordism is symmetric. -/
theorem areHomologyCobordant_symm (h : Manifold.AreHomologyCobordant R o₀ o₁) :
    Manifold.AreHomologyCobordant R o₁ o₀ := by
  obtain ⟨W, _, _, _, _, _, oW, j, ⟨hj, hb⟩, hk⟩ := h
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, -oW,
    j.comp ⟨Sum.swap, continuous_sum_swap⟩, ⟨hj.comp ContMDiff.swap, ?_⟩,
    fun k => ⟨(hk k).2, (hk k).1⟩⟩
  have h1 := hb.comp_sumSwap.neg
  rwa [Manifold.Orientation.neg_sum, Manifold.Orientation.neg_neg] at h1

end FloerTheory.InvolutiveCobordism
