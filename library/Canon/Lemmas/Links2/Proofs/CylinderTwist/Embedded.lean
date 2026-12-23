import Canon.Lemmas.Links2.Proofs.CylinderTwist.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist

/-!
# Full twists in an embedded cylinder

An embedding of `ℝ³` in a space carries the full twists of `ℝ³` in the vertical cylinder to full
twists of the space. In the proofs this defines the twists of the space; they are the official ones
in the image of the cylinder.

## Main results

* `Published2.Links.CylinderTwist.twist_eq_cylinderTwist`: the twists agree.
-/

open Metric Set Topology Published2.CylinderTwist

namespace Published2.Links.CylinderTwist

/-- The map with which the official full twists in the image of the vertical cylinder are defined is
the map of the proofs, for every open embedding `φ` of `ℝ³` in a topological space. -/
theorem twistMap_eq_cylinderTwist {X : Type*} [TopologicalSpace X]
    {φ : EuclideanSpace ℝ (Fin 3) → X} (hφ : IsOpenEmbedding φ) (k : ℤ) :
    twistMap (hφ.comp isCylinder_cylinder.isOpenEmbedding) Real.smoothTransition k =
      Canon.cylinderTwist φ k := by
  funext y
  by_cases hy : y ∈ range φ
  · obtain ⟨q, rfl⟩ := hy
    rw [Canon.cylinderTwist_apply hφ.injective, ← twistMap_eq_fullTwist]
    by_cases h : q ∈ cylinder '' (ball 0 1 ×ˢ univ)
    · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
      rw [twistMap_apply _ (mem_ball_zero_iff.1 hp)]
      exact twistMap_apply _ (mem_ball_zero_iff.1 hp)
    · rw [twistMap_of_notMem _ h, twistMap_of_notMem]
      rwa [image_comp, hφ.injective.mem_set_image]
  · rw [twistMap_of_notMem _ fun ⟨p, _, h⟩ => hy ⟨_, h⟩]
    exact (Function.extend_apply' (φ ∘ Canon.fullTwist k) id y hy).symm

/-- **The twists agree** for every open embedding `φ` of `ℝ³` in a Hausdorff space: the official
full twists in the image of the vertical cylinder under `φ` are those of the proofs. -/
theorem twist_eq_cylinderTwist {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : EuclideanSpace ℝ (Fin 3) → X} (hφ : IsOpenEmbedding φ) (k : ℤ)
    (y : ↥((φ ∘ cylinder) '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ) :
    (twist (hφ.comp isCylinder_cylinder.isOpenEmbedding) isProfile_smoothTransition k y : X) =
      Canon.cylinderTwist φ k y :=
  congrFun (twistMap_eq_cylinderTwist hφ k) y

end Published2.Links.CylinderTwist
