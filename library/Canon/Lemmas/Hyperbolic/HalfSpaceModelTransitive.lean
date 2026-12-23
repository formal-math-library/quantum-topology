/-
The isometries of the upper half-space model act transitively, and no point is isolated.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry

/-!
# Transitivity of the isometries of the upper half-space model

* `Hyperbolic.HalfSpaceModel.instIsPretransitive`: the group of isometries of the upper
  half-space `Uⁿ⁺¹` with its hyperbolic distance acts transitively.
* `Hyperbolic.HalfSpaceModel.not_isOpen_singleton`: no point of the upper half-space is an open
  set.
-/

open Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The group of isometries of hyperbolic space acts transitively: a dilation followed by a
translation parallel to the boundary moves a given point to any other. -/
instance instIsPretransitive :
    MulAction.IsPretransitive (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (HalfSpaceModel n) := by
  refine ⟨fun x y => ?_⟩
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have hc : 0 < y.height / x.height := div_pos hy hx
  have ha : (y.1 - (y.height / x.height) • x.1) (Fin.last n) = 0 := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change y.height - y.height / x.height * x.height = 0
    rw [div_mul_cancel₀ _ hx.ne', sub_self]
  refine ⟨(dilation (y.height / x.height) hc).trans (translation _ ha), Subtype.ext ?_⟩
  change (y.height / x.height) • x.1 + (y.1 - (y.height / x.height) • x.1) = y.1
  rw [add_sub_cancel]

/-- No point of the upper half-space is an open set. -/
theorem not_isOpen_singleton (x : HalfSpaceModel n) : ¬ IsOpen ({x} : Set (HalfSpaceModel n)) := by
  intro h
  have h1 : IsOpen ({x.1} : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have h2 := isOpenEmbedding_val.isOpenMap _ h
    have h3 : (Subtype.val '' ({x} : Set (HalfSpaceModel n)) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) = {x.1} := Set.image_singleton
    rwa [h3] at h2
  have : (𝓝[≠] x.1).NeBot := Module.punctured_nhds_neBot ℝ _ x.1
  exact _root_.not_isOpen_singleton x.1 h1

end Hyperbolic.HalfSpaceModel

end
