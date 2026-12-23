/-
Tame discs in the ball as zeros of functions.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Sides

/-!
# Levels of a tame disc

A tame disc consists of the zeros of a function on the ball, which is positive on one side of the
disc and negative on the other.  Neither the disc nor one of its sides falls apart when points of
the sphere are taken out, because the same holds for convex sets.

## Main results

* `FurtherNotions.SpanningDiscs.exists_level`: this function.
-/

open FurtherTheory.TameDisc Metric Set Topology

namespace FurtherNotions.SpanningDiscs

/-- A convex part of the unit ball stays convex when points of the sphere are taken out. -/
theorem convex_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {C T : Set E} (hC : Convex ℝ C) (h : ∀ v ∈ C, ‖v‖ ≤ 1) (hT : ∀ v ∈ T, ‖v‖ = 1) :
    Convex ℝ (C \ T) :=
  convex_iff_pairwise_pos.2 fun x hx y hy hxy _ _ ha hb hab =>
    ⟨hC hx.1 hy.1 ha.le hb.le hab, fun hz =>
      (norm_combo_lt_of_ne (h x hx.1) (h y hy.1) hxy ha hb hab).ne (hT _ hz)⟩

/-- A convex part of the ball stays connected when points of the sphere are taken out. -/
theorem isPreconnected_diff {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : Convex ℝ C) {T : Set Ball}
    (hT : ∀ z ∈ T, ‖z.1‖ = 1) : IsPreconnected ({z : Ball | z.1 ∈ C} \ T) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert (convex_diff ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).inter hC)
    (T := Subtype.val '' T) (fun v hv => mem_closedBall_zero_iff.1 hv.1)
      (forall_mem_image.2 hT)).isPreconnected
  rw [image_sdiff Subtype.val_injective]
  congr 1
  ext v
  exact ⟨fun ⟨z, hz, h⟩ => h ▸ ⟨z.2, hz⟩, fun hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩⟩

/-- **A tame disc consists of the zeros of a function**, and points of the sphere do not cut the
disc or its sides. -/
theorem exists_level {D : Set Ball} (hD : IsTame D) : ∃ φ : Ball → ℝ, Continuous φ ∧
    (∀ z, φ z = 0 ↔ z ∈ D) ∧ (∀ r, |r| ≤ 1 → ∃ z, φ z = r) ∧ ∀ T : Set Ball, (∀ z ∈ T, ‖z.1‖ = 1) →
      IsPreconnected (D \ T) ∧ ∀ r, IsPreconnected ({z | 0 < r * φ z} \ T) := by
  obtain ⟨h, rfl⟩ := hD
  have hT {T : Set Ball} (hT : ∀ z ∈ T, ‖z.1‖ = 1) {C : Set (EuclideanSpace ℝ (Fin 3))}
      (hC : Convex ℝ C) : IsPreconnected (h '' {z | z.1 ∈ C} \ T) := by
    have := (isPreconnected_diff hC (T := h ⁻¹' T) fun z hz =>
      (norm_apply_eq_one_iff h).1 (hT _ hz)).image h h.continuous.continuousOn
    rwa [image_sdiff h.injective, image_preimage_eq _ h.surjective] at this
  refine ⟨fun z => (h.symm z).1 2, by fun_prop, fun z => ?_, fun r hr => ?_, fun T hT' =>
    ⟨hT hT' (C := {v | v 2 = 0}) ?_, fun r => ?_⟩⟩
  · rw [h.image_eq_preimage_symm]
    rfl
  · exact ⟨h ⟨EuclideanSpace.single 2 r, by simpa using hr⟩, by simp⟩
  · exact convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  · have := hT hT' (convex_halfSpace r)
    rwa [h.image_eq_preimage_symm] at this

end FurtherNotions.SpanningDiscs
