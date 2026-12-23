/-
The dotted unknots of stacks and of juxtapositions.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Parts
import Canon.Lemmas.Kirby.EmbeddedTangle.Rim

/-!
# The dotted unknots of the parts of a Kirby tangle

The dotted unknots of a Kirby tangle that is put together from two are those of its parts.

## Main results

* `Kirby.CubeTangle.IsStack.dotted_eq`, `Kirby.CubeTangle.IsHalves.dotted_eq`.
-/

open Function Set

noncomputable section

namespace Kirby.CubeTangle

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem IsPartMap.injective_fderiv (hφ : IsPartMap φ) (p : ℝ × ℝ × ℝ) :
    Injective (fderiv ℝ φ p) := by
  obtain ⟨a, b, ha, hb, h⟩ := hφ.exists_fderiv_eq p
  intro v w e
  rw [h, h] at e
  simp only [Prod.mk.injEq, mul_right_inj' ha, mul_right_inj' hb] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

/-- The dotted unknots of a stack. -/
theorem IsStack.dotted_eq {K₁ : CubeTangle X Y} {K₂ : CubeTangle Y Z} {K : CubeTangle X Z}
    (h : K₁.IsStack K₂ K) : K.dotted = (fun q => (q.1, q.2.1, q.2.2 / 2)) '' K₁.dotted ∪
      (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' K₂.dotted :=
  dotted_eq_union isPartMap_lower.exists_inverse.1 isPartMap_lower.injective
    isPartMap_lower.injective_fderiv isPartMap_upper.exists_inverse.1 isPartMap_upper.injective
      isPartMap_upper.injective_fderiv h.2

/-- The dotted unknots of Kirby tangles side by side. -/
theorem IsHalves.dotted_eq {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂} {K : CubeTangle X Y}
    (h : K₁.IsHalves K₂ K) : K.dotted = (fun q => (q.1 / 2, q.2)) '' K₁.dotted ∪
      (fun q => ((q.1 + 1) / 2, q.2)) '' K₂.dotted :=
  dotted_eq_union isPartMap_left.exists_inverse.1 isPartMap_left.injective
    isPartMap_left.injective_fderiv isPartMap_right.exists_inverse.1 isPartMap_right.injective
      isPartMap_right.injective_fderiv h.2

/-- The dotted unknots lie inside the cube. -/
theorem dotted_subset (K : CubeTangle X Y) : K.dotted ⊆ ⋃₀ K.disks := by
  rintro _ hp
  obtain ⟨i, hp⟩ := mem_iUnion.1 hp
  exact ⟨_, mem_range_self i, image_mono Metric.sphere_subset_closedBall hp⟩

end Kirby.CubeTangle

end
