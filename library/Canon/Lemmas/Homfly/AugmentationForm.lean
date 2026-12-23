/-
A linear form on the skein of a surface that is one on every framed link.
-/
import Canon.Homfly.ClosedSkein

/-!
# The augmentation form

## Main results

* `Homfly.exists_augmentationForm`: for `v = x` and `z = x⁻¹ - x` a linear form on the skein is
  `1` on every framed link.
-/

noncomputable section

namespace Homfly

open Set

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) (F : Set ℂ)

/-- For `v = x` and `z = x⁻¹ - x` one linear form takes the value `1` on every framed link. -/
theorem exists_augmentationForm (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) :
    ∃ φ : ClosedSkein F x v z →ₗ[R] R, ∀ L, φ (ClosedSkein.mk x v z L) = 1 := by
  have hle : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪
      circleRelators F v z) ≤
      LinearMap.ker (Finsupp.linearCombination R fun _ => (1 : R)) := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, Tz, -, -, -, -, -, -, rfl⟩ | ⟨φ, T, T', -, -, -, -, rfl⟩) |
      ⟨φ, T, T', -, -, -, -, rfl⟩) <;> simp [hz, hv]
  exact ⟨Submodule.liftQ _ _ hle, fun L => (Submodule.liftQ_apply _ _ _).trans (by simp)⟩

end Homfly
