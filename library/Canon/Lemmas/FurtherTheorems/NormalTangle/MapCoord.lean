/-
Changing one coordinate of a point of Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Changing one coordinate

## Main definitions

* `FurtherTheorems.mapCoord i φ`: the map of `ℝ^k` that applies `φ` to the coordinate `i`.
* `FurtherTheorems.coordReflection i`: the reflection that changes the sign of the coordinate `i`.
-/

open Set

noncomputable section

namespace FurtherTheorems

variable {k : ℕ} {i j : Fin k} {φ : ℝ → ℝ}

/-- The map of `ℝ^k` to itself that applies `φ` to the coordinate `i` and keeps the others. -/
def mapCoord (i : Fin k) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (Function.update x.ofLp i (φ (x i)))

@[simp]
theorem mapCoord_self (x : EuclideanSpace ℝ (Fin k)) : mapCoord i φ x i = φ (x i) := by
  simp [mapCoord]

theorem mapCoord_of_ne (h : j ≠ i) (x : EuclideanSpace ℝ (Fin k)) : mapCoord i φ x j = x j := by
  simp [mapCoord, h]

theorem mapCoord_mem_Ioo (hφ : MapsTo φ (Ioo 0 1) (Ioo 0 1)) {x : EuclideanSpace ℝ (Fin k)}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (j : Fin k) : mapCoord i φ x j ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_ne j i with rfl | hj
  · exact mapCoord_self (φ := φ) x ▸ hφ (hx j)
  · exact mapCoord_of_ne (φ := φ) hj x ▸ hx j

theorem mapCoord_mapCoord (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    mapCoord i φ (mapCoord i ψ x) = mapCoord i (φ ∘ ψ) x := by
  simp [mapCoord]

theorem mapCoord_comm (h : i ≠ j) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    mapCoord i φ (mapCoord j ψ x) = mapCoord j ψ (mapCoord i φ x) := by
  simp [mapCoord, h, h.symm, Function.update_comm h.symm]

theorem mapCoord_injective (hφ : Function.Injective φ) : Function.Injective (mapCoord i φ) := by
  intro x y h
  ext j
  have hj : mapCoord i φ x j = mapCoord i φ y j := by rw [h]
  rcases eq_or_ne j i with rfl | hji
  · exact hφ (by simpa using hj)
  · simpa only [mapCoord_of_ne hji] using hj

theorem continuous_mapCoord (hφ : Continuous φ) : Continuous (mapCoord i φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne hj]
    fun_prop

/-- The reflection of `ℝ^k` that changes the sign of the coordinate `i`. -/
def coordReflection (i : Fin k) : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection

theorem coordReflection_coordReflection (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    coordReflection i (coordReflection i x) = x :=
  Submodule.reflection_reflection _ x

theorem det_coordReflection (i : Fin k) :
    LinearMap.det ((coordReflection i).toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _) = -1 := by
  refine (Submodule.det_reflection _).trans ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one]

end FurtherTheorems
