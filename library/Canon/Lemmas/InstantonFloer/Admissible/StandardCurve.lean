/-
The standard curves of a closure miss the sutured manifold.
-/
import Canon.InstantonFloer.Admissible.Sutured

/-!
# Standard curves

## Main results

* `InstantonFloer.Admissible.inclT_notMem_range_inclM`: a circle through an interior point of the
  auxiliary surface of a closure misses the sutured manifold.
* `InstantonFloer.Admissible.IsStandardCurve.disjoint_inclM`: so does a standard curve.
-/

open Set
open scoped Manifold ContDiff

namespace InstantonFloer.Admissible

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y} {C : γ.Closure oY} {w : Set Y}

/-- **The circle through an interior point of the auxiliary surface** misses the sutured
manifold. -/
theorem inclT_notMem_range_inclM {t₀ : C.T} (ht₀ : t₀ ∉ TopManifold.boundary 2 C.T)
    (hends : C.inclT (⟨1, by norm_num⟩, t₀) = C.inclT (⟨-1, by norm_num⟩, t₀))
    (t : Icc (-1 : ℝ) 1) : C.inclT (t, t₀) ∉ range C.inclM := by
  have off : ∀ i z, t₀ ≠ C.edge i z := fun i z e =>
    ht₀ (C.boundary_eq ▸ mem_iUnion.2 ⟨i, z, e.symm⟩)
  rintro ⟨x, hx⟩
  by_cases hm : x ∈ γ.rMinus
  · have hp : x ∉ γ.rPlus := fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h hm
    by_cases ht : (t : ℝ) = 1
    · rw [show t = ⟨1, by norm_num⟩ from Subtype.ext ht, hends] at hx
      obtain ⟨i, z, e, -⟩ := C.meet_minus x hp _ (by norm_num) _ hx
      exact off i z e
    · obtain ⟨i, z, e, -⟩ := C.meet_minus x hp t ht _ hx
      exact off i z e
  · by_cases ht : (t : ℝ) = -1
    · rw [show t = ⟨-1, by norm_num⟩ from Subtype.ext ht, ← hends] at hx
      obtain ⟨i, z, e, -⟩ := C.meet_plus x hm _ (by norm_num) _ hx
      exact off i z e
    · obtain ⟨i, z, e, -⟩ := C.meet_plus x hm t ht _ hx
      exact off i z e

/-- **A standard curve misses the sutured manifold.** -/
theorem IsStandardCurve.disjoint_inclM (h : IsStandardCurve C w) :
    Disjoint w (range C.inclM) := by
  obtain ⟨-, t₀, ht₀, hends, rfl⟩ := h
  rw [disjoint_left]
  rintro _ ⟨⟨t, _⟩, rfl, rfl⟩
  exact inclT_notMem_range_inclM ht₀ hends t

end InstantonFloer.Admissible
