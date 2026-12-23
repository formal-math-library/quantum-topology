import Canon.Lemmas.Manifold.Morse
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Critical points in coordinates

The critical points of a function on a manifold, their non-degeneracy and their indices may be read
in any coordinates `φ` with values in a vector space.
-/

open Filter Topology
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {x : M} {f : M → ℝ} {g : V → ℝ}

/-- The critical points of a function on a vector space do not change when a constant is added. -/
theorem isCriticalPoint_const_add_iff (c : ℝ) {y : V} :
    Manifold.IsCriticalPoint 𝓘(ℝ, V) (fun y => c + g y) y ↔
      Manifold.IsCriticalPoint 𝓘(ℝ, V) g y := by
  rw [Manifold.isCriticalPoint_iff_fderiv, Manifold.isCriticalPoint_iff_fderiv, fderiv_const_add,
    differentiableAt_const_add_iff]

/-- Nor do their indices. -/
theorem morseIndexB_const_add (c : ℝ) (y : V) :
    Manifold.morseIndexB 𝓘(ℝ, V) (fun y => c + g y) y = Manifold.morseIndexB 𝓘(ℝ, V) g y := by
  have h : fderiv ℝ (fun y => c + g y) = fderiv ℝ g := funext fun y => fderiv_const_add c
  rw [Manifold.morseIndex_eq_sigNeg_fderiv, Manifold.morseIndex_eq_sigNeg_fderiv, h]

/-- Nor does their non-degeneracy. -/
theorem isNondegenerateCriticalPointB_const_add_iff [FiniteDimensional ℝ V] (c : ℝ) {y : V} :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, V) (fun y => c + g y) y ↔
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, V) g y := by
  have h : fderiv ℝ (fun y => c + g y) = fderiv ℝ g := funext fun y => fderiv_const_add c
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv,
    Manifold.isNondegenerateCriticalPoint_iff_fderiv, h, differentiableAt_const_add_iff]

/-- Critical points in coordinates. -/
theorem isCriticalPoint_coord_iff (hx : x ∈ φ.source) (hg : DifferentiableAt ℝ g (φ x))
    (h : f =ᶠ[𝓝 x] g ∘ φ) :
    Manifold.IsCriticalPoint I f x ↔ Manifold.IsCriticalPoint 𝓘(ℝ, V) g (φ x) := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hx
  rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right hg, ← Manifold.isCriticalPoint_comp_iff
    (h1.mdifferentiableAt (by simp)) (h1.mfderivToContinuousLinearEquiv (by simp)).surjective hg]
  refine and_congr h.mdifferentiableAt_iff ?_
  rw [h.mfderiv_eq]
  exact Iff.rfl

/-- The index of a critical point in coordinates. -/
theorem morseIndexB_coord (hx : x ∈ φ.source) (hg : ContDiffAt ℝ 2 g (φ x))
    (h : f =ᶠ[𝓝 x] g ∘ φ) (hc : Manifold.IsCriticalPoint 𝓘(ℝ, V) g (φ x)) :
    Manifold.morseIndexB I f x = Manifold.morseIndexB 𝓘(ℝ, V) g (φ x) := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hx
  rw [Manifold.morseIndex_eq_sigNeg_fderiv, Manifold.morseIndex_of_eventuallyEq_comp
    ((h1.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint)
    (h1.contMDiffAt.of_le (by norm_cast)) (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
    hg (Manifold.isCriticalPoint_iff_fderiv.1 hc).2 h]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]

/-- Non-degenerate critical points in coordinates. -/
theorem isNondegenerateCriticalPointB_coord (hx : x ∈ φ.source) (hg : ContDiffAt ℝ 2 g (φ x))
    (h : f =ᶠ[𝓝 x] g ∘ φ) (hn : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, V) g (φ x)) :
    Manifold.IsNondegenerateCriticalPointB I f x := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hx
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv] at hn
  exact Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
    ((h1.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint)
    (h1.contMDiffAt.of_le (by norm_cast)) (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
    hg hn.1.2 hn.2 h

end Published2.Morse
