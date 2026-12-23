/-
Conjugation of pairs and of paths of pairs by rotations of the frames.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Conjugation by rotations of the frames

Rotations of the frames conjugate pairs of a zero-form and a one-form and paths of such pairs.  On
the orienting sections the adjoint rotations undo this.

## Main definitions

* `GaugeAnalysis.TwistedOrientation.conjPair`: a pair carried by rotations of the frames.
* `GaugeAnalysis.TwistedOrientation.conjLinear`: conjugation as a linear map of paths of pairs.

## Main result

* `GaugeAnalysis.TwistedOrientation.conjugateBy_star_conjugateBy`: the adjoint rotations undo it.
-/

open scoped Manifold ContDiff
open InstantonWeb FarTopology.Excision
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {P : BifoldBundle A}

/-- A pair carried by the rotations `τ` of the frames, as `FarTopology.Excision.conjugateBy`
carries each time of a path. -/
def conjPair (τ : FrameZeroForm A) (u : FramePair A) : FramePair A :=
  (fun i x => τ i x * u.1 i x * star (τ i x), fun i x μ => τ i x * u.2 i x μ * star (τ i x))

/-- Conjugation by rotations of the frames, as a linear map of paths of pairs. -/
def conjLinear (τ : FrameZeroForm A) : PairPaths A →ₗ[ℝ] PairPaths A where
  toFun := conjugateBy τ
  map_add' u v := by
    refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [conjugateBy, mul_add, add_mul]
  map_smul' c u := by
    refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [conjugateBy, mul_smul_end3, smul_mul_end3]

/-- Conjugation by the adjoint rotations undoes conjugation on the orienting sections. -/
theorem conjugateBy_star_conjugateBy {τ : FrameZeroForm A}
    (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) {u : PairPaths A}
    (hu : u ∈ orientingSections P) :
    conjugateBy (fun i r => star (τ i r)) (conjugateBy τ u) = u ∧
      conjugateBy τ (conjugateBy (fun i r => star (τ i r)) u) = u := by
  have key : ∀ i x (a : End3), (x ∉ A.domain i → a = 0) →
      star (τ i x) * (τ i x * a * star (τ i x)) * star (star (τ i x)) = a ∧
        τ i x * (star (τ i x) * a * star (star (τ i x))) * star (τ i x) = a := fun i x a ha => by
    by_cases hx : x ∈ A.domain i
    · have h := (hτ i x hx).1
      have h' := mul_star_of_isRotation (hτ i x hx)
      simp only [star_star, mul_assoc, h, h', mul_one, ← mul_assoc (star (τ i x)) (τ i x),
        ← mul_assoc (τ i x) (star (τ i x)), one_mul, and_self]
    · simp [ha hx]
  constructor <;>
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · exact (key i x _ fun hx => (hu.1 t).1.2.1 i x hx).1
  · exact (key i x _ fun hx => congrFun ((hu.1 t).2.2.1 i x hx) μ).1
  · exact (key i x _ fun hx => (hu.1 t).1.2.1 i x hx).2
  · exact (key i x _ fun hx => congrFun ((hu.1 t).2.2.1 i x hx) μ).2

end GaugeAnalysis.TwistedOrientation
