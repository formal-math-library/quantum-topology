/-
Structures on a product that cover the complex structure of the second factor, and their shears.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# Shears

Let a path of almost complex structures on a manifold depend on the points of a complex manifold,
the base.  A structure on the product that covers multiplication by `i` on the base and is the
given one on the fibres is their product up to a shear.  Two such structures differ by an
endomorphism that sends the vectors of the base to the fibre and is antilinear.

## Main definitions

* `SeidelSmith.shearedMap A b`: the endomorphism with the vertical part `A` and the shear `b`.
* `SeidelSmith.IsSheared J O A`: the structures on the product.
* `SeidelSmith.shearMap b`: the endomorphism that sends the vectors of the base to the fibre.
* `SeidelSmith.IsShear J O Z`: the antilinear fields of such endomorphisms, zero off `O`.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.PathSpace (chartDomain)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ}

/-- The endomorphism of a tangent space of a product with the vertical part `A`, the shear `b` and
multiplication by `i` on the base. -/
def shearedMap (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) :=
  (joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
    (((A.coprod b).prod ((Complex.I • ContinuousLinearMap.id ℂ
      (Fin n → ℂ)).restrictScalars ℝ ∘L ContinuousLinearMap.snd ℝ _ _)).comp
      ((joinEquiv d n).symm : (Fin (d + n) → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin n → ℂ)))

/-- These endomorphisms on joined tuples. -/
theorem shearedMap_joinEquiv (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) (a : Fin d → ℂ) (t : Fin n → ℂ) :
    shearedMap A b (joinEquiv d n (a, t)) = joinEquiv d n (A a + b t, Complex.I • t) := by
  simp [shearedMap]

/-- The endomorphism that sends the vectors of the base to the fibre by `b`. -/
def shearMap (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) :=
  ((joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
    (ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin n → ℂ))).comp (b.comp (joinSplitting d n).snd)

/-- The values of a shear. -/
theorem shearMap_joinEquiv (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) (a : Fin d → ℂ) (t : Fin n → ℂ) :
    shearMap b (joinEquiv d n (a, t)) = joinEquiv d n (b t, 0) :=
  congrArg (fun v : (Fin d → ℂ) × (Fin n → ℂ) => joinEquiv d n (b v.2, 0))
    ((joinEquiv d n).symm_apply_apply (a, t))

variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace B]
  [ChartedSpace (Fin n → ℂ) B]

/-- The products of the structures of the fibres with multiplication by `i` on the base. -/
def shearedPath (J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s p => shearedMap (J p.2 s p.1) 0

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The path `A` of structures on the product covers multiplication by `i` on the base, is `J b` on
the fibre over `b`, and is their product off `O`. -/
structure IsSheared (J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O : Set (M × B))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) : Prop where
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) A
  exists_shear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ∃ b, A s p = shearedMap (J p.2 s p.1) b
  eq_product : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ O, A s p = shearedMap (J p.2 s p.1) 0

/-- The smooth shears that are antilinear for the structures and vanish off `O`. -/
structure IsShear (J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O : Set (M × B))
    (Z : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) : Prop where
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞ (coefficients Z x₀) (chartDomain (Fin (d + n) → ℂ) x₀)
  exists_shear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ∃ b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ),
    Z s p = shearMap b ∧ ∀ t, flatPath (J p.2) s p.1 (b t) + b (Complex.I • t) = 0
  eq_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ O, flatPath Z s p = 0

end SeidelSmith
