/-
Lowering the cycle in the corner lowers the triangle map.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep

/-!
# The level of the cycle in the corner

A chain `θ` in the corner and its image `U θ` give counts that differ by one level, and the
image of `[x, i]` is lowered with `θ`: the counts at `n` of `U θ` are those of `θ` at `n - 1`
(Ozsváth and Szabó, formula (21), where the levels of the two inputs add up).

## Main results

* `FloerTheory.TriangleStepTests.upper_coefficient_lower`, `lower_coefficient_lower`.
-/

open scoped Manifold ContDiff Polynomial
open FloerAnalysis HeegaardFloer Set

noncomputable section

namespace FloerTheory.TriangleStepTests

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The pair one level lower. -/
def lowerPair {G : Type*} (q : G × ↥(Iic (0 : ℤ))) : G × ↥(Iic (0 : ℤ)) :=
  (q.1, ⟨(q.2 : ℤ) - 1, show (q.2 : ℤ) - 1 ≤ 0 by have h : (q.2 : ℤ) ≤ 0 := q.2.2; omega⟩)

/-- For a change of the upper circles the counts of the lowered chain are one level further. -/
theorem upper_coefficient_lower (σ : UpperTriangleStep f s D J D' J')
    (K : ℂ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (x : D.spinGenerators s) (y : D'.spinGenerators s) (n : ℤ) :
    σ.coefficient K (θ.mapDomain lowerPair) x y n = σ.coefficient K θ x y (n - 1) := by
  unfold UpperTriangleStep.coefficient
  refine finsum_congr fun v => ?_
  split_ifs with h
  · rw [Finsupp.sum_mapDomain_index (fun q => zero_mul _) fun q a b => add_mul a b _]
    refine Finsupp.sum_congr fun q _ => ?_
    have e : n + (((lowerPair q).2 : ↥(Iic (0 : ℤ))) : ℤ) = n - 1 + (q.2 : ℤ) := by
      show n + ((q.2 : ℤ) - 1) = _
      ring
    rw [e]
    rfl
  · rfl

/-- The same for a change of the lower circles. -/
theorem lower_coefficient_lower (σ : LowerTriangleStep f s D J D' J')
    (K : ℂ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (x : D.spinGenerators s) (y : D'.spinGenerators s) (n : ℤ) :
    σ.coefficient K (θ.mapDomain lowerPair) x y n = σ.coefficient K θ x y (n - 1) := by
  unfold LowerTriangleStep.coefficient
  refine finsum_congr fun v => ?_
  split_ifs with h
  · rw [Finsupp.sum_mapDomain_index (fun q => zero_mul _) fun q a b => add_mul a b _]
    refine Finsupp.sum_congr fun q _ => ?_
    have e : n + (((lowerPair q).2 : ↥(Iic (0 : ℤ))) : ℤ) = n - 1 + (q.2 : ℤ) := by
      show n + ((q.2 : ℤ) - 1) = _
      ring
    rw [e]
    rfl
  · rfl

end FloerTheory.TriangleStepTests

end
