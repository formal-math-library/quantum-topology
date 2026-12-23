/-
The folded homology of the diagram of the reversed manifold.
-/
import Canon.Lemmas.FloerTheory.InfinityMirror.Transpose
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram

/-!
# The folded homology of the reversed diagram

The diagram `(Σ, β, α, z)` of `(Y, -o)` has at the reversed path the transposed counts of
`(Σ, α, β, z)`, so on any set of generators, and on all of them, its folded differential has image
and kernel of the same dimensions.

## Main results

* `FloerTheory.InfinityMirror.finrank_folded_reversed`
-/

open scoped Manifold ContDiff
open Set Module HeegaardFloer HeegaardFloer.Reversal FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FloerTheory.InfinityMirror

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **The reversed diagram has folded homology of the same dimension**, on the generators in a set
and for the reversed path. -/
theorem finrank_folded_reversed [Finite D.Generator] (J : D.StructurePath) (G : Set D.Generator) :
    let c := fun x y : G =>
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        x.1.1 y.1.1
    let c' := fun x y : ↥(reversedGenerator D ⁻¹' G) =>
      levelCount SymmetricProductSpace.mk (range ∘ (reversedDiagram D).lower)
        (range ∘ (reversedDiagram D).upper) (reversedDiagram D).basepoint
        (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) x.1.1 y.1.1
    finrank (ZMod 2) (LinearMap.range (foldedDifferential c')) =
        finrank (ZMod 2) (LinearMap.range (foldedDifferential c)) ∧
      finrank (ZMod 2) (LinearMap.ker (foldedDifferential c')) =
        finrank (ZMod 2) (LinearMap.ker (foldedDifferential c)) := by
  classical
  intro c c'
  let E : ↥(reversedGenerator D ⁻¹' G) ≃ G :=
    (reversedGenerator D).subtypeEquiv fun _ => Iff.rfl
  have := Fintype.ofFinite G
  have : Fintype ↥(reversedGenerator D ⁻¹' G) := Fintype.ofEquiv _ E.symm
  refine finrank_folded_transpose E fun x y => finsum_congr fun n => ?_
  exact levelCount_reversed D J (E y).1.1 (E x).1.1 n

end FloerTheory.InfinityMirror

end
