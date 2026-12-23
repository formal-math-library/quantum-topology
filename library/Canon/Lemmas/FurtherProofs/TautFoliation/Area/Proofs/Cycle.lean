/-
Generators of extreme action are cycles and cocycles.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Action
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.MaslovRule

/-!
# Generators of extreme action

On a diagram of a rational homology sphere no generator is a term of its own differential.  So if
the differential does not lower the action, the generator of greatest action is a cycle, and the
generator of least action is a term of no boundary.

## Main results

* `FurtherProofs.TautFoliation.hatDifferential_single_eq_zero`
* `FurtherProofs.TautFoliation.hatDifferential_apply_eq_zero`
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.Link Finsupp Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} (hD : D.IsDiagramOf o)
  (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) (data : NearlySymmetricData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hJ : data.IsPath J)
include hD hM hJ

/-- No generator is a term of its own differential. -/
theorem hatDifferential_single_self (x : D.Generator) :
    D.hatDifferential J (single x 1) x = 0 := by
  by_contra h
  obtain ⟨φ, f, hμ, hf, hw, -⟩ := exists_isDomain_of_hatDifferential data hJ h
  obtain ⟨gr, hgr⟩ := exists_isMaslovRule hD hM
  have h1 := hgr x x φ 1 0 hμ fun m => (hf _ (D.w_notMem m) _).2 (hw m).symm
  simp [maslovDifference] at h1

variable {η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) (hpos : IsAreaNonneg D η) {A B : D.Surface → ℝ}
  (hA : IsPrimitiveAlong D.lower η A) (hB : IsPrimitiveAlong D.upper η B)
include hη hpos hA hB

/-- **The generator of greatest action is a cycle.** -/
theorem hatDifferential_single_eq_zero {x : D.Generator}
    (hx : ∀ y ≠ x, tupleSum A y.1 - tupleSum B y.1 < tupleSum A x.1 - tupleSum B x.1) :
    D.hatDifferential J (single x 1) = 0 := by
  ext y
  by_contra h
  by_cases hy : y = x
  · exact h (hy ▸ hatDifferential_single_self hD hM data hJ x)
  · exact (hx y hy).not_ge (tupleSum_le_of_hatDifferential data hJ h hη hA hB hpos)

/-- **The generator of least action is a term of no boundary.** -/
theorem hatDifferential_apply_eq_zero {u : D.Generator}
    (hu : ∀ y ≠ u, tupleSum A u.1 - tupleSum B u.1 < tupleSum A y.1 - tupleSum B y.1)
    (b : D.Generator →₀ ZMod 2) : D.hatDifferential J b u = 0 := by
  refine LinearMap.congr_fun (f := lapply u ∘ₗ D.hatDifferential J) (g := 0) ?_ b
  ext y
  by_contra h
  by_cases hy : y = u
  · exact h (hy ▸ hatDifferential_single_self hD hM data hJ u)
  · exact (hu y hy).not_ge (tupleSum_le_of_hatDifferential data hJ h hη hA hB hpos)

end FurtherProofs.TautFoliation

end
