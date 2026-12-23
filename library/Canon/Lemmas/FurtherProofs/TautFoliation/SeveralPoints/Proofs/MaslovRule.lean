/-
Diagrams of a rational homology sphere with any number of basepoints have integral gradings.
-/
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RelativeGradings
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEndsInputs

/-!
# Integral gradings

On a diagram of a manifold all whose maps to the circle have logarithms the index of a periodic
domain is twice the sum of its values at the basepoints, so the degree of one generator over another
is one integer, and it is the difference of the values of a function.

## Main results

* `FurtherProofs.TautFoliation.eq_of_hasDegreeDifference`: the degree is one integer.
* `FurtherProofs.TautFoliation.exists_isMaslovRule`: the function.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

/-- The degree of one generator over another is one integer. -/
theorem eq_of_hasDegreeDifference (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) {x y : D.Generator} {m m' : ℤ}
    (h : D.HasDegreeDifference x y m) (h' : D.HasDegreeDifference x y m') : m = m' := by
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := h
  obtain ⟨φ', μ', nw', hμ', hn', rfl⟩ := h'
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  have key := maslov_rigid_of_index (fun _ => index_periodicDomain hD hM) hf hf' hμ hμ'
  simpa only [maslovDifference, (hf _ (D.w_notMem _) _).1 (hn _),
    (hf' _ (D.w_notMem _) _).1 (hn' _)] using key

/-- **The generators have an integral grading.** -/
theorem exists_isMaslovRule (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) : ∃ gr, IsMaslovRule D gr := by
  obtain ⟨part, δ, gr, -, h⟩ := exists_grading_of_laws PointedDiagram.hasDegreeDifference_self
    (fun _ _ _ h => h.symm) fun _ _ _ _ _ h h' => PointedDiagram.HasDegreeDifference.trans h h'
  refine ⟨gr, fun x y φ μ nw hμ hn => ?_⟩
  have h1 := ((h x y _).1 ⟨φ, μ, nw, hμ, hn, rfl⟩).2
  have h2 : (δ x : ℤ) = 0 := eq_of_hasDegreeDifference hD hM
    ((h x x _).2 ⟨part.refl x, by simp [Int.ModEq]⟩) (PointedDiagram.hasDegreeDifference_self x)
  rw [h2, Int.modEq_zero_iff] at h1
  exact h1.symm

end FurtherProofs.TautFoliation
