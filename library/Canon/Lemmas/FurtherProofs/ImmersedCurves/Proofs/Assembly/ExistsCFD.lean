/-
The type D invariant of bordered manifolds with torus boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Proofs.NiceStructure
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.LoopPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Existence
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Hex.Existence

/-!
# Existence of the type D invariant

A bordered structure has an analytic diagram, which can be made nice.  The code of a nice diagram
has a type D structure, and a represented manifold has a bordered diagram with this code, so the
structure is an invariant `CFD` of the manifold.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.ExistsCFD`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isCFD_of_isNiceBordered`: the invariant from a nice diagram.
* `FloerTheory.BorderedUniqueness.exists_isCFD`: **every bordered structure has one**.
-/

open scoped Manifold ContDiff
open BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {bd : Set M} {φ : ℝ × ℝ → M}

/-- **A bordered manifold with a nice diagram has an invariant `CFD`.** -/
theorem exists_isCFD_of_isNiceBordered (hφ : IsBorderedStructure bd φ)
    {o : Manifold.Orientation (𝓡∂ 3) M} {H : AnalyticBorderedDiagram torusCircle}
    (hH : H.Represents o (torusParametrisation φ)) (hnice : Gluing.IsNiceBordered H) :
    ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd φ N := by
  classical
  have : CompactSpace M := hφ.compactSpace
  obtain ⟨γ, hγ⟩ := exists_isLoopPair H
  obtain ⟨m, p₀, edge, low, up, P, X, hcode, hN, hidem, hδ⟩ :=
    exists_typeD_of_isNiceBordered hφ hH hnice hγ
  obtain ⟨N, hXN⟩ := CurveExistence.exists_reindex X (Fintype.equivFin _).symm
  exact ⟨_, N, isCFD_of_represents hφ hH hγ hcode hN N X hidem hδ
    (CurveExistence.isHomotopyEquivalent_symm hXN)⟩

/-- **Every bordered structure has an invariant `CFD`.** -/
theorem exists_isCFD (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M) φ N := by
  obtain ⟨o, H₀, hH₀, -⟩ := exists_analytic ho hφ
  obtain ⟨H, hH, -, hnice, -⟩ := exists_isNiceBordered H₀ hH₀
  exact exists_isCFD_of_isNiceBordered hφ hH hnice

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
