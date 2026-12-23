/-
The type D structure of a nice diagram of a bordered manifold.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.AnalyticSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Existence

/-!
# The type D structure of a nice diagram

A nice analytic diagram of the torus that represents a bordered manifold has a nice code whose
structure matrix squares to zero, so the code defines a type D structure.

## Main statements

* `FloerTheory.BorderedUniqueness.exists_typeD_of_isNiceBordered`: the code and the structure.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
  BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {H : AnalyticBorderedDiagram torusCircle} {o : Manifold.Orientation (𝓡∂ 3) M} {bd : Set M}
  {φ : ℝ × ℝ → M}

/-- **A nice diagram of a bordered manifold has a type D structure**: that of a nice code of it. -/
theorem exists_typeD_of_isNiceBordered (hφ : IsBorderedStructure bd φ)
    (hH : H.Represents o (torusParametrisation φ)) (hnice : Gluing.IsNiceBordered H)
    {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4))
      (N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}),
      IsBorderedCode (univ : Set H.Surface) H.alpha (upperCircles H) γ p₀ edge low up P ∧
        IsNiceBorderedDiagram (univ : Set H.Surface) H.alpha (upperCircles H) γ ∧
        (∀ x, N.idem x = generatorIdem low x.1) ∧ N.δ = typeDMatrix p₀ edge low up P := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, h, hs, hdisc, hface⟩ :=
    exists_isBorderedCodeAt_of_isNiceBordered H hnice hγ
  have hcode : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P := ⟨pt, c, w, h⟩
  have hN : IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ := by
    refine ⟨m, p₀, edge, low, up, P, pt, c, w, h, ?_, hs⟩
    rwa [hγ.union_eq H, iUnion_range_upperCircles H]
  obtain ⟨C, U, a, b, l, hd, hM, -⟩ := exists_isBorderedDiagram hφ hH hγ hcode
  obtain ⟨N, hidem, hδ⟩ := exists_typeD_of_analytic H hγ h hd.isBorderedDiagram hM hs hdisc
    fun y d d' hR hd hd' => (hface y hR d hd d').2 hd'
  exact ⟨m, p₀, edge, low, up, P, N, hcode, hN, hidem, hδ⟩

end FloerTheory.BorderedUniqueness

end
