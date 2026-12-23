/-
Two three-manifolds with a common handlebody in a four-manifold.
-/
import Canon.FloerAnalysis.SpinCFour

/-!
# Two three-manifolds with a common handlebody in a four-manifold

The four-manifold of a Heegaard triple, and the trace of the surgery on a framed link, have two ends
`M` and `N` with Heegaard splittings of which the first handlebodies are the same.  They are joined
in the four-manifold by the product of this handlebody with the interval.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.IsPlacement oM oN U U' ι ι' c j`: by `c` and `j` the two
  three-manifolds and the product lie in the four-manifold.
-/

open scoped Manifold ContDiff
open Function Set

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X M N : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {S : Type}

/-- The maps `c` and `j` *place* the three-manifolds `M` and `N` in the four-manifold `X`, as pieces
of its boundary, and in between the product of the handlebody `U` of `M` with the interval.  At the
time `1` this is the handlebody `U'` of `N`.  The maps `ι` and `ι'` place the common surface in the
boundaries of the two handlebodies. -/
structure IsPlacement (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
    (U : Set M) (U' : Set N) (ι : S → M) (ι' : S → N) (c : M × unitInterval → X) (j : N → X) :
    Prop where
  /-- The manifold `M` is a piece of the boundary. -/
  isBoundaryPiece_zero : IsBoundaryPiece fun q => c (q, 0)
  /-- The manifold `N` is a piece of the boundary. -/
  isBoundaryPiece : IsBoundaryPiece j
  /-- The product of the handlebody with the interval is immersed. -/
  regular : ∀ q ∈ U, ∀ t, ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c (q, t) ∧
    Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c (q, t))
  /-- It is embedded, and meets `M` at the time `0` only. -/
  injOn : InjOn c {a | a.2 = 0 ∨ a.1 ∈ U}
  /-- It meets `N` at the time `1` only, and `M` does not meet `N`. -/
  eq_one : ∀ y a, a.2 = 0 ∨ a.1 ∈ U → j y = c a → a.2 = 1 ∧ y ∈ U'
  /-- Near the handlebody `U'` the manifold `N` is the product at the time `1`. -/
  exists_map : ∃ (i : N → M) (O : Set N), IsOpen O ∧ U' ⊆ O ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i O ∧
    (∀ y ∈ O, oN.PreservesAt oM i y ∧ j y = c (i y, 1)) ∧ MapsTo i U' U ∧ ∀ p, i (ι' p) = ι p

end FloerAnalysis.TriangleSpinClass

end
