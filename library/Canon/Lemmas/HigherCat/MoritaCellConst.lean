import Canon.HigherCat.MoritaCell
import Canon.Lemmas.HigherCat.AlgUpleTruthValues

/-!
# The cell of a constant chain

## Main results

* `HigherCat.algCell_fst_comp`: the chain constant at `𝒜` gives the point of the uple space of
  all maps that is constant at the vertex of `𝒜`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}}

/-- The chain constant at `𝒜` gives the point of the uple space of all maps that is constant at
the vertex of `𝒜`. -/
theorem algCell_fst_comp (K : Fin (n + 1) → SimplexCategory)
    (𝒜 : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C) :
    algCell K (fst _ _ ≫ 𝒜) = homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ 𝒜)) := by
  rw [const_homVertexEquiv]
  rfl

end HigherCat
