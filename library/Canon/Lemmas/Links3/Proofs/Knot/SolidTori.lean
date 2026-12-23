/-
Disjoint solid tori in space as topological framed links.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SphereExterior
import Canon.Published3.Knot.TopologicalFramedLink

/-!
# Disjoint solid tori in space

The proofs bundle disjoint open solid tori in Euclidean 3-space. These are exactly the topological
framed links there.

## Main definition

* `Published3.Links.SolidTori.solidToriEquiv`: the correspondence.
-/

open LowDimensionalTopology.Tower

namespace Published3.Links.SolidTori

/-- **Disjoint solid tori in space are topological framed links.** -/
def solidToriEquiv (k : ℕ) : SolidTori k ≃
    {ν : Fin k → Circle × ℂ → EuclideanSpace ℝ (Fin 3) // IsTopologicalFramedLink ν} where
  toFun τ := ⟨τ.map, τ.isOpenEmbedding, τ.disjoint⟩
  invFun ν := ⟨ν, ν.2.isOpenEmbedding, ν.2.disjoint_range⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence keeps the parametrisations. -/
theorem coe_solidToriEquiv {k : ℕ} (τ : SolidTori k) : (solidToriEquiv k τ).1 = τ.map :=
  rfl

end Published3.Links.SolidTori
