import Canon.Cluster.SaturatedModularGroup

/-!
# A mutation followed by the mutation back

In the saturated cluster modular groupoid a mutation of feeds followed by the mutation back is the
identity.

## Main results

* `Published2.FeedFlip.map_mutationPath_comp`.
-/

open CategoryTheory Cluster

namespace Published2.FeedFlip

universe u

/-- `μ_k μ_k = id`: a mutation followed by the mutation back, in the direction `μ k` with the
inverse bijection, is the identity of the saturated cluster modular groupoid. -/
theorem map_mutationPath_comp {f g : IndexedFeed.{u}} {k : f.1} {μ : f.1 ≃ g.1}
    (h : f.2.IsMutation g.2 k μ) (h' : g.2.IsMutation f.2 (μ k) μ.symm) :
    (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (mutationPath k μ h) ≫
      (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (mutationPath (μ k) μ.symm h') =
        𝟙 _ := by
  have e := CategoryTheory.Quotient.sound SaturatedRel.{u}
    (f₁ := mutationPath k μ h ≫ mutationPath (μ k) μ.symm h' ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, g, k, μ, h, h', rfl, rfl⟩)))))
  rwa [Category.comp_id, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e

end Published2.FeedFlip
