/-
The extension property of the model one-handlebodies.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Boundary
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Extends

/-!
# Extension over the models

The property of the model one-handlebodies on which rigidity of handle decompositions rests: the
diffeomorphisms of their boundaries extend.

## Main definitions

* `HandleCalculus.BoundaryMapsExtend`
-/

noncomputable section

open scoped Manifold ContDiff

namespace HandleCalculus

attribute [local instance] OneHandlebody.chartedSpace OneHandlebody.isManifold

/-- Every diffeomorphism of a boundary of a model one-handlebody extends over it. -/
def BoundaryMapsExtend : Prop :=
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (e : Y → Trisection.model k), IsBoundaryMap e →
      ∀ d : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Extends e d

end HandleCalculus

end
