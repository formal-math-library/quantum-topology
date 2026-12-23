/-
The scalars by which a modular functor exchanges the two points of a glueing.
-/
import Canon.Bordism.ModularFunctor
import Canon.FurtherNotions.ExchangedGlueing

/-!
# Exchange scalars of a modular functor

The glueing isomorphisms for the two orders of the points of a glueing may differ by a scalar for
each label.  These scalars decide whether a modular functor has symmetric glueing.

## Main definitions

* `FurtherNotions.HasExchangeScalars`: the scalars of a modular functor.
-/

open BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped Manifold

namespace FurtherNotions

/-- The modular functor `V` **exchanges the points** of a glueing by the scalars `r`: the component
with `μ` at `p` and `μ̂` at `q` for the glueing at `(p, q)` is `r μ` times the one for the glueing
at `(q, p)` with the points exchanged. -/
def HasExchangeScalars {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)
    (r : Λ → ℂ) : Prop :=
  ∀ ⦃S S' : MarkedSurface⦄ ⦃p q : S.points⦄
    ⦃c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))⦄
    ⦃c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))⦄
    (G : S.Glueing p q c S') (G' : S.Glueing q p c' S'), IsExchangedGlueing G G' →
    ∀ (l : S'.points → Λ) (μ : Λ)
      (ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G'.label l (LabelSet.dual μ))),
      ι.toMorphism = Morphism.id S → ∀ x : V.obj (Labeled.mk S' l),
        V.map ι (V.glueIso G l x μ) = r μ • V.glueIso G' l x (LabelSet.dual μ)

end FurtherNotions
