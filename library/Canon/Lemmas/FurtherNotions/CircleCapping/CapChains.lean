/-
Composition of chains of surfaces with fixed surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CappedPart
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenClasses

/-!
# Composition with capping surfaces on chains

## Main definitions

* `FurtherNotions.CircleCapping.capChains`: the composition with two oriented surfaces, from chains on
  surfaces with open and closed boundaries to chains on surfaces with open boundaries.
-/

open CategoryTheory Simplicial StatementNotions.OpenModuli OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OrientedFamily openMap)

variable {L : Type u} {α δ : OpenClosedBoundary L} {β γ : OpenBoundary L} (K : Type u) [Field K]
  (d : ℤ)

/-- Composition with the oriented surface `w`, whose incoming boundaries are open, and then with
`a`, whose outgoing boundaries are open. -/
def capChains (w : OrientedFamily γ.1 α 0) (a : OrientedFamily δ β.1 0) :
    ((OpenClosedModuli.surfaceCategory L).hom α δ).Chains K d →ₗ[K]
      ((surfaceCategory L).hom γ β).Chains K d :=
  let S := OpenClosedModuli.surfaceCategory L
  let v : (S.hom γ.1 α).Chains K d := chain K d w.cls
  let u : (S.hom δ β.1).Chains K d := chain K d a.cls
  (openMap γ β).mapChains K d ∘ₗ (S.comp γ.1 δ β.1).cross K d u ∘ₗ
    ((S.comp γ.1 α δ).cross K d).flip v

/-- The chains of surfaces with annuli at the boundaries `s k`, if these are alone on their boundary
circles. -/
def cappedInclusion {κ : Type} (s : κ → Fin γ.1.numOpen ⊕ Fin β.1.numOpen) :
    (cappedSurfaces (SurfaceFamily.detOrientationTheory L) s).Chains K d →ₗ[K]
      ((surfaceCategory L).hom γ β).Chains K d :=
  inclusion.mapChains K d

end FurtherNotions.CircleCapping
