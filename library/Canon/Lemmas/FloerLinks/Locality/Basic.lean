/-
Two contexts of one piece of foam in a disc.
-/
import Canon.Lemmas.FloerLinks.OneLine.Twins
import Canon.Lemmas.FloerLinks.RootValue.DiscPieces
import Canon.Lemmas.FloerLinks.RootValue.Flow

/-!
# Contexts of a piece

A piece of foam in a strictly convex disc sits in two contexts: coloured webs below and above
whose segments inside the disc are the same with the same pigments, and which outside the disc
differ only between the contexts.  The colourings of the two foams that realise the piece are
matched by their pigments on the twins.

## Main definitions

* `FloerLinks.Locality.SameInnerColours`: the pigments inside agree.
* `FloerLinks.Locality.IsTwinColouring`: the pigments on twins agree.
* `FloerLinks.Locality.IsContext`: the two contexts.
* `FloerLinks.Locality.IsPlainContext`: two contexts without a vertex in the disc.

## Main results

* `FloerLinks.Locality.IsContext.looksAlike`: the realisations look alike.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- On segments that the two webs share in the set the pigments are the same. -/
def SameInnerColours (U : Set (ℝ × ℝ)) {Γ Δ : PlaneWeb} (γ : Fin Γ.numEdges → Finset (Fin N))
    (δ : Fin Δ.numEdges → Finset (Fin N)) : Prop :=
  ∀ e e', Γ.tail e ∈ U → Γ.head e ∈ U → Δ.tail e' = Γ.tail e → Δ.head e' = Γ.head e → γ e = δ e'

/-- On segments that the two webs share outside the set the pigments are the same. -/
def SameOuterColours (U : Set (ℝ × ℝ)) {Γ Γ' : PlaneWeb} (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ' : Fin Γ'.numEdges → Finset (Fin N)) : Prop :=
  ∀ e e', RootValue.LeavesDisc U Γ e → Γ'.tail e' = Γ.tail e → Γ'.head e' = Γ.head e → γ e = γ' e'

/-- Triangles of the piece and their twins carry the same pigments. -/
def IsTwinColouring (U : Set (ℝ × ℝ)) {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'}
    (y : Colouring N W.toFoam) (y' : Colouring N V.toFoam) : Prop :=
  ∀ t t', IsLocal U W t → (∃ r, ∀ k, V.vertex t' (k + r) = W.vertex t k) →
    y'.pigments t' = y.pigments t

/-- Two contexts of pieces in the disc: below and above the webs have the same segments inside
with the same pigments, and in each context the two webs agree outside. -/
structure IsContext (U : Set (ℝ × ℝ)) (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ' : Fin Γ'.numEdges → Finset (Fin N)) (δ : Fin Δ.numEdges → Finset (Fin N))
    (δ' : Fin Δ'.numEdges → Finset (Fin N)) : Prop where
  /-- The disc is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- The disc is closed. -/
  closed : IsClosed U
  /-- The first lower web ends in arcs. -/
  arcs : IsArcEnd U Γ
  /-- The first upper web ends in arcs. -/
  arcsTop : IsArcEnd U Γ'
  /-- The second lower web ends in arcs. -/
  arcs' : IsArcEnd U Δ
  /-- The second upper web ends in arcs. -/
  arcsTop' : IsArcEnd U Δ'
  /-- The lower webs have the same segments inside. -/
  inner : innerSegments U Γ = innerSegments U Δ
  /-- The upper webs have the same segments inside. -/
  innerTop : innerSegments U Γ' = innerSegments U Δ'
  /-- The first two webs have the same segments outside. -/
  outer : outerSegments U Γ = outerSegments U Γ'
  /-- The second two webs have the same segments outside. -/
  outer' : outerSegments U Δ = outerSegments U Δ'
  /-- The colouring below in the first context can be filled. -/
  fillable : IsFillable γ
  /-- The colouring above in the first context can be filled. -/
  fillableTop : IsFillable γ'
  /-- The colouring below in the second context can be filled. -/
  fillable' : IsFillable δ
  /-- The colouring above in the second context can be filled. -/
  fillableTop' : IsFillable δ'
  /-- The pigments inside agree below. -/
  colours : SameInnerColours U γ δ
  /-- The pigments inside agree above. -/
  coloursTop : SameInnerColours U γ' δ'
  /-- The pigments outside agree in the first context. -/
  coloursOuter : SameOuterColours U γ γ'
  /-- The pigments outside agree in the second context. -/
  coloursOuter' : SameOuterColours U δ δ'

/-- Two contexts without a vertex in the disc. -/
structure IsPlainContext (U : Set (ℝ × ℝ)) (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ' : Fin Γ'.numEdges → Finset (Fin N)) (δ : Fin Δ.numEdges → Finset (Fin N))
    (δ' : Fin Δ'.numEdges → Finset (Fin N)) : Prop extends IsContext U γ γ' δ δ' where
  /-- No web has a vertex in the disc. -/
  crossingless : ∀ A ∈ [Γ, Γ', Δ, Δ'], ∀ p ∈ U, ¬ A.IsVertex p

/-- Realisations of a piece in two contexts look alike. -/
theorem IsContext.looksAlike {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    {δ' : Fin Δ'.numEdges → Finset (Fin N)} (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) : LooksAlike U W V where
  strict := C.strict
  walls := RootValue.hasWalls_of_isRealizedBy C.strict C.closed hW
  walls' := RootValue.hasWalls_of_isRealizedBy C.strict C.closed hV
  arcs := C.arcs
  arcs' := C.arcs'
  inner := C.inner
  pieces := hW.1.symm.trans hV.1

end FloerLinks.Locality
