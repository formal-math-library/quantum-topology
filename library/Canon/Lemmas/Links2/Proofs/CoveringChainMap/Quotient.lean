import Canon.Lemmas.CWComplex.TorsionQuotient
import Canon.Published2.CoveringChainMap

/-!
# Twisted chains of two coverings of one complex

The proofs on the torsion of quotients use the map of twisted chains of a map between two coverings
of the same CW complex.  It is the official map of twisted chains of a cellular map of coverings.

## Main results

* `Published2.Links.CoveringChainMap.isCellularLift`: maps over the base are cellular.
* `Published2.Links.CoveringChainMap.twistedQuotientMap_eq`: the maps of twisted chains agree.
-/

open Topology Topology.CWComplex Published2.CoveringChainMap Set

universe u v w

namespace Published2.Links.CoveringChainMap

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {p' : E' → X} {G G' : Type w} [Group G]
  [Group G'] [MulAction G E] [MulAction G' E'] {F : Type v} [Field F] {κ : G →* G'} {Φ : C(E, E')}

/-- An equivariant map between two coverings of a complex that lies over the complex is a cellular
map of coverings. -/
theorem isCellularLift (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) :
    IsCellularLift p p' κ Φ where
  map_smul := hΦG
  mapsTo := RelCWComplex.mapsTo_liftedSkeletonLT_of_comp_eq _ hΦ

/-- **The maps of twisted chains agree.** For an equivariant map `Φ` over the base between two
regular coverings of a CW complex, `twistedQuotientMap` is the degree `n` part of the official map
of twisted chains. -/
theorem twistedQuotientMap_eq (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G')
    (ψ : MonoidAlgebra ℤ G' →+* F) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ) :
    twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n =
      ((map hp hp' (isCellularLift hΦ hΦG) ψ).f n).hom :=
  rfl

end Published2.Links.CoveringChainMap
