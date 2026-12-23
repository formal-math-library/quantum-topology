import Canon.Lemmas.Links2.Proofs.CharacterVariety.UniversalRepresentation
import Canon.Lemmas.Port.CharacterVariety.GroupEquiv
import Canon.Published2.SL2RepRing

/-!
# The representation rings of isomorphic groups

In the proofs an isomorphism of groups `e` induces the isomorphism
`Port.CharacterVariety.representationRingCongr e` of their representation rings in `SL₂(ℂ)`.  It is
the official `Published2.SL2RepRing.congr`, under the unique isomorphisms with the official rings
that carry universal matrices to universal matrices.

## Main results

* `Published2.Links.CharacterVariety.congr_apply_equiv`
-/

open Port.CharacterVariety
open CharacterVariety (RepRing)

noncomputable section

namespace Published2.Links.CharacterVariety

variable {G H : Type*} [Group G] [Group H]

/-- **The isomorphism of an isomorphism of groups.**  Under the isomorphisms of the representation
rings that carry universal matrices to universal matrices, the isomorphism that an isomorphism of
groups induces in the proofs is the official one. -/
theorem congr_apply_equiv (e : G ≃* H)
    (eG : representationRing G ≃ₐ[ℂ] RepRing ℂ G)
    (hG : ∀ g, (universalMatrix G g).map eG = RepRing.univMatrix ℂ G g)
    (eH : representationRing H ≃ₐ[ℂ] RepRing ℂ H)
    (hH : ∀ h, (universalMatrix H h).map eH = RepRing.univMatrix ℂ H h)
    (x : representationRing G) :
    SL2RepRing.congr ℂ e (eG x) = eH (representationRingCongr e x) := by
  suffices h : (SL2RepRing.congr ℂ e).toAlgHom.comp eG.toAlgHom =
      eH.toAlgHom.comp (representationRingCongr e).toAlgHom from DFunLike.congr_fun h x
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun y => ?_)
  refine (congrArg (SL2RepRing.congr ℂ e)
    (congrFun (congrFun (hG y.1) y.2.1) y.2.2)).trans ?_
  refine (congrFun (congrFun (SL2RepRing.map_mapHom ℂ e.toMonoidHom y.1) y.2.1) y.2.2).trans ?_
  refine (congrFun (congrFun (hH (e y.1)) y.2.1) y.2.2).symm.trans (congrArg eH ?_)
  exact (evalRepresentation_universalMatrix
    ((universalRepresentation H).comp e.toMonoidHom) y.1 y.2.1 y.2.2).symm

end Published2.Links.CharacterVariety
