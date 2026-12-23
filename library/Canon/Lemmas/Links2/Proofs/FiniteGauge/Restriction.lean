/-
The restriction of a principal bundle along an open embedding, as a pull-back.
-/
import Canon.FiniteGauge.Pullback
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.Lemmas.FiniteGauge.DisjointUnion

/-!
# The restriction of a principal bundle

In the proofs a principal bundle is restricted along an open embedding by taking the part of the
total space over the image, and a bundle over a disjoint union is restricted to its two parts.  The
restriction is isomorphic to the official pull-back.

## Main definitions

* `Published2.Links.FiniteGauge.comapEmbeddingHom`: the isomorphism of the restriction along an open
  embedding and the pull-back.

## Main results

* `Published2.Links.FiniteGauge.isIsomorphic_rightBundle`: the restriction to the second part of a
  disjoint union.
-/

open CategoryTheory Topology

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {G : Type} [Group G]

/-- The morphism from the restriction of a bundle `P` along an open embedding `j` in the proofs to
the official pull-back of `P` along `j`: it sends a point of the total space of `P` to the pair of
the point of the base under it and the point itself. -/
noncomputable def comapEmbeddingHom {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (P : Canon.FiniteGauge.PrincipalBundle G Z) (j : C(X, Z)) (hj : IsOpenEmbedding j) :
    principalBundle (P.comapEmbedding j hj) ⟶ (principalBundle P).pullback j where
  toFun p := ⟨((P.comapEmbedding j hj).proj p, P.comapEmbeddingMap j hj p),
    (P.proj_comapEmbeddingMap j hj p).symm⟩
  continuous_toFun :=
    ((P.comapEmbedding j hj).isQuotientCoveringMap.toIsQuotientMap.continuous.prodMk
      (P.continuous_comapEmbeddingMap j hj)).subtype_mk _
  map_smul' g _ := Subtype.ext
    (Prod.ext ((P.comapEmbedding j hj).isQuotientCoveringMap.map_smul g) rfl)
  proj_toFun _ := rfl

/-- **The restrictions agree**: the restriction in the proofs of a bundle over a disjoint union to
the second part is isomorphic to the official pull-back of the bundle along the inclusion of that
part. -/
theorem isIsomorphic_rightBundle {d : ℕ} {M N : Canon.ClosedOrientedManifold d}
    (P : Canon.FiniteGauge.PrincipalBundle G (M.disjointUnion N).carrier) :
    IsIsomorphic (principalBundle (Canon.FiniteGauge.rightBundle P))
      ((principalBundle P).pullback
        (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, M.carrier ⊕ N.carrier))) :=
  ⟨asIso (comapEmbeddingHom P Canon.inrMap IsOpenEmbedding.inr)⟩

end Published2.Links.FiniteGauge
