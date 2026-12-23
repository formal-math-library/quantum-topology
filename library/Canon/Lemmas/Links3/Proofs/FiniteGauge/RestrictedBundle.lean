import Canon.FiniteGauge.Pullback
import Canon.Lemmas.Links3.Proofs.FiniteGauge.Bundle
import Canon.Other.Proofs.Lemmas.FiniteGauge.DisjointUnion

/-!
# Restricting a principal bundle to a part of a disjoint union

The proofs on finite gauge theory restrict a principal bundle over a disjoint union `M ⊔ N` to the
part `M` by cutting out the points over `M`.  Officially the restriction is the pull-back along the
inclusion of `M`.  The two are isomorphic by an isomorphism that commutes with the maps to the
total space over `M ⊔ N`, and there is only one such isomorphism.

## Main results

* `Published3.Links.existsUnique_comapEmbedding_iso_pullback`: restriction along any open embedding
  is the pull-back.
* `Published3.Links.existsUnique_leftBundle_iso_pullback`: the restriction to the first part of a
  disjoint union is the pull-back along its inclusion.
-/

open CategoryTheory Topology Published3.Links.GaugeBundle

namespace Published3.Links

variable {G : Type} [Group G] {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- **Restriction along an open embedding is the pull-back.**  There is exactly one isomorphism
from the restriction to the pull-back that commutes with the maps to the total space over `Z`. -/
theorem existsUnique_comapEmbedding_iso_pullback (P : Canon.FiniteGauge.PrincipalBundle G Z)
    (j : C(X, Z)) (hj : IsOpenEmbedding j) :
    ∃! φ : toOfficial (P.comapEmbedding j hj) ≅ (toOfficial P).pullback j,
      ∀ p, (φ.hom.toFun p).1.2 = P.comapEmbeddingMap j hj p := by
  have hproj := P.proj_comapEmbeddingMap j hj
  let f : toOfficial (P.comapEmbedding j hj) ⟶ (toOfficial P).pullback j :=
    { toFun := fun p => ⟨((P.comapEmbedding j hj).proj p, P.comapEmbeddingMap j hj p),
        (hproj p).symm⟩
      continuous_toFun := ((P.comapEmbedding j hj).isQuotientCoveringMap.continuous.prodMk
        (P.continuous_comapEmbeddingMap j hj)).subtype_mk _
      map_smul' := fun g p => Subtype.ext (Prod.ext
        ((P.comapEmbedding j hj).isQuotientCoveringMap.map_smul g) rfl)
      proj_toFun := fun _ => rfl }
  let g : (toOfficial P).pullback j ⟶ toOfficial (P.comapEmbedding j hj) :=
    { toFun := fun q => ⟨q.1.2, q.1.1, q.2⟩
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      map_smul' := fun _ _ => rfl
      proj_toFun := fun q => hj.injective ((hproj ⟨q.1.2, q.1.1, q.2⟩).symm.trans q.2.symm) }
  refine ⟨⟨f, g, rfl, ?_⟩, fun _ => rfl, fun φ hφ => ?_⟩
  · exact FiniteGauge.PrincipalBundleB.Hom.ext (funext fun q =>
      Subtype.ext (Prod.ext (g.proj_toFun q) rfl))
  · refine Iso.ext (FiniteGauge.PrincipalBundleB.Hom.ext (funext fun p => Subtype.ext
      (Prod.ext ?_ (hφ p))))
    exact φ.hom.proj_toFun p

/-- **Restriction to a part of a disjoint union.**  The restriction of a bundle over `M ⊔ N` to `M`
in the proofs is the official pull-back along the inclusion of `M`: there is exactly one
isomorphism between them that commutes with the maps to the total space over `M ⊔ N`. -/
theorem existsUnique_leftBundle_iso_pullback {d : ℕ} {M N : Canon.ClosedOrientedManifold d}
    (P : Canon.FiniteGauge.PrincipalBundle G (M.disjointUnion N).carrier) :
    ∃! φ : toOfficial (Canon.FiniteGauge.leftBundle P) ≅
        (toOfficial P).pullback ⟨Sum.inl, continuous_inl⟩,
      ∀ p, (φ.hom.toFun p).1.2 = P.comapEmbeddingMap Canon.inlMap IsOpenEmbedding.inl p :=
  existsUnique_comapEmbedding_iso_pullback P _ _

end Published3.Links
