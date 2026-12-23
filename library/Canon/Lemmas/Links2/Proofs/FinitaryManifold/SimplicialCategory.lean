import Canon.CategoryTheory.Enriched.Singular
import Canon.Geometry.Manifold.Topological.Tangential
import Canon.HomologyTheories.Proofs.Sifted.ManifoldSlices
import Canon.Lemmas.Links2.Proofs.FinitaryManifold.EmbeddingCategory

/-!
# The simplicial category of finitary manifolds

`HomologyTheories.MfldCat.Objs n` is the simplicial category of finitary topological manifolds of
dimension `n`, whose simplicial sets of morphisms are the singular simplicial sets of the spaces of
embeddings.  In the universe zero it is isomorphic to the official one, the singular simplicial
category of `TopMfld n`.

## Main definition and results

* `Published2.Links.FinitarySimplicialCategory.toOfficial`: the simplicial functor that keeps the
  manifolds and the embeddings.
* `Published2.Links.FinitarySimplicialCategory.bijective_toOfficial_obj` and
  `Published2.Links.FinitarySimplicialCategory.isIso_toOfficial_map`: it is an isomorphism.
-/

open CategoryTheory MonoidalCategory HomologyTheories
open Published2.Links.FinitaryManifold (homHomeomorph topMfldEquiv)

noncomputable section

namespace Published2.Links.FinitarySimplicialCategory

variable {n : ℕ}

/-- The space of embeddings of one finitary manifold in another is the official one. -/
def homIso (M N : MfldCat.{0} n) : TopCat.of (M ⟶ N) ≅
    TopCat.of ((topMfldEquiv n).functor.obj M ⟶ (topMfldEquiv n).functor.obj N) :=
  TopCat.isoOfHomeo (homHomeomorph M N)

variable (n) in
/-- The simplicial functor from the simplicial category of finitary manifolds of the proofs to the
official one.  It keeps the underlying spaces and the families of embeddings. -/
def toOfficial :
    EnrichedFunctor SSet.{0} (MfldCat.Objs.{0} n) (SingularSimplicialCategory (TopMfld n)) where
  obj M := (topMfldEquiv n).functor.obj M
  map M N := TopCat.toSSet.map (homIso M N).hom
  map_id _ := (Category.assoc _ _ _).trans (congrArg _ (TopCat.toSSet.map_comp _ _).symm)
  map_comp M N P := by
    refine (Category.assoc _ _ _).trans <| Eq.trans ?_ <|
      (Functor.LaxMonoidal.μ_natural_assoc TopCat.toSSet (homIso M N).hom (homIso N P).hom _).symm
    exact congrArg _ ((TopCat.toSSet.map_comp _ _).symm.trans (TopCat.toSSet.map_comp _ _))

/-- The two simplicial categories have the same manifolds. -/
theorem bijective_toOfficial_obj : Function.Bijective (toOfficial n).obj :=
  Function.bijective_iff_has_inverse.2
    ⟨(topMfldEquiv n).inverse.obj, fun _ => rfl, fun _ => rfl⟩

/-- The two simplicial categories have isomorphic simplicial sets of morphisms. -/
theorem isIso_toOfficial_map (M N : MfldCat.Objs.{0} n) :
    IsIso ((toOfficial n).map M N) :=
  (TopCat.toSSet.mapIso (homIso M N)).isIso_hom

end Published2.Links.FinitarySimplicialCategory

end
