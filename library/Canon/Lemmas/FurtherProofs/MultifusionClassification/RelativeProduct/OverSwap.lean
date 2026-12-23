import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverAssociativity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.SwapMaps

/-!
# Commutativity of the product over super vector spaces

The product over `sVect` of linear Gray categories with central functors from `sVect` is
commutative, naturally in the two factors and compatibly with restrictions of the sets of objects.

## Main definitions

* `overSwap X V`: the exchange of the factors.

## Main results

* `isDenseEmbedding_overSwap`: it is bijective on objects and on 1- and 2-morphisms.
* `overSwap_naturality`: it is natural and compatible with restrictions.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct Cells
open HigherFusion.CentralCat (reindexHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {ι κ : Type}
  {X Y V W : CentralCat.{u, u} k ι (SuperVec k).1}

/-- The exchange of the factors of a product over `sVect`. -/
noncomputable def overSwap (X V : CentralCat.{u, u} k ι (SuperVec k).1) : over X V ⟶ over V X :=
  eqToHom (over_eq X V) ≫ secondSwap V X ≫ eqToHom (over_eq V X).symm

theorem overSwap_heq (X V : CentralCat.{u, u} k ι (SuperVec k).1) :
    overSwap X V ≍ secondSwap V X :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The exchange is bijective on objects and on 1- and 2-morphisms. -/
theorem isDenseEmbedding_overSwap (X V : CentralCat.{u, u} k ι (SuperVec k).1) :
    IsDenseEmbedding (overSwap X V).functor :=
  isDenseEmbedding_of_heq (over_eq X V) (over_eq V X) (overSwap_heq X V)
    (isDenseEmbedding_secondSwap V X)

/-- The exchange is natural. -/
theorem overMap_comp_overSwap (Φ : X ⟶ Y) (Ψ : V ⟶ W) :
    overMap Φ Ψ ≫ overSwap Y W = overSwap X V ≫ overMap Ψ Φ :=
  eq_of_heq ((heq_comp (over_eq X V) (over_eq Y W) (over_eq W Y) (overMap_heq Φ Ψ)
    (overSwap_heq Y W)).trans ((heq_of_eq (mapSecond_comp_secondSwap Ψ Φ)).trans
      (heq_comp (over_eq X V) (over_eq V X) (over_eq W Y) (overSwap_heq X V)
        (overMap_heq Ψ Φ)).symm))

/-- The exchange is compatible with restrictions. -/
theorem overSwap_reindex (c : κ → ι) (X V : CentralCat.{u, u} k ι (SuperVec k).1) :
    (productOverReindex c X (𝟭 _) V).hom ≫ reindexHom c (overSwap X V) =
      overSwap (X.reindex c) (V.reindex c) ≫ (productOverReindex c V (𝟭 _) X).hom := by
  have e₁ := congrArg (fun Z => Z.reindex c) (over_eq X V)
  have e₂ := congrArg (fun Z => Z.reindex c) (over_eq V X)
  have h := reindexHom_heq c (over_eq X V) (over_eq V X) (overSwap_heq X V)
  exact eq_of_heq ((heq_comp (over_eq _ _) e₁ e₂ (productOverReindex_heq c X V) h).trans
    ((heq_of_eq (secondSwap_reindex V X c)).trans (heq_comp (over_eq _ _) (over_eq _ _) e₂
      (overSwap_heq _ _) (productOverReindex_heq c V X)).symm))

/-- The exchange is natural for morphisms to restrictions. -/
theorem overSwap_naturality (c : κ → ι) {A B : CentralCat.{u, u} k κ (SuperVec k).1}
    (f : A ⟶ X.reindex c) (g : B ⟶ V.reindex c) :
    (overMap f g ≫ (productOverReindex c X (𝟭 _) V).hom) ≫ reindexHom c (overSwap X V) =
      overSwap A B ≫ overMap g f ≫ (productOverReindex c V (𝟭 _) X).hom :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (overSwap_reindex c X V)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (overMap_comp_overSwap f g)).trans
      (Category.assoc _ _ _))))

end FurtherProofs.MultifusionClassification
