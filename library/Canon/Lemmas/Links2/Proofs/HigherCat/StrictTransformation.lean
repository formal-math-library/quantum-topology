import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.Published2.StrictTransformation

/-!
# Strict and homotopy coherent transformations

For diagrams `F`, `G` of simplicial sets the proofs use the simplicial set of maps whose
`m`-simplices are the natural transformations from `F × Δ[m]` to `G`, and compare it with the
homotopy coherent transformations through an injectively fibrant replacement of `G`.  Officially the
strict transformations are the hom object of the category of diagrams enriched over simplicial sets,
and the comparison map regards one of them as a coherent transformation with constant homotopies.

## Main definitions

* `Published2.Links.StrictTransformation.mapSpaceIso`: the two simplicial sets of strict
  transformations are isomorphic.

## Main results

* `Published2.Links.StrictTransformation.mapSpaceIso_comp_toCoherent`: under this isomorphism the
  two comparison maps are equal.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open Enriched.FunctorCategory (enrichedHom enrichedHomπ enrichedHom_condition)

noncomputable section

namespace Published2.Links.StrictTransformation

/-- A map from the product of a simplicial set with a simplex, as a simplex of the simplicial set
of maps. -/
def curryHom {A B : SSet.{u}} {Δ : SimplexCategoryᵒᵖ} (f : A ⊗ SSet.stdSimplex.obj Δ.unop ⟶ B) :
    Functor.HomObj A B (coyoneda.obj (op Δ)) where
  app k s := ↾fun x => f.app k (x, SSet.stdSimplex.objEquiv.symm s.unop)
  naturality g s := by
    ext x
    exact ConcreteCategory.congr_hom (f.naturality g) (⟨x, SSet.stdSimplex.objEquiv.symm s.unop⟩ :
      (A ⊗ SSet.stdSimplex.obj Δ.unop).obj _)

/-- A simplex of the simplicial set of maps, as a map from the product with a simplex. -/
def uncurryHom {A B : SSet.{u}} {Δ : SimplexCategoryᵒᵖ}
    (h : Functor.HomObj A B (coyoneda.obj (op Δ))) : A ⊗ SSet.stdSimplex.obj Δ.unop ⟶ B where
  app k := ↾fun a => h.app k (SSet.stdSimplex.objEquiv a.2).op a.1
  naturality k l g := by
    ext ⟨x, s⟩
    exact ConcreteCategory.congr_hom (h.naturality g (SSet.stdSimplex.objEquiv s).op) x

variable {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{u})

/-- The value of a simplex of maps of diagrams at an object. -/
def component (d : D) : Canon.mapSpace F G ⟶ Functor.functorHom (F.obj d) (G.obj d) where
  app _ := ↾fun φ => curryHom (φ.app d)
  naturality _ _ _ := rfl

/-- A simplex of maps of diagrams as one of official strict transformations. -/
def toStrict : Canon.mapSpace F G ⟶ enrichedHom SSet.{u} F G :=
  end_.lift (component F G) fun d e g => by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => ?_
    refine Functor.HomObj.ext (funext₂ fun k s => ?_)
    ext x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) k)
      (⟨x, SSet.stdSimplex.objEquiv.symm s.unop⟩ :
        (F.obj d ⊗ SSet.stdSimplex.obj Δ.unop).obj k)).symm

/-- A simplex of official strict transformations as one of maps of diagrams. -/
def ofStrict : enrichedHom SSet.{u} F G ⟶ Canon.mapSpace F G where
  app Δ := ↾fun ψ =>
    { app := fun d => uncurryHom ((enrichedHomπ SSet.{u} F G d).app Δ ψ)
      naturality := fun d e g => by
        refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_
        exact (ConcreteCategory.congr_hom (Functor.HomObj.congr_app (ConcreteCategory.congr_hom
          (NatTrans.congr_app (enrichedHom_condition SSet.{u} F G g) Δ) ψ) k
            (SSet.stdSimplex.objEquiv s).op) x).symm }
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun ψ => NatTrans.ext (funext fun d => ?_)
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_
    exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app
      (NatTrans.naturality_apply (enrichedHomπ SSet.{u} F G d) f ψ) k
        (SSet.stdSimplex.objEquiv s).op) x

/-- The official strict transformations of a map of diagrams have its values. -/
theorem toStrict_π (d : D) : toStrict F G ≫ enrichedHomπ SSet.{u} F G d = component F G d :=
  end_.lift_π _ _ d

/-- **Strict natural transformations.**  The simplicial set of maps of diagrams of the proofs is
isomorphic to the official one of strict transformations, with the same values at the objects. -/
def mapSpaceIso : Canon.mapSpace F G ≅ enrichedHom SSet.{u} F G where
  hom := toStrict F G
  inv := ofStrict F G
  hom_inv_id := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext
      (funext fun d => ?_)
    refine (congrArg uncurryHom
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toStrict_π F G d) Δ) φ)).trans ?_
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_
    rfl
  inv_hom_id := by
    refine end_.hom_ext fun d => SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ψ => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toStrict_π F G d) Δ) _).trans ?_
    rfl

/-- **The comparison of strict with homotopy coherent transformations.**  For diagrams on the index
category of the symmetric monoidal `n`-fold Segal spaces the comparison map of the proofs is the
official one. -/
theorem mapSpaceIso_comp_toCoherent {n : ℕ} (F G : CobordismLow.Powers.Diagram n) :
    (mapSpaceIso F G).hom ≫ StrictTransformation.toCoherent F G =
      CobordismLow.Powers.toCoherentNat F G := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext
    (funext fun m => funext fun σ => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨x, t, s⟩ := z
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (toStrict_π F G σ.right) Δ) φ
  have h₂ := ConcreteCategory.congr_hom (Functor.HomObj.congr_app h₁ l
    (SSet.stdSimplex.objEquiv s).op) ((F.map σ.hom).app l x)
  refine h₂.trans ?_
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality σ.hom) l)
      (⟨x, s⟩ : (F.obj σ.left ⊗ SSet.stdSimplex.obj Δ.unop).obj l)
  refine h₃.trans ?_
  change (G.map σ.hom).app l ((φ.app σ.left).app l (x, s)) =
    (G.map (𝟙 σ.left ≫ σ.hom)).app l ((SSet.yonedaEquiv.symm ((φ.app σ.left).app l (x, s))).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))
  rw [Category.id_comp]
  exact congrArg ((G.map σ.hom).app l) ((G.obj σ.left).map_id_apply l _).symm

end Published2.Links.StrictTransformation
