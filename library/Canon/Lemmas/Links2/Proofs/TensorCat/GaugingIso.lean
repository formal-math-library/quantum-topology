/-
Invertible 2-morphisms of the two bicategories of the gauging correspondence.
-/
import Canon.Lemmas.TensorCat.Gauging.BicategoryIso

/-!
# Invertible 2-morphisms of the gauging bicategories

The gauging correspondence compares braided fusion categories that contain `Rep(G)` with braided
`G`-crossed fusion categories. The proofs build an invertible 2-morphism of either bicategory from a
natural isomorphism `e` of the underlying functors. It is the official 2-morphism with underlying
transformation `e`, and every invertible 2-morphism arises from exactly one `e`.

## Main results

* `Published2.Links.TensorCat.containing_isoMk_eq_iff`,
  `Published2.Links.TensorCat.existsUnique_containing_isoMk`: for categories containing `Rep(G)`.
* `Published2.Links.TensorCat.crossed_isoMk_eq_iff`,
  `Published2.Links.TensorCat.existsUnique_crossed_isoMk`: for braided `G`-crossed categories.
-/

open CategoryTheory TensorCat

universe w w' v u

namespace Published2.Links.TensorCat

section Containing

variable {k : Type w} [Field k] {G : Type w} [Group G]
  {X Y : BraidedFusionContainingRep.{w, v, u} k G} {F F' : X ⟶ Y}

/-- An invertible 2-morphism between functors of braided fusion categories containing `Rep(G)` is
the one built from `e` exactly when its underlying transformation is `e`. -/
theorem containing_isoMk_eq_iff (e : F.functor ≅ F'.functor) (he : NatTrans.IsMonoidal e.hom)
    (comm : ∀ V, e.hom.app (X.embedding.obj V) ≫ F'.compIso.hom.app V = F.compIso.hom.app V)
    (f : F ≅ F') : BraidedFusionContainingRep.isoMk e he comm = f ↔ f.hom.app = e.hom :=
  ⟨fun h => h ▸ rfl, fun h => Iso.ext (BraidedFusionContainingRep.hom₂_ext h.symm)⟩

/-- Every invertible 2-morphism between functors of braided fusion categories containing `Rep(G)` is
built from exactly one natural isomorphism. -/
theorem existsUnique_containing_isoMk (f : F ≅ F') :
    ∃! e : F.functor ≅ F'.functor, ∃ he comm, BraidedFusionContainingRep.isoMk e he comm = f := by
  refine ⟨⟨f.hom.app, f.inv.app, congrArg BraidedFusionContainingRep.Hom₂.app f.hom_inv_id,
    congrArg BraidedFusionContainingRep.Hom₂.app f.inv_hom_id⟩, ⟨f.hom.isMonoidal, f.hom.comm,
    (containing_isoMk_eq_iff _ _ _ _).2 rfl⟩, ?_⟩
  rintro e ⟨he, comm, h⟩
  exact Iso.ext ((containing_isoMk_eq_iff e he comm f).1 h).symm

end Containing

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {X Y : BraidedGCrossedFusion.{w, w', v, u} k G} {F F' : X ⟶ Y}

/-- An invertible 2-morphism between functors of braided `G`-crossed fusion categories is the one
built from `e` exactly when its underlying transformation is `e`. -/
theorem crossed_isoMk_eq_iff (e : F.functor ≅ F'.functor) (he : NatTrans.IsMonoidal e.hom)
    (comm : ∀ (g : G) (A : X.carrier),
      (F.η g).hom.app A ≫ (Y.crossed.action.F g).map (e.hom.app A) =
        e.hom.app ((X.crossed.action.F g).obj A) ≫ (F'.η g).hom.app A)
    (f : F ≅ F') : BraidedGCrossedFusion.isoMk e he comm = f ↔ f.hom.app = e.hom :=
  ⟨fun h => h ▸ rfl, fun h => Iso.ext (BraidedGCrossedFusion.hom₂_ext h.symm)⟩

/-- Every invertible 2-morphism between functors of braided `G`-crossed fusion categories is built
from exactly one natural isomorphism. -/
theorem existsUnique_crossed_isoMk (f : F ≅ F') :
    ∃! e : F.functor ≅ F'.functor, ∃ he comm, BraidedGCrossedFusion.isoMk e he comm = f := by
  refine ⟨⟨f.hom.app, f.inv.app, congrArg BraidedGCrossed.Hom₂.app f.hom_inv_id,
    congrArg BraidedGCrossed.Hom₂.app f.inv_hom_id⟩, ⟨f.hom.isMonoidal, f.hom.comm,
    (crossed_isoMk_eq_iff _ _ _ _).2 rfl⟩, ?_⟩
  rintro e ⟨he, comm, h⟩
  exact Iso.ext ((crossed_isoMk_eq_iff e he comm f).1 h).symm

end Published2.Links.TensorCat
