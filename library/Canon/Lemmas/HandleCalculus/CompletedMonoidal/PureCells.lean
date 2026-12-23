/-
The values of the cells of the completed product on pure tensors.
-/
import Canon.HandleCalculus.CompletedTensor
import Canon.Lemmas.DeligneMonoidal.IsEqToHom
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.SymmetricAxioms
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.TwoUnitors

/-!
# The completed product on pure tensors

* `Completed.tensorBox`: the functors `(x, y) ↦ x ⊠ y` with `(F ⊗ G)(x ⊠ y) = F x ⊠ G y`.
* The components of every structure cell at pure tensors are identities.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open CategoryTheory.FinSemisimpleLinCat.Deligne (IsEqToHom isEqToHom_id)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k]

variable (k) in
/-- The functors of pure tensors, with the identities `(F ⊗ G)(x ⊠ y) = F x ⊠ G y`. -/
noncomputable def tensorBox : CompletedBox (assocData.{u} k) where
  box C D := box C D
  isCompletedProduct C D := CompletedSum.isKaroubiDeligneProduct_box k (Ob C) (Ob D)
  boxMap {C C' D D'} F G := NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f =>
    ((Category.comp_id _).trans (tensorHom_map_box F G f.1 f.2)).trans (Category.id_comp _).symm
  boxMap_map₂ η θ x y := (Category.comp_id _).trans
    ((tensorHom₂_app η θ x y).trans (Category.id_comp _).symm)
  boxMap_id C D x y := tensorId_hom_app x y
  boxMap_comp {C C' C'' D D' D''} F F' G G' x y := by
    refine (congrArg (· ≫ _) (tensorComp_inv_app F F' G G' x y)).trans
      ((Category.id_comp _).trans ?_)
    let p := (box C' D').obj ((linFunctor F).obj x, (linFunctor G).obj y)
    change 𝟙 ((linFunctor (tensorHom F' G')).obj p) =
      (linFunctor (tensorHom F' G')).map (𝟙 p) ≫ 𝟙 ((linFunctor (tensorHom F' G')).obj p)
    exact ((Category.comp_id _).trans ((linFunctor (tensorHom F' G')).map_id p)).symm

theorem isEqToHom_transpose_assoc {C D E : TwoVect.{u, u, u + 1} k} {x : Ob C} {y : Ob D} {z : Ob E}
    {e : (linFunctor ((assocData k).assocApp C D E)).obj
        ((tensorBox k).pure ((tensorBox k).pure x y) z) ≅
      (tensorBox k).pure x ((tensorBox k).pure y z)}
    (he : IsEqToHom e.hom) : IsEqToHom (transpose ((assocData k).assocUnitIso C D E) e).hom :=
  (he.symm_hom.map _).comp
    ((eqAlong_assocUnit ((Functor.const (Ob C)).obj x) ((Functor.const (Ob C)).obj y)
      ((Functor.const (Ob C)).obj z)).inv.out x)

theorem isEqToHom_transpose_braid {C D : TwoVect.{u, u, u + 1} k} {x : Ob C} {y : Ob D}
    {e : (linFunctor ((braiding k).bApp D C)).obj ((tensorBox k).pure y x) ≅ (tensorBox k).pure x y}
    (he : IsEqToHom e.hom) : IsEqToHom (transpose (braidUnitIso (braiding k) D C) e).hom :=
  (he.symm_hom.map _).comp
    ((eqAlong_braidUnit ((Functor.const (Ob C)).obj y)
      ((Functor.const (Ob C)).obj x)).inv.out x)

end HandleCalculus.CompletedTensor.Completed
