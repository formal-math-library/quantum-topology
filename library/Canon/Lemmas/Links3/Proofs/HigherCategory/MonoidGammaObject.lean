import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Gamma
import Canon.Published2.GammaMonoid
import Mathlib.Algebra.BigOperators.Pi

/-!
# The diagram of a commutative monoid on Segal's category

A morphism of Segal's category is a based map of finite pointed sets, recorded in one of the two
forms of the category by its values away from the base point.  The sums over its fibres do not
depend on the form.  At every multi-index `l` the diagram `Canon.monoidGammaSpace M S` is the
official Γ-set of the monoid of functions from the value of `S` at `l` to `M`.
-/

open CategoryTheory HigherCat HigherCat.Bridge Published2.GammaMonoid

namespace Published3.Links.MonoidGammaObject

/-- The sums over the fibres of a based map are the official ones. -/
theorem fibreSum_eq {M : Type*} [AddCommMonoid M] {m k : Canon.SegalGamma} (f : m ⟶ k)
    (a : Fin m.card → M) :
    Canon.fibreSum f a = (gammaSet.obj (AddCommMonCat.of M)).map (fromCanonGamma.map f) a := by
  funext j
  refine (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl).trans (Finset.sum_filter _ _).symm
  show f.toFun i = some j ↔ (finSuccEquiv _).symm (f.toFun i) = j.succ
  rw [Equiv.symm_apply_eq, finSuccEquiv_succ]

/-- The sums of functions over the fibres of a based map are taken at every argument. -/
theorem gammaSet_map_apply {M X : Type} [AddCommMonoid M] {m k : ℕ}
    (f : @Quiver.Hom SegalGamma _ m k) (a : Fin m → X → M) (j : Fin k) (x : X) :
    (gammaSet.obj (AddCommMonCat.of M)).map f (fun i => a i x) j =
      (gammaSet.obj (AddCommMonCat.of (X → M))).map f a j x := by
  change (∑ i : Fin m with f.hom.toFun i.succ = j.succ, a i x) =
    (∑ i : Fin m with f.hom.toFun i.succ = j.succ, a i) x
  exact (Finset.sum_apply _ _ _).symm

variable (M : Type) [AddCommMonoid M] {n : ℕ} (S : Canon.MultiSimplex n ⥤ Type)

/-- The monoids of functions from the values of `S` to `M`. -/
def functions : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{0} where
  obj l := AddCommMonCat.of (S.obj l.unop → M)
  map φ := AddCommMonCat.ofHom
    { toFun := fun g x => g (S.map φ.unop x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id l := by
    ext g x
    simp
  map_comp φ ψ := by
    ext g x
    simp

/-- The diagram of a commutative monoid consists of the official Γ-sets of its monoids of functions.
-/
theorem ofGammaSpace_monoidGammaSpace :
    ofGammaSpace (Canon.monoidGammaSpace M S) = (functions M S ⋙ gammaSet).flip ⋙
      (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const Type) := by
  have hobj (m : ℕ) : (ofGammaSpace (Canon.monoidGammaSpace M S)).obj m =
      ((functions M S ⋙ gammaSet).flip ⋙
        (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const Type)).obj m :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun l l' φ => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine congrArg (Functor.const SimplexCategoryᵒᵖ).map ?_
      ext g j x
      exact congrFun (Canon.fibreSum_id (m := .mk m) fun i => g i (S.map φ.unop x)) j
  refine CategoryTheory.Functor.ext hobj fun m k f => ?_
  refine NatTrans.ext (funext fun l => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg (Functor.const SimplexCategoryᵒᵖ).map ?_
  ext g j x
  let a : Fin m → S.obj l.unop → M := g
  have h1 : Canon.fibreSum (toCanonGamma.map f) (fun i => a i (S.map (𝟙 l.unop) x)) j =
      (gammaSet.obj (AddCommMonCat.of M)).map f (fun i => a i x) j := by
    rw [S.map_id, fibreSum_eq, fromCanonGamma_map_toCanonGamma]
    rfl
  exact h1.trans (gammaSet_map_apply f a j x)

end Published3.Links.MonoidGammaObject
