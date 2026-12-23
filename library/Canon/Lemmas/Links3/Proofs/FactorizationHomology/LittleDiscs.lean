import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.RectilinearFamily
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs

/-!
# The two categories of operators of the little discs operad

The official category of operators is a topological category; that of the proofs is a simplicial
category whose mapping objects consist of continuous families of rectilinear embeddings. We show
that they are isomorphic as simplicial categories, so that they have isomorphic coherent nerves,
over the nerve of finite pointed sets.

## Main results

* `littleDiscs_iso`: the two simplicial categories are isomorphic.
* `nonempty_homSpace_iso`: their mapping objects are isomorphic.
* `nerveIso_hom_comp_littleDiscsProj`, `nerveIso_hom_comp_littleDiscsProj_eq_toGamma`: the coherent
  nerves are isomorphic over the nerve of finite pointed sets.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory
open Canon (SegalGamma)
open InfinityCat (NFin FinPtd)
open InfinityCat.OperadicNerve (Fam)

namespace Published3.Links.DiscOperators

open RectilinearFamily (fam rectilinearEquiv)

variable {n : ℕ}

/-- The simplices of the mapping objects of the two categories of operators are the same families
of rectilinear embeddings. -/
def homSpaceIso (X Y : SegalGamma) : Canon.LittleDiscs.homSpace n X Y ≅
    TopCat.toSSet.obj (TopCat.of ((fam X : LittleDiscs n) ⟶ fam Y)) :=
  NatIso.ofComponents (fun L => (rectilinearEquiv.trans
    (TopCat.toSSetObjEquiv (TopCat.of ((fam X : LittleDiscs n) ⟶ fam Y)) L).symm).toIso)
      fun _ => rfl

/-- **The mapping objects** of the proofs are the singular complexes of the spaces of morphisms of
the official category of operators. -/
theorem nonempty_homSpace_iso (X Y : SegalGamma) : Nonempty (Canon.LittleDiscs.homSpace n X Y ≅
    TopCat.toSSet.obj (TopCat.of ((fam X : LittleDiscs n) ⟶ fam Y))) :=
  ⟨homSpaceIso X Y⟩

variable (n) in
/-- The simplicial functor from the category of operators of the proofs to the official one. -/
def functor : EnrichedFunctor SSet.{0} (Canon.LittleDiscs n) (LittleDiscs n) where
  obj X := fam X.index
  map X Y := (homSpaceIso X.index Y.index).hom
  map_id X := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun _ =>
    (TopCat.toSSetObjEquiv (TopCat.of ((fam X.index : LittleDiscs n) ⟶ fam X.index)) L).injective
      RectilinearFamily.rectilinearEquiv_id)
  map_comp X Y Z := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p =>
    (TopCat.toSSetObjEquiv (TopCat.of ((fam X.index : LittleDiscs n) ⟶ fam Z.index)) L).injective
      (ContinuousMap.ext fun s => (RectilinearFamily.rectilinearEquiv_comp p.1 p.2 s).trans
        (Fam.simplexMap_sComp (hC := UnitDisc.continuous_comp)
          ((homSpaceIso X.index Y.index).hom.app L p.1)
          ((homSpaceIso Y.index Z.index).hom.app L p.2) s).symm))

variable (n) in
/-- The inverse simplicial functor. -/
def inverse : EnrichedFunctor SSet.{0} (LittleDiscs n) (Canon.LittleDiscs n) where
  obj X := Canon.LittleDiscs.of ⟨X.1⟩
  map X Y := (homSpaceIso ⟨X.1⟩ ⟨Y.1⟩).inv
  map_id X := (Iso.comp_inv_eq _).2 ((functor n).map_id (Canon.LittleDiscs.of ⟨X.1⟩)).symm
  map_comp X Y Z := (Iso.comp_inv_eq _).2 <| by
    have h := (functor n).map_comp (Canon.LittleDiscs.of ⟨X.1⟩) (Canon.LittleDiscs.of ⟨Y.1⟩)
      (Canon.LittleDiscs.of ⟨Z.1⟩)
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_))
    refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    refine (congrArg₂ (fun a b => (a ⊗ₘ b) ≫ _) (Iso.inv_hom_id _) (Iso.inv_hom_id _)).trans ?_
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)

/-- **The two categories of operators of the little discs operad are isomorphic** as simplicial
categories. -/
theorem littleDiscs_iso : ∃ (F : EnrichedFunctor SSet.{0} (Canon.LittleDiscs n) (LittleDiscs n))
    (G : EnrichedFunctor SSet.{0} (LittleDiscs n) (Canon.LittleDiscs n)),
    F.comp SSet G = EnrichedFunctor.id SSet _ ∧ G.comp SSet F = EnrichedFunctor.id SSet _ :=
  ⟨functor n, inverse n,
    EnrichedFunctor.ext _ (fun _ => rfl) fun X Y =>
      (Category.comp_id _).trans (homSpaceIso X.index Y.index).hom_inv_id,
    EnrichedFunctor.ext _ (fun _ => rfl) fun X Y =>
      (Category.comp_id _).trans (homSpaceIso ⟨X.1⟩ ⟨Y.1⟩).inv_hom_id⟩

variable (n) in
/-- The coherent nerves of the two categories of operators are isomorphic. -/
def nerveIso : SSet.uliftFunctor.{1, 0}.obj (Canon.LittleDiscs.nerve n) ≅ littleDiscsOperad n :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun σ => σ.down.comp SSet (functor n)
      invFun := fun τ => ⟨τ.comp SSet (inverse n)⟩
      left_inv := fun _ => congrArg ULift.up <| EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
        (Category.comp_id _).trans <| (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (homSpaceIso _ _).hom_inv_id).trans (Category.comp_id _)
      right_inv := fun _ => EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
        (Category.comp_id _).trans <| (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (homSpaceIso _ _).inv_hom_id).trans (Category.comp_id _) })
    fun _ => rfl

/-- The finite pointed sets of the proofs as official ones. -/
def gammaFunctor : SegalGamma ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := f.toFun

/-- The nerves of the two forms of the category of finite pointed sets are isomorphic. -/
def gammaIso : SSet.uliftFunctor.{1, 0}.obj (nerve SegalGamma) ≅ NFin.{1} :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun c => c.down ⋙ gammaFunctor
      invFun := fun c => ⟨{
        obj := fun i => ⟨(c.obj i).card⟩
        map := fun f => ⟨c.map f⟩
        map_id := fun i => SegalGamma.Hom.ext (c.map_id i)
        map_comp := fun f g => SegalGamma.Hom.ext (c.map_comp f g) }⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- **The structure map of the proofs is the official one**: the isomorphism of the coherent nerves
lies over that of the nerves of finite pointed sets. -/
theorem nerveIso_hom_comp_littleDiscsProj_eq_toGamma :
    (nerveIso n).hom ≫ littleDiscsProj n =
      SSet.uliftFunctor.{1, 0}.map (Canon.LittleDiscs.toGamma n) ≫ gammaIso.hom := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  refine (congrArg (Fam.indexFunctor (UnitDisc.points n) UnitDisc.continuous_comp).map
    ((CoherentNerve.underlying_map (σ.down.comp SSet (functor n)) _).trans
      (Fam.homEquiv'_symm_eq _))).trans ?_
  exact funext (RectilinearFamily.index_rectilinearEquiv ((σ.down.map _ _).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CoherentNerve.edgePath _ _ f.le))) default)

/-- **The functor to finite pointed sets of the proofs** gives the official structure map of the
coherent nerve. -/
theorem nerveIso_hom_comp_littleDiscsProj :
    (nerveIso n).hom ≫ littleDiscsProj n =
      SSet.uliftFunctor.{1, 0}.map (Canon.LittleDiscs.projection n).toNerve ≫ gammaIso.hom :=
  nerveIso_hom_comp_littleDiscsProj_eq_toGamma

end Published3.Links.DiscOperators

end
