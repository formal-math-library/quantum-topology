import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentIso
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Tupled

/-!
# The Cartesian operad of infinity-categories is symmetric monoidal

The part of the Cartesian operad over the pointed set `⟨m⟩` is the coherent nerve of the category of
`m`-tuples of infinity-categories, so the operad satisfies the Segal condition: infinity-categories
under product are a symmetric monoidal infinity-category.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2.

## Main definitions and results

* `FurtherNotions.CartesianTuples.tupled`: the identification of the parts with tuples.
* `FurtherNotions.CartesianTuples.isSymmetricMonoidal_proj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory

noncomputable section

namespace FurtherNotions.CartesianTuples

open CoherentNerve InfinityCat CatFamily

variable {m : ℕ} (X Y : ObjectTuple m CatObj.{u})

/-- The family of a tuple. -/
abbrev famObj : CatFamily.{u} :=
  ⟨m, X.mem⟩

variable {X} in
/-- The product of the members that an identity sends to `j` is the member `j`. -/
def toMember (j : Fin m) : (famObj X).inputs some j ⟶ (X.mem j).carrier :=
  piSSetProj (X := fun i : {i : Fin m // some i = some j} => (X.mem i.1).carrier) ⟨j, rfl⟩

instance (j : Fin m) : IsIso (toMember (X := X) j) := by
  refine ⟨piSSetLift fun i => eqToHom (congrArg (fun k => (X.mem k).carrier)
    (Option.some.inj i.2).symm), piSSet_hom_ext fun i => ?_, rfl⟩
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = j := Option.some.inj hi
  rfl

/-- The simplices of morphisms of tuples, as simplices of morphisms of families. -/
def famMap : sHom X Y ⟶ sHom (famObj X) (famObj Y) where
  app d := ↾fun f => ⟨some, fun j =>
    (coreMap (precompSimplices (toMember (X := X) j) (Y.mem j).carrier)).app d
      ((show (ObjectTuple.homSpace X Y).obj d from f) j)⟩
  naturality _ _ _ := rfl

variable (m) in
/-- The functor from tuples to families. -/
def fam : EnrichedFunctor SSet.{u} (ObjectTuple m CatObj.{u}) CatFamily.{u} where
  obj X := famObj X
  map X Y := famMap X Y
  map_id X := by
    ext d ⟨⟩
    exact mapObj_ext rfl fun j c f x => rfl
  map_comp X Y Z := by
    ext d ⟨f, g⟩
    exact mapObj_ext rfl fun j c h x => rfl

/-- Composition with an isomorphism of sources is a bijection on the simplices of functors. -/
theorem bijective_coreMap_precompSimplices {A A' : SSet.{u}} (R : A' ⟶ A) [IsIso R] (B : SSet.{u})
    (d : SimplexCategoryᵒᵖ) : Function.Bijective ((coreMap (precompSimplices R B)).app d) := by
  have h {P Q : SSet.{u}} (a : P ⟶ Q) (b : Q ⟶ P) (hab : b ≫ a = 𝟙 Q)
      (s : (core (sHom Q B) : SSet.{u}).obj d) : (coreMap (precompSimplices b B)).app d
        ((coreMap (precompSimplices a B)).app d s) = s := by
    refine Subtype.ext (Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact congrArg (evalSimplex s.1 c f) (ConcreteCategory.congr_hom (congr_app hab c) z)
  exact Function.bijective_iff_has_inverse.2
    ⟨_, h R (inv R) (IsIso.inv_hom_id R), h (inv R) R (IsIso.hom_inv_id R)⟩

/-- Isomorphisms of the members make an isomorphism of families. -/
def isoOfMembers {X Y : Fin m → CatObj.{u}} (f : ∀ j, (X j).carrier ≅ (Y j).carrier) :
    Iso (C := CatFamily.{u}) ⟨m, X⟩ ⟨m, Y⟩ where
  hom := homMk _ _ some fun j => toMember (X := ⟨X⟩) j ≫ (f j).hom
  inv := homMk _ _ some fun j => toMember (X := ⟨Y⟩) j ≫ (f j).inv
  hom_inv_id := mapObj_ext rfl fun j c _ x =>
    ConcreteCategory.congr_hom (congr_app (f j).hom_inv_id c) (x ⟨j, rfl⟩)
  inv_hom_id := mapObj_ext rfl fun j c _ x =>
    ConcreteCategory.congr_hom (congr_app (f j).inv_hom_id c) (x ⟨j, rfl⟩)

/-- A morphism of families whose operations are isomorphisms is strictly coCartesian. -/
theorem isStrictlyCoCartesian_homMk {X Y : CatFamily.{u}} (α : Fin X.card → Option (Fin Y.card))
    (f : ∀ j, X.inputs α j ⟶ Y.member j) (hf : ∀ j, IsIso (f j)) :
    IsStrictlyCoCartesian indexFunctor (homMk X Y α f) := by
  let g : X.collected α ≅ Y :=
    isoOfMembers (X := (X.collected α).2) (Y := Y.2) fun j : Fin Y.card => (asIso (f j) :)
  have e : X.collect α ≫ g.hom = homMk X Y α f :=
    mapObj_ext (funext fun i => Option.bind_fun_some (α i)) fun j c h x => rfl
  exact e ▸ (X.isStrictlyCoCartesian_collect α).comp_iso g

variable {X Y}

/-- The index `i` is the one that `ρ^i` keeps. -/
theorem rho_self (i : Fin m) (j : Fin 1) : FinPtd.rho.{u + 1} m i i = some j :=
  (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The product of the members that `ρ^i` keeps is the member `i`. -/
def ofRho (X : ObjectTuple m CatObj.{u}) (i : Fin m) (j : Fin 1) :
    (famObj X).inputs (FinPtd.rho.{u + 1} m i) j ⟶ (X.mem i).carrier :=
  piSSetProj (X := fun k : {k : Fin m // FinPtd.rho.{u + 1} m i k = some j} => (X.mem k.1).carrier)
    ⟨i, rho_self i j⟩

/-- Only `i` is kept by `ρ^i`. -/
theorem eq_of_rho {i k : Fin m} {j : Fin 1} (h : FinPtd.rho.{u + 1} m i k = some j) : k = i := by
  by_contra hne
  exact nomatch (if_neg hne).symm.trans h

/-- The product of the members over `ρ^i` is the member `i`. -/
theorem isIso_ofRho (i : Fin m) (j : Fin 1) : IsIso (ofRho X i j) := by
  refine ⟨piSSetLift fun k => eqToHom (congrArg (fun l => (X.mem l).carrier)
    (eq_of_rho k.2).symm), piSSet_hom_ext fun k => ?_, rfl⟩
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = i := eq_of_rho hk
  rfl

/-- The morphism from a tuple to its member of index `i`. -/
def evalHom (i : Fin m) (X : ObjectTuple m CatObj.{u}) :
    famObj X ⟶ famObj ((ObjectTuple.eval i).obj X) :=
  homMk _ _ (FinPtd.rho.{u + 1} m i) (ofRho X i)

/-- The projection of a tuple to its member `i` is strictly coCartesian. -/
theorem isStrictlyCoCartesian_evalHom (i : Fin m) (X : ObjectTuple m CatObj.{u}) :
    IsStrictlyCoCartesian indexFunctor (evalHom i X) :=
  isStrictlyCoCartesian_homMk (X := famObj X) (Y := famObj ((ObjectTuple.eval i).obj X))
    (FinPtd.rho.{u + 1} m i) (ofRho X i) (isIso_ofRho i)

/-- The parts of the Cartesian operad over pointed finite sets are the tuples. -/
def tupled : Tupled CatObj.{u} CatFamily.indexFunctor.{u} where
  fam := fam
  obj_fam _ := rfl
  obj_injective m := by
    rintro ⟨X⟩ ⟨Y⟩ h
    exact congrArg ObjectTuple.mk (eq_of_heq (Sigma.mk.inj h).2)
  exists_obj {m A} h := by
    obtain ⟨n, X⟩ := A
    obtain rfl : n = m := congrArg ULift.down h
    exact ⟨⟨X⟩, rfl⟩
  over_map f := (over_indexFunctor_iff _ _).2 rfl
  map_injective X Y d f g h := funext fun j => (bijective_coreMap_precompSimplices _ _ d).1
    (congrFun (eq_of_heq (Sigma.mk.inj h).2) j)
  exists_map {m X Y d f} h := by
    obtain ⟨α, f⟩ := f
    obtain rfl : α = some := (over_indexFunctor_iff _ _).1 h
    choose g hg using fun j => (bijective_coreMap_precompSimplices (toMember (X := X) j)
      (Y.mem j).carrier d).2 (f j)
    exact ⟨g, Sigma.ext rfl (heq_of_eq (funext hg))⟩
  eval := evalHom
  isNatural_eval i _ _ _ _ := mapObj_ext (funext fun k => Option.bind_fun_some _)
    fun _ _ _ _ => rfl
  map_eval i X := funext fun k => (Option.bind_fun_some _).symm
  isStrictlyCoCartesian_eval := isStrictlyCoCartesian_evalHom

/-- **Infinity-categories under product are a symmetric monoidal infinity-category.** -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal CatInftyTimes.proj.{u} :=
  tupled.isSymmetricMonoidal isConstantOnEdges_indexFunctor
    CatInftyTimes.isCoCartesianFibration_proj

end FurtherNotions.CartesianTuples

end
