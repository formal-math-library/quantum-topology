import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Basic
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Tupled

/-!
# Finite families of objects are a symmetric monoidal infinity-category

If a simplicial category has finite coproducts for its enrichment and Kan complexes as mapping
objects, then its finite families are a symmetric monoidal infinity-category over pointed finite
sets: its coherent nerve, with the coproduct as tensor product. For Kan complexes this is the
symmetric monoidal infinity-category of spaces under disjoint union.

## Main definitions and results

* `FurtherNotions.ObjectFam.tupled`: the families over `⟨m⟩` are the tuples.
* `FurtherNotions.ObjectFam.isSymmetricMonoidal_proj`
* `FurtherNotions.objectFamNerve.underlyingIso`: the underlying infinity-category, with
  `FurtherNotions.ObjectFam.single`.
* `FurtherNotions.ObjectFam.isCoproduct_of_bijective`
* `FurtherNotions.ObjectFam.hasFiniteCoproducts_kan`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

/-! ### The symmetric monoidal infinity-category -/

namespace FurtherNotions

open CoherentNerve InfinityCat

variable {C : Type 1} [Category.{0} C] [SimplicialCategory C]

namespace ObjectFam

/-- One isomorphism exhibits its target as a coproduct. -/
theorem isCoproduct_of_isIso {ι : Type} {M : ι → C} {S : C} (inc : ∀ i, M i ⟶ S) (i₀ : ι)
    (hι : ∀ i, i = i₀) (h₀ : IsIso (inc i₀)) : IsCoproduct inc := fun Z d => by
  refine ⟨fun x y h => ?_, fun z => ⟨sComp (constSimplex (inv (inc i₀)) d) (z i₀), ?_⟩⟩
  · have h' := congrArg (sComp (constSimplex (inv (inc i₀)) d)) (congrFun h i₀)
    dsimp only at h'
    rwa [← sComp_assoc, ← sComp_assoc, sComp_constSimplex, IsIso.inv_hom_id, constSimplex_id,
      sId_comp, sId_comp] at h'
  · funext i
    obtain rfl := hι i
    dsimp only
    rw [← sComp_assoc, sComp_constSimplex, IsIso.hom_inv_id, constSimplex_id, sId_comp]

variable {m : ℕ}

variable (m) in
/-- The functor from tuples to finite families. -/
def ofTuple : EnrichedFunctor SSet.{0} (ObjectTuple m C) (ObjectFam C) where
  obj X := ⟨m, X.mem⟩
  map X Y :=
    { app := fun d => ↾fun f i => some ⟨i, (show (ObjectTuple.homSpace X Y).obj d from f) i⟩
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The morphism from the family of a tuple to its member of index `i`. -/
def evalHom (i : Fin m) (X : ObjectTuple m C) :
    (ofTuple m).obj X ⟶ ((ObjectTuple.eval i).comp SSet (ofTuple 1)).obj X := fun j : Fin m =>
  if h : j = i then some ⟨(0 : Fin 1), homEquiv' _ _ (eqToHom (congrArg X.mem h))⟩ else none

/-- The member `i` goes to itself by the identity. -/
theorem evalHom_self (i : Fin m) (X : ObjectTuple m C) :
    evalHom i X i = some ⟨(0 : Fin 1), homEquiv' _ _ (𝟙 (X.mem i))⟩ :=
  dif_pos rfl

/-- Every other member is dropped. -/
theorem evalHom_of_ne {i j : Fin m} (X : ObjectTuple m C) (h : j ≠ i) :
    evalHom i X j = none :=
  dif_neg h

/-- It lies over `ρ^i`. -/
theorem index_evalHom (i : Fin m) (X : ObjectTuple m C) :
    index (d := op ⦋0⦌) (evalHom i X) = FinPtd.rho.{1} m i := by
  funext j
  by_cases h : j = i
  · subst h
    exact (congrArg (Option.map Sigma.fst) (evalHom_self j X)).trans (if_pos rfl).symm
  · exact (congrArg (Option.map Sigma.fst) (evalHom_of_ne X h)).trans (if_neg h).symm

/-- The morphisms to the members of index `i` are natural. -/
theorem isNatural_evalHom (i : Fin m) : IsNatural (F₀ := ofTuple (C := C) m)
    (F₁ := (ObjectTuple.eval i).comp SSet (ofTuple 1)) (evalHom i) := by
  intro X Y d x
  funext j
  by_cases h : j = i
  · subst h
    refine (sComp_apply _ (constSimplex_apply (evalHom_self j X) d)).trans ?_
    refine Eq.trans ?_ (sComp_apply (constSimplex (evalHom j Y) d) (i := j)
      (x := ((ofTuple m).map X Y).app d x) rfl).symm
    refine Eq.trans ?_ (congrArg (Option.map _) (constSimplex_apply (evalHom_self j Y) d)).symm
    refine congrArg (fun z => some (⟨(0 : Fin 1), z⟩ : Σ _ : Fin 1, (sHom (X.mem j)
      (Y.mem j)).obj d)) ?_
    let y : (sHom (X.mem j) (Y.mem j)).obj d := (show (ObjectTuple.homSpace X Y).obj d from x) j
    exact ((congrArg (fun z => sComp z y) (constSimplex_id (X.mem j) d)).trans (sId_comp y)).trans
      ((congrArg (sComp y) (constSimplex_id (Y.mem j) d)).trans (sComp_id y)).symm
  · refine (sComp_apply_none _ (constSimplex_apply_none (evalHom_of_ne X h) d)).trans ?_
    refine Eq.trans ?_ (sComp_apply (constSimplex (evalHom i Y) d) (i := j)
      (x := ((ofTuple m).map X Y).app d x) rfl).symm
    exact (congrArg (Option.map _) (constSimplex_apply_none (evalHom_of_ne Y h) d)).symm

/-- The morphism to a member is strictly coCartesian. -/
theorem isStrictlyCoCartesian_evalHom (i : Fin m) (X : ObjectTuple m C) :
    IsStrictlyCoCartesian indexFunctor (evalHom i X) := by
  have key : ∀ (j : Fin 1) (k : Fin m), FinPtd.rho.{1} m i k = some j → k = i := fun j k hk => by
    by_contra h
    exact nomatch (if_neg h).symm.trans hk
  refine isStrictlyCoCartesian_of_isCoproduct (evalHom i X) (index_evalHom i X)
    (fun j k => eqToHom (congrArg X.mem (key j k.1 k.2))) (fun j k => ?_) fun j => ?_
  · obtain ⟨k, hk⟩ := k
    obtain rfl : k = i := key j k hk
    exact (evalHom_self k X).trans (congrArg (fun a : Fin 1 => some (⟨a, homEquiv' _ _
      (𝟙 (X.mem k))⟩ : Σ _ : Fin 1, (sHom (X.mem k) (X.mem k)) _⦋0⦌)) (Subsingleton.elim _ _))
  · exact isCoproduct_of_isIso _
      ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩
      (fun k => Subtype.ext (key j k.1 k.2))
      (inferInstanceAs (IsIso (eqToHom (rfl : X.mem i = X.mem i))))

/-- The parts of finite families over pointed finite sets are the tuples. -/
def tupled : Tupled C (indexFunctor (C := C)) where
  fam := ofTuple
  obj_fam _ := rfl
  obj_injective m := by
    rintro ⟨X⟩ ⟨Y⟩ h
    exact congrArg ObjectTuple.mk (eq_of_heq (ObjectFam.mk.inj h).2)
  exists_obj {m A} h := by
    obtain ⟨n, X⟩ := A
    obtain rfl : n = m := congrArg ULift.down h
    exact ⟨⟨X⟩, rfl⟩
  over_map f := (over_iff _ _).2 rfl
  map_injective X Y d _ _ h := funext fun i =>
    eq_of_heq (Sigma.mk.inj (Option.some.inj (congrFun h i))).2
  exists_map {m X Y d f} h := by
    have hex : ∀ i, ∃ z : (sHom (X.mem i) (Y.mem i)).obj d,
        (show (homSpace ((ofTuple m).obj X) ((ofTuple m).obj Y)).obj d from f) i =
          some ⟨i, z⟩ := fun i => by
      obtain ⟨⟨j, z⟩, h1, h2⟩ := Option.map_eq_some_iff.1 (congrFun ((over_iff _ _).1 h) i)
      obtain rfl : j = i := h2
      exact ⟨z, h1⟩
    choose w hw using hex
    exact ⟨w, funext fun i => (hw i).symm⟩
  eval := evalHom
  isNatural_eval := isNatural_evalHom
  map_eval i X := (index_evalHom i X).trans (funext fun _ => (Option.bind_fun_some _).symm)
  isStrictlyCoCartesian_eval := isStrictlyCoCartesian_evalHom

/-- **Finite families of objects are a symmetric monoidal infinity-category**, with the coproduct
as tensor product. -/
theorem isSymmetricMonoidal_proj [∀ A B : C, SSet.KanComplex (sHom A B)]
    (hC : HasFiniteCoproducts C) : IsSymmetricMonoidal (objectFamNerve.proj C) :=
  tupled.isSymmetricMonoidal isConstantOnEdges_indexFunctor (isCoCartesianFibration_proj hC)

/-- The functor sending an object to the family with one member. -/
def single : EnrichedFunctor SSet.{0} C (ObjectFam C) :=
  ObjectTuple.ofObject.comp SSet (ofTuple 1)

end ObjectFam

variable (C) in
/-- The nerve of the category of objects is the underlying infinity-category of families. -/
def objectFamNerve.underlyingIso :
    SimplicialNerve C ≅ (underlying (objectFamNerve.proj C) : SSet.{1}) :=
  ObjectFam.tupled.underlyingIso ObjectFam.isConstantOnEdges_indexFunctor

variable (C) in
/-- It sends an object to the family with one member. -/
theorem objectFamNerve.underlyingIso_hom_ι : (underlyingIso C).hom ≫
    (underlying (objectFamNerve.proj C)).ι = mapOfEnriched ObjectFam.single :=
  ObjectFam.tupled.underlyingIso_hom_ι ObjectFam.isConstantOnEdges_indexFunctor

end FurtherNotions

/-! ### Spaces under disjoint union -/

namespace FurtherNotions

open CoherentNerve InfinityCat

namespace ObjectFam

/-- Maps to a Kan complex that exhibit it as the disjoint union of their sources exhibit it as
the coproduct. -/
theorem isCoproduct_of_bijective {ι : Type} {M : ι → Kan.{0}} {S : Kan.{0}} (inc : ∀ i, M i ⟶ S)
    (h : ∀ c, Function.Bijective fun x : Σ i, (M i).obj.obj c => (inc x.1).hom.app c x.2) :
    IsCoproduct inc := by
  intro Z d
  refine ⟨fun x x' hx => ?_, fun z => ?_⟩
  · refine Functor.functorHom_ext fun c f => ?_
    ext a
    obtain ⟨⟨i, a⟩, rfl⟩ := (h c).2 a
    exact congrArg (fun ψ : (sHom (M i) Z).obj d => ψ.app c f a) (congrFun hx i)
  · choose p hp using fun c => (h c).2
    let w : ∀ i, (sHom (M i) Z).obj d := z
    have hz : ∀ (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (i : ι) (a : (M i).obj.obj c),
        (w (p c ((inc i).hom.app c a)).1).app c f (p c ((inc i).hom.app c a)).2 =
          (w i).app c f a := fun c f i a =>
      congrArg (fun x : Σ i, (M i).obj.obj c => (w x.1).app c f x.2)
        (show p c ((inc i).hom.app c a) = ⟨i, a⟩ from (h c).1 (hp c _))
    refine ⟨(show (sHom S Z).obj d from
      { app := fun c f => ↾fun a => (w (p c a).1).app c f (p c a).2
        naturality := fun {c c'} g f => by
          ext a
          obtain ⟨⟨i, a⟩, rfl⟩ := (h c).2 a
          refine (congrArg (fun b => (w (p c' b).1).app c' (f ≫ g) (p c' b).2)
            (NatTrans.naturality_apply (inc i).hom g a).symm).trans ?_
          refine (hz c' (f ≫ g) i _).trans ?_
          refine (ConcreteCategory.congr_hom ((w i).naturality g f) a).trans ?_
          exact congrArg (Z.obj.map g) (hz c f i a).symm }), ?_⟩
    funext i
    refine Functor.functorHom_ext fun c f => ?_
    ext a
    exact hz c f i a

/-- Kan complexes have a disjoint union. -/
theorem exists_disjointUnion {ι : Type} (M : ι → Kan.{0}) :
    ∃ (S : Kan.{0}) (inc : ∀ i, M i ⟶ S), ∀ c,
      Function.Bijective fun x : Σ i, (M i).obj.obj c => (inc x.1).hom.app c x.2 := by
  have : ∀ i, SSet.KanComplex (M i).obj := fun i => (M i).property
  let S : Kan.{0} :=
    ⟨HigherFusion.sigmaSpace fun i => (M i).obj, inferInstanceAs (SSet.KanComplex _)⟩
  let inc : ∀ i, M i ⟶ S := fun i =>
    ObjectProperty.homMk (HigherFusion.sigmaSpace.ι (fun i => (M i).obj) i)
  exact ⟨S, inc, fun _ => ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩⟩

/-- Finite families of Kan complexes have coproducts, their disjoint unions. -/
theorem hasFiniteCoproducts_kan : HasFiniteCoproducts Kan.{0} := fun _ _ M =>
  let ⟨S, inc, h⟩ := exists_disjointUnion M
  ⟨S, inc, isCoproduct_of_bijective inc h⟩

instance : IsSymmetricMonoidal (objectFamNerve.proj Kan.{0}) :=
  isSymmetricMonoidal_proj hasFiniteCoproducts_kan

end ObjectFam

end FurtherNotions

end
