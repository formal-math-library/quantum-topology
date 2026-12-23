import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.InfinityCat.SimplicialSubcategory

/-!
# Coherent nerves of simplicial categories of different universes

A simplicial functor between simplicial categories whose mapping objects lie in different universes
gives a map of coherent nerves.

## Main definitions

* `CoherentNerve.FunctorAcross C D`: simplicial functors between different universes.
* `CoherentNerve.FunctorAcross.onSimplex F S`: the image of a simplex of the coherent nerve.
-/

universe v v' v'' u u' u''

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

namespace Chains

variable {J : Type v} {J' : Type v'} [LinearOrder J] [LinearOrder J']

/-- The image of a chain of paths under a monotone map to a linear order of another universe. -/
def pushAcross (f : J →o J') {i j : J} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    (Chains (f i) (f j)).obj d :=
  s ⋙
    { obj := fun I => (show SimplicialThickening.Path (f i) (f j) from
        { I := f '' I.I
          left := Set.mem_image_of_mem f I.left
          right := Set.mem_image_of_mem f I.right
          left_le := by
            rintro _ ⟨k, hk, rfl⟩
            exact f.monotone (I.left_le k hk)
          le_right := by
            rintro _ ⟨k, hk, rfl⟩
            exact f.monotone (I.le_right k hk) })
      map := fun h => ⟨⟨⟨Set.image_mono h.1.1.1⟩⟩⟩ }

theorem pushAcross_obj (f : J →o J') {i j : J} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (k : Fin (d.unop.len + 1)) : ((pushAcross f s).obj k).I = f '' (s.obj k).I :=
  rfl

theorem pushAcross_map (f : J →o J') {i j : J} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains i j).obj d) :
    pushAcross f ((Chains i j).map θ s) = (Chains (f i) (f j)).map θ (pushAcross f s) :=
  rfl

theorem pushAcross_id (f : J →o J') (i : J) (d : SimplexCategoryᵒᵖ) :
    pushAcross f (id i d) = id (f i) d :=
  ext fun _ => Set.image_singleton

theorem pushAcross_comp (f : J →o J') {i j k : J} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (t : (Chains j k).obj d) : pushAcross f (comp s t) = comp (pushAcross f s) (pushAcross f t) :=
  ext fun _ => Set.image_union _ _ _

end Chains

/-- The vertices of a simplex in another universe. -/
def vertexAcross (n : ℕ) : ULift.{v'} (Fin (n + 1)) →o ULift.{v} (Fin (n + 1)) where
  toFun i := ⟨i.down⟩
  monotone' _ _ h := h

/-- A simplicial functor between simplicial categories of different universes. -/
structure FunctorAcross (C : Type u) [Category.{v} C] [SimplicialCategory C] (D : Type u')
    [Category.{v'} D] [SimplicialCategory D] where
  /-- The value at an object. -/
  obj : C → D
  /-- The value at a simplex of a mapping object. -/
  map : ∀ {X Y : C} {d : SimplexCategoryᵒᵖ}, (sHom X Y).obj d → (sHom (obj X) (obj Y)).obj d
  /-- It commutes with the simplicial operators. -/
  map_map : ∀ {X Y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (sHom X Y).obj d),
    map ((sHom X Y).map θ s) = (sHom (obj X) (obj Y)).map θ (map s)
  /-- It respects identities. -/
  map_id : ∀ (X : C) (d : SimplexCategoryᵒᵖ), map (sId X d) = sId (obj X) d
  /-- It respects composition. -/
  map_comp : ∀ {X Y Z : C} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d) (t : (sHom Y Z).obj d),
    map (sComp s t) = sComp (map s) (map t)

namespace FunctorAcross

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type u'} [Category.{v'} D]
  [SimplicialCategory D] (F : FunctorAcross C D) {n : ℕ}

/-- The image of a simplex of the coherent nerve. -/
noncomputable def onSimplex
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    EnrichedFunctor SSet.{v'} (SimplicialThickening (ULift.{v'} (Fin (n + 1)))) D :=
  Diagram.toFunctor (obj := fun i => F.obj (S.obj ⟨vertexAcross n i⟩))
    { app := fun a b d s => F.map ((S.map _ _).app d (Chains.pushAcross (vertexAcross n) s))
      app_map := fun a b d d' θ s => by
        rw [Chains.pushAcross_map, ← F.map_map]
        exact congrArg F.map (NatTrans.naturality_apply (S.map _ _) θ _)
      app_id := fun a d => by
        rw [Chains.pushAcross_id, map_app_chainsId, F.map_id]
      app_comp := fun a c b d s t => by
        rw [Chains.pushAcross_comp, map_app_chainsComp, F.map_comp] }

theorem onSimplex_map {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    F.onSimplex ((SimplicialNerve C).map f.op S) =
      (SimplicialNerve D).map f.op (F.onSimplex S) := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine congrArg (fun t => (⟨_, _, F.map ((S.map _ _).app d t)⟩ : Σ X Y : D, (sHom X Y).obj d)) ?_
  refine Chains.ext fun k => (Set.image_image _ _ _).trans ?_
  exact (Set.image_image (vertexAcross n) f.toOrderHom.uliftMap (s.obj k).I).symm

/-- A functor that undoes another on the mapping objects undoes it on the coherent nerve. -/
theorem onSimplex_onSimplex (G : FunctorAcross D C)
    (h : ∀ {X Y : C} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d),
      (⟨_, _, G.map (F.map s)⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X, Y, s⟩)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    G.onSimplex (F.onSimplex S) = S := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine (h _).trans ?_
  refine congrArg (fun t => (⟨_, _, (S.map _ _).app d t⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
  refine Chains.ext fun k => ?_
  exact (Set.image_image _ _ _).trans (Set.image_id _)

/-- The functor between the underlying categories. -/
noncomputable def functor : C ⥤ D where
  obj := F.obj
  map {X Y} f := (homEquiv' _ _).symm (F.map (homEquiv' X Y f))
  map_id X := by
    rw [Equiv.symm_apply_eq, homEquiv'_id, homEquiv'_id]
    exact F.map_id X _
  map_comp f g := by
    rw [Equiv.symm_apply_eq, homEquiv'_comp, homEquiv'_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact F.map_comp _ _

/-- The image of a simplex on the edges of the simplex. -/
theorem underlying_onSimplex_edgePath
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    (underlying (F.onSimplex S)).map (edgePath (⟨i⟩ : ULift.{v'} (Fin (n + 1))) ⟨j⟩ hij) =
      F.functor.map ((underlying S).map (edgePath (⟨i⟩ : ULift.{v} (Fin (n + 1))) ⟨j⟩ hij)) := by
  rw [underlying_map, underlying_map]
  refine congrArg (homEquiv' _ _).symm (Eq.trans ?_ (congrArg F.map
    ((homEquiv' (S.obj _) (S.obj _)).apply_symm_apply _)).symm)
  refine congrArg (fun t => F.map ((S.map _ _).app _ t)) (Chains.ext fun k => ?_)
  exact Set.image_pair _ _ _

/-- The edge of a morphism goes to the edge of its image. -/
theorem onSimplex_mk₁ {X Y : C} (f : X ⟶ Y) :
    F.onSimplex (n := 1) ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (ofNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ (F.functor.map f)) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans (congrArg (fun g : F.obj X ⟶ F.obj Y =>
    (ofNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ?_)
  exact (F.underlying_onSimplex_edgePath _ _).trans (congrArg F.functor.map
    (underlying_ofOrderFunctor_map_edgePath _ _ _ _))

/-- The chain of a simplex under a functor constant on edges. -/
theorem toNerveApp_onSimplex {E : Type*} [Category E] {H : D ⥤ E} (hH : IsConstantOnEdges H)
    (hG : IsConstantOnEdges (F.functor ⋙ H))
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    toNerveApp hH n (F.onSimplex S) = toNerveApp hG n S :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg H.map (F.underlying_onSimplex_edgePath S (leOfHom f)))

/-- The full part of a simplicial category on a family of objects. -/
def full {O : Type u''} (o : O → D) : InfinityCat.SimplicialSubcategory D O where
  obj := o
  hom _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- The functor to the full part on its values. -/
noncomputable def toFull : FunctorAcross C (full F.obj).Obj where
  obj X := X
  map s := ⟨F.map s, trivial⟩
  map_map θ s := Subtype.ext (F.map_map θ s)
  map_id X d := Subtype.ext ((F.map_id X d).trans
    (congrArg (fun φ => φ.app d PUnit.unit) ((full F.obj).inclusion.map_id X)).symm)
  map_comp s t := Subtype.ext (F.map_comp s t)

variable (hF : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ),
  Function.Bijective fun s : (sHom X Y).obj d => F.map s)

/-- The inverse of a functor that is bijective on the mapping objects. -/
noncomputable def ofFull : FunctorAcross (full F.obj).Obj C where
  obj X := X
  map {X Y d} s := (Equiv.ofBijective _ (hF X Y d)).symm s.1
  map_map {X Y _ _} θ s := (Equiv.symm_apply_eq _).2 ((congrArg _
    ((Equiv.ofBijective _ (hF X Y _)).apply_symm_apply s.1)).symm.trans (F.map_map θ _).symm)
  map_id X d := (Equiv.symm_apply_eq _).2 ((congrArg (fun φ => φ.app d PUnit.unit)
    ((full F.obj).inclusion.map_id X)).trans (F.map_id X d).symm)
  map_comp {X Y Z _} s t := (Equiv.symm_apply_eq _).2 ((congrArg₂ sComp
    ((Equiv.ofBijective _ (hF X Y _)).apply_symm_apply s.1)
    ((Equiv.ofBijective _ (hF Y Z _)).apply_symm_apply t.1)).symm.trans (F.map_comp _ _).symm)

theorem ofFull_toFull
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    (F.ofFull hF).onSimplex (F.toFull.onSimplex S) = S :=
  onSimplex_onSimplex _ _ (fun {X Y d} s => congrArg
    (fun t => (⟨X, Y, t⟩ : Σ X Y : C, (sHom X Y).obj d))
      ((Equiv.ofBijective _ (hF X Y d)).symm_apply_apply s)) S

theorem toFull_ofFull (S : EnrichedFunctor SSet.{v'}
    (SimplicialThickening (ULift.{v'} (Fin (n + 1)))) (full F.obj).Obj) :
    F.toFull.onSimplex ((F.ofFull hF).onSimplex S) = S :=
  onSimplex_onSimplex _ _ (fun {X Y d} s => congrArg
    (fun t => (⟨X, Y, t⟩ : Σ X Y : (full F.obj).Obj, (sHom X Y).obj d))
      (Subtype.ext ((Equiv.ofBijective _ (hF X Y d)).apply_symm_apply
        (show ((full F.obj).hom X Y : SSet.{v'}).obj d from s).1))) S

end FunctorAcross

end CoherentNerve
