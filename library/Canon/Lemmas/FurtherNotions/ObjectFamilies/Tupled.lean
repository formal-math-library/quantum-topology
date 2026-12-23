import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.CoherentJointly
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.InfinityCat.PiLift

/-!
# Simplicial categories of tuples over pointed finite sets

Let `D` be a simplicial category over pointed finite sets whose part over `⟨m⟩` is the simplicial
category of `m`-tuples of objects of `C`, with natural strictly coCartesian morphisms from a tuple
to its members. Then the fibres of the coherent nerve of `D` are the coherent nerves of these
categories. If the nerve is a coCartesian fibration, it satisfies the Segal condition, so it is a
symmetric monoidal infinity-category.

## Main definitions and results

* `FurtherNotions.ObjectTuple m C`: the simplicial category of tuples.
* `FurtherNotions.ObjectTuple.eval`, `FurtherNotions.ObjectTuple.ofObject`, `FurtherNotions.ObjectTuple.lift`:
  the functors to the members, to tuples with one member, and to tuples with given members.
* `FurtherNotions.Tupled C G`: the identification of the parts of `D` with tuples, and morphisms from a
  tuple to its members.
* `FurtherNotions.Tupled.underlyingIso`: the underlying infinity-category.
* `FurtherNotions.Tupled.isAssociatedFunctor`: functors between tuples that are associated to a map of
  pointed finite sets.
* `FurtherNotions.Tupled.isSymmetricMonoidal`
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

/-! ### Tuples -/

namespace FurtherNotions

/-- An `m`-tuple of objects. -/
structure ObjectTuple (m : ℕ) (C : Type (u + 1)) : Type (u + 1) where
  /-- The members. -/
  mem : Fin m → C

namespace ObjectTuple

open CoherentNerve

variable {m : ℕ} {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

/-- The simplicial set of morphisms of tuples. -/
def homSpace (X Y : ObjectTuple m C) : SSet.{u} where
  obj d := ∀ i, (sHom (X.mem i) (Y.mem i)).obj d
  map θ := ↾fun f i => (sHom (X.mem i) (Y.mem i)).map θ (f i)
  map_id d := ConcreteCategory.hom_ext _ _ fun f => funext fun i => by simp
  map_comp θ η := ConcreteCategory.hom_ext _ _ fun f => funext fun i => by simp

instance : EnrichedCategory SSet.{u} (ObjectTuple m C) where
  Hom := homSpace
  id X :=
    { app := fun d => ↾fun _ i => sId (X.mem i) d
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun _ => funext fun i =>
        NatTrans.naturality_apply (eId SSet (X.mem i)) θ PUnit.unit }
  comp _ _ _ :=
    { app := fun _ => ↾fun f i => sComp (f.1 i) (f.2 i)
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun f => funext fun i =>
        (sComp_map θ (f.1 i) (f.2 i)).symm }
  id_comp X _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    (funext fun i => sId_comp (f i) : (fun i => sComp (sId (X.mem i) _) (f i)) = f))
  comp_id _ Y := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    (funext fun i => sComp_id (f i) : (fun i => sComp (f i) (sId (Y.mem i) _)) = f))
  assoc _ _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    funext fun i => sComp_assoc (f.1 i) (f.2.1 i) (f.2.2 i))

instance : Category (ObjectTuple m C) where
  Hom X Y := (homSpace X Y) _⦋0⦌
  id X i := sId (X.mem i) _
  comp f g i := sComp (f i) (g i)
  id_comp f := funext fun i => sId_comp (f i)
  comp_id f := funext fun i => sComp_id (f i)
  assoc f g h := funext fun i => sComp_assoc (f i) (g i) (h i)

instance : SimplicialCategory (ObjectTuple m C) where
  toEnrichedCategory := inferInstance
  homEquiv {X Y} := (SSet.unitHomEquiv (homSpace X Y)).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp {X Y Z} f g := (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun (a : (homSpace X Y) _⦋0⦌) (b : (homSpace Y Z) _⦋0⦌) i => sComp (a i) (b i))
      ((SSet.unitHomEquiv (homSpace X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (homSpace Y Z)).apply_symm_apply g).symm)

/-- The functor to the member of index `i`, as a tuple with one member. -/
def eval (i : Fin m) : EnrichedFunctor SSet.{u} (ObjectTuple m C) (ObjectTuple 1 C) where
  obj X := ⟨fun _ => X.mem i⟩
  map X Y :=
    { app := fun d => ↾fun f _ => (show (homSpace X Y).obj d from f) i
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The functor sending an object to the tuple with one member. -/
def ofObject : EnrichedFunctor SSet.{u} C (ObjectTuple 1 C) where
  obj A := ⟨fun _ => A⟩
  map _ _ :=
    { app := fun _ => ↾fun f _ => f
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The functor to tuples with given functors to the members. -/
def lift {B : Type (u + 1)} [Category.{u} B] [SimplicialCategory B]
    (H : Fin m → EnrichedFunctor SSet.{u} B C) :
    EnrichedFunctor SSet.{u} B (ObjectTuple m C) where
  obj X := ⟨fun i => (H i).obj X⟩
  map X Y :=
    { app := fun _ => ↾fun f i => ((H i).map X Y).app _ f
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun f => funext fun i =>
        NatTrans.naturality_apply ((H i).map X Y) θ f }
  map_id X := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f => funext fun i =>
    ConcreteCategory.congr_hom (congr_app ((H i).map_id X) d) f)
  map_comp X Y Z := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f =>
    funext fun i => ConcreteCategory.congr_hom (congr_app ((H i).map_comp X Y Z) d) f)

/-- Tuples with one member have the same nerve as objects. -/
instance isIso_mapOfEnriched_ofObject : IsIso (mapOfEnriched (ofObject (C := C))) := by
  have hmap : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ),
      Function.Injective (((ofObject (C := C)).map X Y).app d) :=
    fun _ _ _ _ _ h => congrFun h (0 : Fin 1)
  have : ∀ d, IsIso ((mapOfEnriched (ofObject (C := C))).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨comp_injective (fun A B h => congrArg (fun X : ObjectTuple 1 C => X.mem 0) h) hmap,
      fun S => ?_⟩
    have hobj : ∀ a : ULift.{u} (Fin (d.unop.len + 1)), S.obj ⟨a⟩ =
        ofObject.obj ((S.obj ⟨a⟩).mem 0) := fun a =>
      congrArg mk (funext fun i => congrArg (S.obj ⟨a⟩).mem (Subsingleton.elim i 0))
    exact exists_comp_eq hmap S _ hobj fun a b d' s =>
      ⟨(show (homSpace _ _).obj d' from sCast (hobj a) (hobj b) ((S.map ⟨a⟩ ⟨b⟩).app d' s)) 0,
        funext fun i : Fin 1 => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rfl⟩
  exact NatIso.isIso_of_isIso_app _

end ObjectTuple

end FurtherNotions

/-! ### The fibres -/

namespace FurtherNotions

open CoherentNerve InfinityCat

variable {C D : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D] {G : D ⥤ FinPtd.{u + 1}}

/-- The map from the coherent nerve to the nerve of pointed finite sets that a functor gives. -/
def indexNerve (hG : IsConstantOnEdges G) : SimplicialNerve D ⟶ NFin.{u + 1} where
  app d := ↾fun S => toNerveApp hG d.unop.len S
  naturality _ _ θ := by
    ext S
    exact toNerveApp_naturality hG θ.unop S

variable (C G) in
/-- Simplicial functors that identify the tuples of objects of `C` with the parts of `D` over the
pointed finite sets, with natural strictly coCartesian morphisms from a tuple to its members. -/
structure Tupled where
  /-- The object of a tuple. -/
  fam (m : ℕ) : EnrichedFunctor SSet.{u} (ObjectTuple m C) D
  obj_fam {m : ℕ} (X : ObjectTuple m C) : G.obj ((fam m).obj X) = FinPtd.of m
  obj_injective (m : ℕ) : Function.Injective (fam m).obj
  exists_obj {m : ℕ} {A : D} (h : G.obj A = FinPtd.of m) : ∃ X, (fam m).obj X = A
  over_map {m : ℕ} {X Y : ObjectTuple m C} {d : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj d) :
    Over G (eqToHom ((obj_fam X).trans (obj_fam Y).symm)) (((fam m).map X Y).app d f)
  map_injective {m : ℕ} (X Y : ObjectTuple m C) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (((fam m).map X Y).app d)
  exists_map {m : ℕ} {X Y : ObjectTuple m C} {d : SimplexCategoryᵒᵖ}
    {f : (sHom ((fam m).obj X) ((fam m).obj Y)).obj d}
    (h : Over G (eqToHom ((obj_fam X).trans (obj_fam Y).symm)) f) :
    ∃ g, ((fam m).map X Y).app d g = f
  /-- The morphism from a tuple to a member. -/
  eval {m : ℕ} (i : Fin m) (X : ObjectTuple m C) :
    (fam m).obj X ⟶ ((ObjectTuple.eval i).comp SSet (fam 1)).obj X
  isNatural_eval {m : ℕ} (i : Fin m) :
    IsNatural (F₀ := fam m) (F₁ := (ObjectTuple.eval i).comp SSet (fam 1)) (eval i)
  map_eval {m : ℕ} (i : Fin m) (X : ObjectTuple m C) :
    G.map (eval i X) = eqToHom (obj_fam X) ≫ FinPtd.rho.{u + 1} m i ≫ eqToHom (obj_fam _).symm
  isStrictlyCoCartesian_eval {m : ℕ} (i : Fin m) (X : ObjectTuple m C) :
    IsStrictlyCoCartesian G (eval i X)

namespace Tupled

section Fibre

variable (hG : IsConstantOnEdges G) {J : Type u} [LinearOrder J]
  (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) D)

/-- All simplices of morphisms between two vertices lie over the value of the direct path. -/
theorem over_orderFunctor_map {a b : J} (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) :
    Over G ((orderFunctor hG σ).map (homOfLE hab)) ((σ.map ⟨a⟩ ⟨b⟩).app d v) := fun i =>
  (congrArg (fun w => G.map ((homEquiv' _ _).symm w)) (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩)
    (SimplexCategory.const ⦋0⦌ d.unop i).op v).symm).trans
      (map_app_vertex_eq_map_edgePath hG σ hab _)

/-- A simplex lies in the fibre over `⟨m⟩` exactly when its objects and all simplices of its
morphisms lie over that set and its identity. -/
theorem mem_fibre_iff {m : ℕ} {d : SimplexCategoryᵒᵖ} {x : (SimplicialNerve D).obj d} :
    x ∈ (fibre (indexNerve hG) (NFin.pt.{u + 1} m)).obj d ↔
      ∃ h : ∀ a, G.obj (x.obj a) = FinPtd.of m, ∀ a b e (v : (Chains a b).obj e),
        Over G (eqToHom ((h ⟨a⟩).trans (h ⟨b⟩).symm)) ((x.map ⟨a⟩ ⟨b⟩).app e v) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
    obtain ⟨hobj, hmap⟩ := (OperadicNerve.nFin_map_pt_eq_iff f _).1 hf
    refine ⟨fun a => hobj a.as.down, fun a b e v => ?_⟩
    have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
    have h₁ := over_orderFunctor_map hG x hab e v
    rwa [show (orderFunctor hG x).map (homOfLE hab) = _ from
      hmap a.down b.down (homOfLE hab)] at h₁
  · rintro ⟨hobj, hmap⟩
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const d.unop ⦋0⦌ 0, ?_⟩
    refine (OperadicNerve.nFin_map_pt_eq_iff _ _).2 ⟨fun i => hobj ⟨⟨i⟩⟩, fun i j g => ?_⟩
    have hab : (ULift.up i : ULift.{u} (Fin (d.unop.len + 1))) ≤ ULift.up j :=
      ULift.up_le.2 (leOfHom g)
    exact (over_orderFunctor_map hG x hab (op ⦋0⦌) (Chains.edge _ _ hab (op ⦋0⦌)) 0).symm.trans
      (hmap _ _ _ (Chains.edge _ _ hab (op ⦋0⦌)) 0)

end Fibre

variable (S : Tupled C G) (hG : IsConstantOnEdges G)

/-- The map from the nerve of tuples to the fibre over the pointed set of their indices. -/
def toFibre (m : ℕ) : SimplicialNerve (ObjectTuple m C) ⟶
    (fibre (indexNerve hG) (NFin.pt.{u + 1} m) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (mapOfEnriched (S.fam m)) (by
    rintro d _ ⟨T, rfl⟩
    exact (mem_fibre_iff hG).2 ⟨fun _ => S.obj_fam _, fun _ _ _ _ => S.over_map _⟩)

/-- As a map to the whole nerve it is the functor of tuples. -/
theorem toFibre_ι (m : ℕ) : S.toFibre hG m ≫ (fibre (indexNerve hG) (NFin.pt.{u + 1} m)).ι =
    mapOfEnriched (S.fam m) :=
  SSet.Subcomplex.lift_ι _ _

/-- Lying over an identification is kept by transport. -/
theorem over_sCast {A B A' B' : D} (hA : A = A') (hB : B = B') {h : G.obj A = G.obj B}
    {h' : G.obj A' = G.obj B'} {d : SimplexCategoryᵒᵖ} {f : (sHom A B).obj d}
    (hf : Over G (eqToHom h) f) : Over G (eqToHom h') (sCast hA hB f) := by
  subst hA hB
  exact hf

/-- The nerve of tuples is the fibre over the pointed set of their indices. -/
instance isIso_toFibre (m : ℕ) : IsIso (S.toFibre hG m) := by
  have : ∀ d, IsIso ((S.toFibre hG m).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => comp_injective (S.obj_injective m) S.map_injective
      (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨hobj, hmap⟩ := (mem_fibre_iff hG).1 hx
    choose X hX using fun a : ULift.{u} (Fin (d.unop.len + 1)) => S.exists_obj (hobj ⟨a⟩)
    obtain ⟨T, hT⟩ := exists_comp_eq S.map_injective x X (fun a => (hX a).symm) fun a b e v =>
      S.exists_map (over_sCast (hX a).symm (hX b).symm (hmap a b e v))
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The underlying infinity-category is the coherent nerve of the category of objects. -/
def underlyingIso : SimplicialNerve C ≅ (underlying (indexNerve hG) : SSet.{u + 1}) :=
  asIso (mapOfEnriched ObjectTuple.ofObject ≫ S.toFibre hG 1)

/-- An object goes to the tuple with one member. -/
theorem underlyingIso_hom_ι : (S.underlyingIso hG).hom ≫ (underlying (indexNerve hG)).ι =
    mapOfEnriched (ObjectTuple.ofObject.comp SSet (S.fam 1)) := by
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc, toFibre_ι]
  rfl

end Tupled

end FurtherNotions

/-! ### The Segal condition -/

namespace FurtherNotions.Tupled

open CartesianMonoidalCategory CoherentNerve InfinityCat

variable {C D : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D] {G : D ⥤ FinPtd.{u + 1}} (S : Tupled C G) (hG : IsConstantOnEdges G)

/-- A map of pointed finite sets with transported ends has the same edge. -/
theorem mk₁_eqToHom_comp {A B : FinPtd.{u + 1}} {A' B' : FinPtd.{u + 1}} (hA : A = A') (hB : B = B')
    (f : A' ⟶ B') : ComposableArrows.mk₁ (eqToHom hA ≫ f ≫ eqToHom hB.symm) =
      ComposableArrows.mk₁ f := by
  subst hA hB
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A functor between tuples with natural strictly coCartesian morphisms to its values over a map of
pointed finite sets is associated to this map. -/
theorem isAssociatedFunctor [∀ A B : D, SSet.KanComplex (sHom A B)] {m n : ℕ}
    {H : EnrichedFunctor SSet.{u} (ObjectTuple m C) (ObjectTuple n C)}
    (t : ∀ X, (S.fam m).obj X ⟶ (H.comp SSet (S.fam n)).obj X)
    (ht : IsNatural (F₀ := S.fam m) (F₁ := H.comp SSet (S.fam n)) t)
    {f : FinPtd.of.{u + 1} m ⟶ FinPtd.of n}
    (hf : ∀ X, G.map (t X) = eqToHom (S.obj_fam X) ≫ f ≫ eqToHom (S.obj_fam _).symm)
    (hc : ∀ X, IsStrictlyCoCartesian G (t X)) {e : SSet.Edge (NFin.pt.{u + 1} m) (NFin.pt n)}
    (he : e.edge = ComposableArrows.mk₁ f) : IsAssociatedFunctor (indexNerve hG) e
      (inv (S.toFibre hG m) ≫ mapOfEnriched H ≫ S.toFibre hG n) := by
  let h := transformation t ht
  have hcomp : ∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) =
      (ofNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ (t (k.obj ⟨⟨0⟩⟩))) := fun k => by
    have hid : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.stdSimplex.objMk₁ 1 :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    exact (component_eq_app_σ _ k).trans ((congrArg (fun t => h.app (op ⦋1⦌)
      ((SimplicialNerve (ObjectTuple m C)).σ 0 k, t)) hid).trans (transformation_app_edge _ ht k))
  have h₀ : SSet.ι₀ ≫ h = S.toFibre hG m ≫ (fibre (indexNerve hG) (NFin.pt.{u + 1} m)).ι := by
    rw [toFibre_ι]
    exact ι₀_comp_transformation (F₀ := S.fam m) (F₁ := H.comp SSet (S.fam n)) t ht
  have h₁ : SSet.ι₁ ≫ h = mapOfEnriched H ≫ S.toFibre hG n ≫
      (fibre (indexNerve hG) (NFin.pt.{u + 1} n)).ι := by
    rw [toFibre_ι]
    exact (ι₁_comp_transformation (F₀ := S.fam m) (F₁ := H.comp SSet (S.fam n)) t ht).trans
      (mapOfEnriched_comp _ _)
  have hover : h ≫ indexNerve hG = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    have : (NFin.{u + 1}).IsStrictSegal := inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
    refine cylinder_hom_ext ?_ ?_ fun k => ?_
    · rw [← Category.assoc, h₀, Category.assoc, fibre_ι_comp, SSet.comp_const,
        ι₀_snd_yonedaEquiv_symm, e.src_eq]
    · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const,
        SSet.comp_const, ι₁_snd_yonedaEquiv_symm, e.tgt_eq]
    · rw [← component_eq_app_σ, ← component_eq_app_σ, component_comp, hcomp,
        component_snd_yonedaEquiv_symm, he]
      exact (toNerveApp_ofNerve_mk₁ hG _).trans ((congrArg ComposableArrows.mk₁ (hf _)).trans
        (mk₁_eqToHom_comp (S.obj_fam _) (S.obj_fam _) _))
  refine ⟨inv (S.toFibre hG m) ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hover, whiskerRight_snd_assoc]
  · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, hcomp]
    exact isCoCartesianEdge_ofNerve_app_mk₁ G hG (indexNerve hG) (fun _ _ => rfl) _ (hc _)
  · exact (SSet.ι₀_comp_assoc _ _).trans (by rw [h₀, IsIso.inv_hom_id_assoc])
  · exact (SSet.ι₁_comp_assoc _ _).trans (by rw [h₁, Category.assoc, Category.assoc])

/-- The functors to the members identify the fibre over the pointed set of `m` elements with the
`m`-fold product of the fibre over that of one. -/
theorem isIso_pi_lift (m : ℕ) : IsIso (Limits.Pi.lift fun i : Fin m =>
    inv (S.toFibre hG m) ≫ mapOfEnriched (ObjectTuple.eval i) ≫ S.toFibre hG 1) := by
  have hinv : ∀ {l : ℕ} (d : SimplexCategoryᵒᵖ)
      (x : (fibre (indexNerve hG) (NFin.pt.{u + 1} l) : SSet.{u + 1}).obj d),
      ∃ T : (SimplicialNerve (ObjectTuple l C)).obj d, (S.toFibre hG l).app d T = x := fun d x =>
    ⟨(inv (S.toFibre hG _)).app d x,
      congrArg (fun φ => φ.app d x) (IsIso.inv_hom_id (S.toFibre hG _))⟩
  have hF : ∀ (i : Fin m) (d : SimplexCategoryᵒᵖ)
      (T : (SimplicialNerve (ObjectTuple m C)).obj d),
      (inv (S.toFibre hG m) ≫ mapOfEnriched (ObjectTuple.eval i) ≫ S.toFibre hG 1).app d
        ((S.toFibre hG m).app d T) =
          (S.toFibre hG 1).app d ((mapOfEnriched (ObjectTuple.eval i)).app d T) := fun i d T =>
    congrArg (fun φ => φ.app d T) (IsIso.hom_inv_id_assoc (S.toFibre hG m)
      (mapOfEnriched (ObjectTuple.eval i) ≫ S.toFibre hG 1))
  have hinj : ∀ d, Function.Injective ((S.toFibre hG 1).app d) := fun d =>
    ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((S.toFibre hG 1).app d)))).1
  have hmap : ∀ (X Y : ObjectTuple m C) (d : SimplexCategoryᵒᵖ) (f g : (sHom X Y).obj d),
      (∀ i, ((ObjectTuple.eval i).map X Y).app d f = ((ObjectTuple.eval i).map X Y).app d g) →
        f = g := fun _ _ _ _ _ h => funext fun i => congrFun (h i) (0 : Fin 1)
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
  · obtain ⟨T, rfl⟩ := hinv d x
    obtain ⟨T', rfl⟩ := hinv d y
    have h' : ∀ i, (mapOfEnriched (ObjectTuple.eval i)).app d T =
        (mapOfEnriched (ObjectTuple.eval i)).app d T' :=
      fun i => hinj d ((hF i d T).symm.trans ((h i).trans (hF i d T')))
    refine congrArg ((S.toFibre hG m).app d) (comp_jointly_injective
      (G := fun i => ObjectTuple.eval (m := m) (C := C) i)
      (fun ⟨X⟩ ⟨Y⟩ hXY => congrArg ObjectTuple.mk (funext fun i => ?_)) hmap h')
    exact congrArg (fun Z : ObjectTuple 1 C => Z.mem 0) (hXY i)
  · choose T hT using fun i => hinv d (z i)
    obtain ⟨T', hT'⟩ := exists_comp_eq_family (G := fun i => ObjectTuple.eval (m := m) (C := C) i)
      (fun Z => ⟨⟨fun i => (Z i).mem 0⟩, fun i => congrArg ObjectTuple.mk (funext fun j =>
        congrArg (Z i).mem (Subsingleton.elim 0 j))⟩) hmap
      (fun X Y d w => ⟨fun i => (show (ObjectTuple.homSpace _ _).obj d from w i) (0 : Fin 1),
        fun i => funext fun j : Fin 1 => by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          rfl⟩) T
    exact ⟨(S.toFibre hG m).app d T', fun i => (hF i d T').trans
      ((congrArg ((S.toFibre hG 1).app d) (hT' i)).trans (hT i))⟩

include S in
/-- **A coCartesian simplicial category of tuples is a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal [∀ A B : D, SSet.KanComplex (sHom A B)]
    (h : IsCoCartesianFibration (indexNerve hG)) : IsSymmetricMonoidal (indexNerve hG) where
  isCoCartesianFibration := h
  segal m := by
    have : SSet.InnerFibration (indexNerve hG) := h.1
    have := S.isIso_pi_lift hG m
    exact ⟨fun i => inv (S.toFibre hG m) ≫ mapOfEnriched (ObjectTuple.eval i) ≫ S.toFibre hG 1,
      fun i => S.isAssociatedFunctor hG (S.eval i) (S.isNatural_eval i) (S.map_eval i)
        (S.isStrictlyCoCartesian_eval i) rfl, isEquivalence_of_isIso _⟩

end FurtherNotions.Tupled

end
