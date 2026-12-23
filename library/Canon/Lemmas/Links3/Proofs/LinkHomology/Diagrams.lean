import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.CategoryTheory.Bicategory.BurnsideCube
import Canon.Lemmas.Burnside.IdentityBoxes
import Canon.Lemmas.Links3.Proofs.LinkHomology.NormalLax
import Canon.Other.Proofs.LinkHomology.Spectrum.BurnsideDiagram

/-!
# Diagrams in the Burnside category

A diagram on a category with values in the Burnside category is recorded in some proofs by its sets
and spans (`Canon.LinkHomology.BurnsideFunctor`); officially it is a strictly unitary lax functor.
Every lax functor gives such span data and is determined by them, and all span data arise in this
way, up to isomorphism.

## Main results

* `Published3.Links.Diagrams.toDiagram`: the span data of a lax functor.
* `Published3.Links.Diagrams.toDiagram_injective`: a lax functor is determined by its span data.
* `Published3.Links.Diagrams.exists_iso_toDiagram`: all span data arise.
-/

open CategoryTheory Bicategory Burnside
open Canon.LinkHomology (BurnsideFunctor)

universe v u

namespace Published3.Links.Diagrams

variable {C : Type u} [Category.{v} C]

section

variable (L : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{0})

/-- The left unit law of a lax functor, for composites that are given up to equality. -/
theorem unit_compHom {x y : C} {f f' : x ⟶ y} (h : 𝟙 x ≫ f = f') :
    (λ_ (L.map f.toLoc)).inv ≫ L.mapId ⟨x⟩ ▷ L.map f.toLoc ≫ compHom L (𝟙 x) f f' h =
      castHom L ((Category.id_comp f).symm.trans h) := by
  subst h
  rw [show compHom L (𝟙 x) f (𝟙 x ≫ f) rfl = L.mapComp (𝟙 x).toLoc f.toLoc from Category.comp_id _]
  exact mapComp_id_left_eqToHom L f.toLoc (Category.id_comp _)

/-- The right unit law of a lax functor, for composites that are given up to equality. -/
theorem compHom_unit {x y : C} {f f' : x ⟶ y} (h : f ≫ 𝟙 y = f') :
    (ρ_ (L.map f.toLoc)).inv ≫ L.map f.toLoc ◁ L.mapId ⟨y⟩ ≫ compHom L f (𝟙 y) f' h =
      castHom L ((Category.comp_id f).symm.trans h) := by
  subst h
  rw [show compHom L f (𝟙 y) (f ≫ 𝟙 y) rfl = L.mapComp f.toLoc (𝟙 y).toLoc from Category.comp_id _]
  exact mapComp_id_right_eqToHom L f.toLoc (Category.comp_id _)

/-- **The span data of a lax functor** to the Burnside category. -/
def toDiagram : BurnsideFunctor C where
  obj x := (L.obj ⟨x⟩).carrier
  hom f := (L.map f.toLoc).carrier
  finite_obj x := (L.obj ⟨x⟩).finite
  finite_hom f := (L.map f.toLoc).finite
  src {_ _ f} a := (L.map f.toLoc).source a
  tgt {_ _ f} a := (L.map f.toLoc).target a
  idEquiv x := (L.mapId ⟨x⟩).toEquiv
  src_idEquiv x a := (L.mapId ⟨x⟩).source_comm a
  tgt_idEquiv x a := (L.mapId ⟨x⟩).target_comm a
  comp h := (cubePairEquiv _ _).trans (compHom L _ _ _ h).toEquiv
  src_comp h p := (compHom L _ _ _ h).source_comm ⟨p.1, p.2.symm⟩
  tgt_comp h p := (compHom L _ _ _ h).target_comm ⟨p.1, p.2.symm⟩
  comp_idEquiv_right {_ _ f} a :=
    congrArg (fun η => η.toEquiv a) (unit_compHom L (Category.id_comp f))
  comp_idEquiv_left {_ _ f} a :=
    congrArg (fun η => η.toEquiv a) (compHom_unit L (Category.comp_id f))
  comp_assoc e₁ e₂ e₃ e₄ a b c hab hbc :=
    (congrArg (fun η => η.toEquiv ⟨(c, ⟨(b, a), hab.symm⟩), hbc.symm⟩)
      (compHom_assoc L _ _ _ e₁ e₂ e₄ e₃)).symm

end

/-- An isomorphism of span data: bijections of the sets and of the spans that commute with the legs,
the units and the comparison bijections. -/
structure Iso (F G : BurnsideFunctor C) where
  /-- The bijection at an object. -/
  obj : ∀ x, F.obj x ≃ G.obj x
  /-- The bijection of the spans of a morphism. -/
  hom : ∀ {x y : C} (f : x ⟶ y), F.hom f ≃ G.hom f
  src_hom : ∀ {x y : C} (f : x ⟶ y) (a : F.hom f), G.src (hom f a) = obj x (F.src a)
  tgt_hom : ∀ {x y : C} (f : x ⟶ y) (a : F.hom f), G.tgt (hom f a) = obj y (F.tgt a)
  hom_idEquiv : ∀ (x : C) (a : F.obj x), hom (𝟙 x) (F.idEquiv x a) = G.idEquiv x (obj x a)
  hom_comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (e : f ≫ g = h) (a : F.hom f)
    (b : F.hom g) (hab : F.src b = F.tgt a),
    hom h (F.comp e ⟨(b, a), hab⟩) =
      G.comp e ⟨(hom g b, hom f a), by rw [src_hom, tgt_hom, hab]⟩

variable (F : BurnsideFunctor C)

/-- The span of a morphism, as a correspondence. -/
def span {x y : C} (f : x ⟶ y) :
    (⟨F.obj x, F.finite_obj x⟩ : FiniteSet.{0}) ⟶ ⟨F.obj y, F.finite_obj y⟩ :=
  ⟨F.hom f, F.finite_hom f, F.src, F.tgt⟩

/-- The comparison bijection of a composite, as a morphism of correspondences. -/
def spanComp {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (e : f ≫ g = h) :
    span F f ≫ span F g ⟶ span F h :=
  ⟨(cubePairEquiv _ _).symm.trans (F.comp e), fun _ => F.src_comp _ _, fun _ => F.tgt_comp _ _⟩

/-- The unit bijection of an object, as a morphism of correspondences. -/
def spanId (x : C) : 𝟙 (⟨F.obj x, F.finite_obj x⟩ : FiniteSet.{0}) ⟶ span F (𝟙 x) :=
  ⟨F.idEquiv x, F.src_idEquiv x, F.tgt_idEquiv x⟩

/-- A comparison bijection, followed by an identification of morphisms. -/
theorem spanComp_eqToHom {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h h' : x ⟶ z} (e : f ≫ g = h)
    (e' : h = h') :
    spanComp F e ≫ eqToHom (congrArg (span F) e') = spanComp F (e.trans e') := by
  subst e'
  exact Category.comp_id _

/-- The left unit law of span data. -/
theorem spanId_comp {x y : C} {f f' : x ⟶ y} (e : 𝟙 x ≫ f = f') :
    (λ_ (span F f)).inv ≫ spanId F x ▷ span F f ≫ spanComp F e =
      eqToHom (congrArg (span F) ((Category.id_comp f).symm.trans e)) := by
  obtain rfl : f = f' := (Category.id_comp f).symm.trans e
  exact Correspondence.hom_ext F.comp_idEquiv_right

/-- The right unit law of span data. -/
theorem comp_spanId {x y : C} {f f' : x ⟶ y} (e : f ≫ 𝟙 y = f') :
    (ρ_ (span F f)).inv ≫ span F f ◁ spanId F y ≫ spanComp F e =
      eqToHom (congrArg (span F) ((Category.comp_id f).symm.trans e)) := by
  obtain rfl : f = f' := (Category.comp_id f).symm.trans e
  exact Correspondence.hom_ext F.comp_idEquiv_left

/-- The lax functor of span data, before its units are made strict. -/
def lax : LocallyDiscrete C ⥤ᴸ FiniteSet.{0} where
  obj x := ⟨F.obj x.as, F.finite_obj x.as⟩
  map f := span F f.as
  map₂ η := eqToHom (congrArg (fun f => span F f.as) (LocallyDiscrete.eq_of_hom η))
  map₂_id _ := rfl
  map₂_comp _ _ := (eqToHom_trans _ _).symm
  mapId x := spanId F x.as
  mapComp f g := spanComp F rfl
  mapComp_naturality_left η g := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  mapComp_naturality_right f _ _ η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map₂_associator f g h :=
    (congrArg (_ ≫ ·) (spanComp_eqToHom F rfl (Category.assoc f.as g.as h.as))).trans
      (Correspondence.hom_ext fun _ => (F.comp_assoc rfl rfl rfl _ _ _ _ _ _).symm)
  map₂_leftUnitor f := (spanId_comp F rfl).symm
  map₂_rightUnitor f := (comp_spanId F rfl).symm

/-- The units of the lax functor of span data are invertible. -/
instance isIso_mapId (x : LocallyDiscrete C) : IsIso ((lax F).mapId x) :=
  inferInstanceAs (IsIso (Correspondence.isoOfHom (spanId F x.as)).hom)

/-- The span data of the strictly unitary functor are the given ones. -/
noncomputable def toDiagramIso : Iso (toDiagram (NormalLax.normalize (lax F))) F where
  obj _ := Equiv.refl _
  hom f := (NormalLax.mapIso (lax F) f.toLoc).hom.toEquiv
  src_hom f a := (NormalLax.mapIso (lax F) f.toLoc).hom.source_comm a
  tgt_hom f a := (NormalLax.mapIso (lax F) f.toLoc).hom.target_comm a
  hom_idEquiv x a :=
    congrArg (fun η => η.toEquiv a) (NormalLax.eqToHom_mapIso_id (lax F) ⟨x⟩)
  hom_comp {x y z f g h} e a b hab := by
    subst e
    have key : compHom (NormalLax.normalize (lax F)) f g (f ≫ g) rfl ≫
          (NormalLax.mapIso (lax F) (f ≫ g).toLoc).hom =
        (NormalLax.mapIso (lax F) f.toLoc).hom ▷ NormalLax.map (lax F) g.toLoc ≫
          (lax F).map f.toLoc ◁ (NormalLax.mapIso (lax F) g.toLoc).hom ≫ spanComp F rfl := by
      rw [show compHom (NormalLax.normalize (lax F)) f g (f ≫ g) rfl =
        NormalLax.mapComp (lax F) f.toLoc g.toLoc from Category.comp_id _]
      exact NormalLax.mapComp_mapIso_hom (lax F) f.toLoc g.toLoc
    let p : (NormalLax.map (lax F) f.toLoc ≫ NormalLax.map (lax F) g.toLoc).carrier :=
      ⟨(b, a), hab.symm⟩
    exact congrArg (fun η => Correspondence.Hom.toEquiv η p) key

/-- The lax functor of the span data of a strictly unitary lax functor is that functor. -/
theorem lax_toDiagram (L : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{0}) :
    lax (toDiagram L) = L.toLaxFunctor := by
  obtain ⟨⟨⟨⟨⟨obj, map⟩, map₂⟩, map₂_id, _⟩, _, _, _, _, _, _, _⟩, _, _⟩ := L
  obtain rfl : @map₂ = fun {_ _ _ _} η => eqToHom (congrArg map (LocallyDiscrete.eq_of_hom η)) := by
    funext a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    exact map₂_id f
  rfl

/-- A strictly unitary lax functor is determined by its span data. -/
theorem toDiagram_injective : Function.Injective (toDiagram (C := C)) := fun L L' h => by
  have h' := (lax_toDiagram L).symm.trans ((congrArg lax h).trans (lax_toDiagram L'))
  cases L
  cases L'
  congr

/-- **Diagrams in the Burnside category.** All span data are those of a strictly unitary lax
functor, up to isomorphism. -/
theorem exists_iso_toDiagram :
    ∃ L : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{0},
      Nonempty (Iso (toDiagram L) F) :=
  ⟨_, ⟨toDiagramIso F⟩⟩

/-- Span data on the cube are those of a functor on the cube. -/
theorem exists_cubeFunctor {n : ℕ} (F : BurnsideFunctor (Cube n)) :
    ∃ L : BurnsideCube.CubeFunctor.{0} n, Nonempty (Iso (toDiagram L) F) :=
  exists_iso_toDiagram F

end Published3.Links.Diagrams
