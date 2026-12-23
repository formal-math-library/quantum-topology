/-
Central homomorphisms between monoidal categories are braided functors to the centre.
-/
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The Drinfeld centre of a monoidal category

A monoidal category is a monoidal bicategory with identity 2-cells, and a braided one is braided as
a bicategory. Between such bicategories a central homomorphism to `C` is a braided functor to
`Center C`, and it is a Drinfeld centre if and only if this functor is an equivalence.

* `HigherFusion.braidedLocallyDiscrete B`: the braided monoidal bicategory of `B`.
* `HigherFusion.CentralHomomorphism.ofCenter`: the central homomorphism of a braided functor.
* `HigherFusion.CentralHomomorphism.toCenter`, `HigherFusion.CentralHomomorphism.braidedToCenter`:
  the braided functor of a central homomorphism.
* `HigherFusion.CentralHomomorphism.isDrinfeldCentre_iff`: Drinfeld centres.
-/

universe v u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory LocallyDiscrete
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

/-- The braided monoidal bicategory with identity 2-cells of a braided monoidal category: its
hexagonators are the two hexagon identities. -/
def braidedLocallyDiscrete (B : Type u) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] :
    BraidedMonoidalBicategory (tensorAssociator B) (pentagonator B) (pentagonator_associahedron B)
      (LocallyDiscrete.tensorUnit B) (twoUnitors B) where
  braiding := equivOfNatIso (fun X => β_ X.1.as X.2.as)
    fun f => BraidedCategory.braiding_naturality f.1.as f.2.as
  hexagonators :=
    { hexR := fun X Y W => isoOfEq (by
        show (α_ X.as Y.as W.as).hom ≫ (β_ X.as (Y.as ⊗ W.as)).hom ≫ (α_ Y.as W.as X.as).hom =
          ((β_ X.as Y.as).hom ⊗ₘ 𝟙 W.as) ≫ (α_ Y.as X.as W.as).hom ≫
            (𝟙 Y.as ⊗ₘ (β_ X.as W.as).hom)
        rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_forward])
      hexR_naturality := fun _ _ _ => Subsingleton.elim _ _
      hexS := fun X Y W => isoOfEq (by
        show (α_ X.as Y.as W.as).inv ≫ (β_ (X.as ⊗ Y.as) W.as).hom ≫ (α_ W.as X.as Y.as).inv =
          (𝟙 X.as ⊗ₘ (β_ Y.as W.as).hom) ≫ (α_ X.as W.as Y.as).inv ≫
            ((β_ X.as W.as).hom ⊗ₘ 𝟙 Y.as)
        rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_reverse])
      hexS_naturality := fun _ _ _ => Subsingleton.elim _ _ }
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _

variable {C : Type u} [Category.{v} C]

/-- An equivalence in a bicategory with identity 2-cells is an isomorphism. -/
def isoOfEquivalence {x y : LocallyDiscrete C} {f : x ⟶ y} (e : x ≌ y) (h : e.hom = f) :
    x.as ≅ y.as where
  hom := f.as
  inv := e.inv.as
  hom_inv_id := h ▸ (congrArg Discrete.as (eq_of_hom e.unit.hom)).symm
  inv_hom_id := h ▸ congrArg Discrete.as (eq_of_hom e.counit.hom)

variable [MonoidalCategory C]

/-- A half-braiding in a monoidal category is one in the bicategory with identity 2-cells. -/
def TwoHalfBraiding.ofHalfBraiding {a : C} (h : HalfBraiding a) :
    TwoHalfBraiding (monoidalBicategory C) ⟨a⟩ where
  braid := transOfNat (fun x => (h.β x.as).hom) fun f => by
    show (𝟙 a ⊗ₘ f.as) ≫ _ = _ ≫ (f.as ⊗ₘ 𝟙 a)
    rw [id_tensorHom, tensorHom_id, h.naturality]
  isEquivalence x := ⟨equivOfIso (h.β x.as), rfl⟩
  monoidality x y := isoOfEq (by
    show (α_ a x.as y.as).hom ≫ (h.β (x.as ⊗ y.as)).hom ≫ (α_ x.as y.as a).hom =
      ((h.β x.as).hom ⊗ₘ 𝟙 y.as) ≫ (α_ x.as a y.as).hom ≫ (𝟙 x.as ⊗ₘ (h.β y.as).hom)
    rw [id_tensorHom, tensorHom_id, h.monoidal]
    simp)
  monoidality_naturality _ _ := Subsingleton.elim _ _
  cocycle _ _ _ := Subsingleton.elim _ _

namespace TwoHalfBraiding

variable {a : LocallyDiscrete C} (h : TwoHalfBraiding (monoidalBicategory C) a)

/-- The components of a half-braiding in the bicategory with identity 2-cells. -/
def iso (x : C) : a.as ⊗ x ≅ x ⊗ a.as :=
  isoOfEquivalence _ (h.isEquivalence ⟨x⟩).choose_spec

/-- A half-braiding in the bicategory with identity 2-cells is one in the category. -/
def toHalfBraiding : HalfBraiding a.as where
  β := h.iso
  monoidal x y := by
    have e : (α_ a.as x y).hom ≫ (h.iso (x ⊗ y)).hom ≫ (α_ x y a.as).hom =
        ((h.iso x).hom ⊗ₘ 𝟙 y) ≫ (α_ x a.as y).hom ≫ (𝟙 x ⊗ₘ (h.iso y).hom) :=
      congrArg Discrete.as (eq_of_hom (h.monoidality ⟨x⟩ ⟨y⟩).hom)
    rw [tensorHom_id, id_tensorHom] at e
    rw [Iso.eq_inv_comp, ← cancel_mono (α_ x y a.as).hom]
    simpa using e
  naturality {x y} f := by
    have e : (𝟙 a.as ⊗ₘ f) ≫ (h.iso y).hom = (h.iso x).hom ≫ (f ⊗ₘ 𝟙 a.as) :=
      congrArg Discrete.as (eq_of_hom (h.braid.naturality
        (⟨f⟩ : (⟨x⟩ : LocallyDiscrete C) ⟶ ⟨y⟩)).hom)
    rwa [id_tensorHom, tensorHom_id] at e

end TwoHalfBraiding

/-- Morphisms of the centre commute with the half-braidings. -/
theorem centerHom_comm {X Y : Center C} (g : X ⟶ Y) (x : C) :
    (g.f ⊗ₘ 𝟙 x) ≫ (Y.2.β x).hom = (X.2.β x).hom ≫ (𝟙 x ⊗ₘ g.f) := by
  rw [tensorHom_id, id_tensorHom, g.comm]

/-- A morphism that commutes with the half-braidings is one of the centre. -/
def centerHomMk {X Y : Center C} (f : X.1 ⟶ Y.1)
    (h : ∀ x, (f ⊗ₘ 𝟙 x) ≫ (Y.2.β x).hom = (X.2.β x).hom ≫ (𝟙 x ⊗ₘ f)) : X ⟶ Y :=
  ⟨f, fun x => by rw [← tensorHom_id, h, id_tensorHom]⟩

/-- An isomorphism that commutes with the half-braidings is one of the centre. -/
def centerIsoMk {X Y : Center C} (e : X.1 ≅ Y.1)
    (h : ∀ x, (e.hom ⊗ₘ 𝟙 x) ≫ (Y.2.β x).hom = (X.2.β x).hom ≫ (𝟙 x ⊗ₘ e.hom)) : X ≅ Y :=
  have : IsIso (centerHomMk e.hom h).f := inferInstanceAs (IsIso e.hom)
  Center.isoMk (centerHomMk e.hom h)

namespace CentralHomomorphism

open Functor.LaxMonoidal

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- The tensorator of a functor to the centre, on the underlying objects. -/
theorem comp_forget_μ (G : B ⥤ Center C) [G.Monoidal] (a b : B) :
    μ (G ⋙ Center.forget C) a b = (μ G a b).f :=
  Category.id_comp _

/-- The unit comparison of a functor to the centre, on the underlying objects. -/
theorem comp_forget_ε (G : B ⥤ Center C) [G.Monoidal] : ε (G ⋙ Center.forget C) = (ε G).f :=
  Category.id_comp _

variable [BraidedCategory B]

/-- The central homomorphism of a braided functor to the centre. -/
def ofCenter (G : B ⥤ Center C) [G.Braided] : CentralHomomorphism (MZ := monoidalBicategory B)
    (braidedLocallyDiscrete B) (monoidalBicategory C) :=
  CentralHomomorphism.mk
    (toMonoidalHomomorphism := .ofData (monoidalHomomorphismData (G ⋙ Center.forget C)) (hta1 _)
      (hta2 _))
    (halfBraiding := fun a => .ofHalfBraiding (G.obj a.as).2)
    (cell := fun f x => isoOfEq (centerHom_comm (G.map f.as) x.as))
    (cell_natural := fun _ _ _ _ => Subsingleton.elim _ _)
    (cell_monoidal := fun _ _ _ => Subsingleton.elim _ _)
    (cell_map₂ := fun _ _ => Subsingleton.elim _ _)
    (cell_id := fun _ _ => Subsingleton.elim _ _)
    (cell_comp := fun _ _ _ => Subsingleton.elim _ _)
    (tensorLift := fun a b x => isoOfEq (by
      show (μ (G ⋙ Center.forget C) a.as b.as ⊗ₘ 𝟙 x.as) ≫ ((G.obj (a.as ⊗ b.as)).2.β x.as).hom =
        ((α_ (G.obj a.as).1 (G.obj b.as).1 x.as).hom ≫
          (𝟙 (G.obj a.as).1 ⊗ₘ ((G.obj b.as).2.β x.as).hom) ≫
          (α_ (G.obj a.as).1 x.as (G.obj b.as).1).inv ≫
          (((G.obj a.as).2.β x.as).hom ⊗ₘ 𝟙 (G.obj b.as).1) ≫
            (α_ x.as (G.obj a.as).1 (G.obj b.as).1).hom) ≫
          (𝟙 x.as ⊗ₘ μ (G ⋙ Center.forget C) a.as b.as)
      rw [comp_forget_μ]
      refine (centerHom_comm (μ G a.as b.as) x.as).trans ?_
      simp only [Center.tensor_fst, Center.tensor_β, Iso.trans_hom,
        MonoidalCategory.whiskerLeftIso_hom, Iso.symm_hom, MonoidalCategory.whiskerRightIso_hom,
        Category.assoc, id_tensorHom, tensorHom_id]
      rfl))
    (tensorLift_natural := fun _ _ _ _ _ => Subsingleton.elim _ _)
    (tensorLift_monoidal := fun _ _ _ _ => Subsingleton.elim _ _)
    (tensorLift_square := fun _ _ _ => Subsingleton.elim _ _)
    (tensorLift_assoc := fun _ _ _ _ => Subsingleton.elim _ _)
    (liftsUnit := ⟨fun x => isoOfEq (by
        show (ε (G ⋙ Center.forget C) ⊗ₘ 𝟙 x.as) ≫ ((G.obj (𝟙_ B)).2.β x.as).hom =
          ((λ_ x.as).hom ≫ (ρ_ x.as).inv) ≫ (𝟙 x.as ⊗ₘ ε (G ⋙ Center.forget C))
        rw [comp_forget_ε]
        exact centerHom_comm (ε G) x.as),
      fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
      fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩)
    (u := fun a b => isoOfEq (by
      show ((G.obj a.as).2.β (G.obj b.as).1).hom ≫ μ (G ⋙ Center.forget C) b.as a.as =
        μ (G ⋙ Center.forget C) a.as b.as ≫ (G.map (β_ a.as b.as).hom).f
      rw [comp_forget_μ, comp_forget_μ]
      exact congrArg Center.Hom.f (Functor.LaxBraided.braided (F := G) a.as b.as).symm))
    (u_naturality := fun _ _ => Subsingleton.elim _ _)
    (u_comm := fun _ _ _ => Subsingleton.elim _ _)
    (hexagon₁ := fun _ _ _ => Subsingleton.elim _ _)
    (hexagon₂ := fun _ _ _ => Subsingleton.elim _ _)

variable (B) in
/-- The central homomorphism of a braided category to itself, in which every object is half-braided
by the braiding. -/
def ofBraided : CentralHomomorphism (MZ := monoidalBicategory B) (braidedLocallyDiscrete B)
    (monoidalBicategory B) :=
  letI : (Center.ofBraided B).Braided :=
    { braided := fun _ _ => Center.ext _ _ ((Category.id_comp _).trans (Category.comp_id _).symm) }
  ofCenter (Center.ofBraided B)

variable (K : CentralHomomorphism (MZ := monoidalBicategory B) (braidedLocallyDiscrete B)
  (monoidalBicategory C))

/-- The functor to the centre of a central homomorphism. -/
def toCenter : B ⥤ Center C where
  obj b := ⟨(K.obj ⟨b⟩).as, (K.halfBraiding ⟨b⟩).toHalfBraiding⟩
  map {b b'} f := centerHomMk (K.map (⟨f⟩ : (⟨b⟩ : LocallyDiscrete B) ⟶ ⟨b'⟩)).as
    fun x => congrArg Discrete.as (eq_of_hom (K.cell _ ⟨x⟩).hom)
  map_id b := Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.mapId ⟨b⟩).hom))
  map_comp f g := Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.mapComp ⟨f⟩ ⟨g⟩).hom))

/-- The unit comparison of the functor to the centre. -/
def toCenterε : 𝟙_ (Center C) ≅ K.toCenter.obj (𝟙_ B) :=
  centerIsoMk (isoOfEquivalence K.ι rfl) fun x => by
    obtain ⟨t, -, -, -⟩ := K.liftsUnit
    exact congrArg Discrete.as (eq_of_hom (t ⟨x⟩).hom)

/-- The tensorator of the functor to the centre. -/
def toCenterμ (a b : B) : K.toCenter.obj a ⊗ K.toCenter.obj b ≅ K.toCenter.obj (a ⊗ b) :=
  centerIsoMk
    { hom := (K.χ.hom.app (⟨a⟩, ⟨b⟩)).as
      inv := (K.χ.inv.app (⟨a⟩, ⟨b⟩)).as
      hom_inv_id := (congrArg Discrete.as (eq_of_hom (K.χ.unit.hom.as.app (⟨a⟩, ⟨b⟩)))).symm
      inv_hom_id := congrArg Discrete.as (eq_of_hom (K.χ.counit.hom.as.app (⟨a⟩, ⟨b⟩))) }
    fun x => by
      have e : ((K.χ.hom.app (⟨a⟩, ⟨b⟩)).as ⊗ₘ 𝟙 x) ≫ ((K.halfBraiding ⟨a ⊗ b⟩).iso x).hom =
          ((α_ (K.obj ⟨a⟩).as (K.obj ⟨b⟩).as x).hom ≫
            (𝟙 (K.obj ⟨a⟩).as ⊗ₘ ((K.halfBraiding ⟨b⟩).iso x).hom) ≫
            (α_ (K.obj ⟨a⟩).as x (K.obj ⟨b⟩).as).inv ≫
            (((K.halfBraiding ⟨a⟩).iso x).hom ⊗ₘ 𝟙 (K.obj ⟨b⟩).as) ≫
            (α_ x (K.obj ⟨a⟩).as (K.obj ⟨b⟩).as).hom) ≫
              (𝟙 x ⊗ₘ (K.χ.hom.app (⟨a⟩, ⟨b⟩)).as) :=
        congrArg Discrete.as (eq_of_hom (K.tensorLift ⟨a⟩ ⟨b⟩ ⟨x⟩).hom)
      rw [id_tensorHom, tensorHom_id ((K.halfBraiding ⟨a⟩).iso x).hom] at e
      exact e

theorem toCenterμ_natural {a b a' b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (K.toCenter.map f ⊗ₘ K.toCenter.map g) ≫ (K.toCenterμ a' b').hom =
      (K.toCenterμ a b).hom ≫ K.toCenter.map (f ⊗ₘ g) :=
  Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.χ.hom.naturality
    (show ((⟨a⟩, ⟨b⟩) : LocallyDiscrete B × LocallyDiscrete B) ⟶ (⟨a'⟩, ⟨b'⟩) from
      (⟨f⟩ : (⟨a⟩ : LocallyDiscrete B) ⟶ ⟨a'⟩) ×ₘ (⟨g⟩ : (⟨b⟩ : LocallyDiscrete B) ⟶ ⟨b'⟩))).hom))

/-- The functor to the centre is monoidal. -/
def coreToCenter : K.toCenter.CoreMonoidal where
  εIso := K.toCenterε
  μIso := K.toCenterμ
  μIso_hom_natural_left f b := by
    have e := K.toCenterμ_natural f (𝟙 b)
    rwa [K.toCenter.map_id, tensorHom_id, tensorHom_id] at e
  μIso_hom_natural_right b f := by
    have e := K.toCenterμ_natural (𝟙 b) f
    rwa [K.toCenter.map_id, id_tensorHom, id_tensorHom] at e
  associativity a b c := by
    rw [← tensorHom_id, ← id_tensorHom]
    exact Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.ω ⟨a⟩ ⟨b⟩ ⟨c⟩).hom))
  left_unitality a := by
    rw [← tensorHom_id]
    exact Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.γ ⟨a⟩).hom))
  right_unitality a := by
    rw [← id_tensorHom]
    exact Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.δ ⟨a⟩).hom)).symm

/-- **A central homomorphism is a braided functor to the centre.** -/
@[instance_reducible]
def braidedToCenter : K.toCenter.Braided where
  toMonoidal := K.coreToCenter.toMonoidal
  braided a b := by
    have e : (K.toCenterμ a b).hom ≫ K.toCenter.map (β_ a b).hom =
        (β_ (K.toCenter.obj a) (K.toCenter.obj b)).hom ≫ (K.toCenterμ b a).hom :=
      Center.ext _ _ (congrArg Discrete.as (eq_of_hom (K.u ⟨a⟩ ⟨b⟩).hom)).symm
    exact e

/-- **A Drinfeld centre is a central homomorphism whose functor to the centre is an
equivalence.** -/
theorem isDrinfeldCentre_iff : K.IsDrinfeldCentre ↔ K.toCenter.IsEquivalence := by
  constructor
  · intro hK
    have hfaithful : K.toCenter.Faithful := ⟨fun {b b'} f g hfg => by
      have := (hK.isEquivalence_lift ⟨b⟩ ⟨b'⟩).full
      let η : (K.lift ⟨b⟩ ⟨b'⟩).obj ⟨f⟩ ⟶ (K.lift ⟨b⟩ ⟨b'⟩).obj ⟨g⟩ :=
        ⟨eqToHom (Discrete.ext (congrArg Center.Hom.f hfg)), fun _ => Subsingleton.elim _ _⟩
      exact congrArg Discrete.as (eq_of_hom ((K.lift ⟨b⟩ ⟨b'⟩).preimage η))⟩
    have hfull : K.toCenter.Full := ⟨fun {b b'} g => by
      have := (hK.isEquivalence_lift ⟨b⟩ ⟨b'⟩).essSurj
      obtain ⟨f, ⟨e⟩⟩ := this.mem_essImage (Y := ⟨⟨g.f⟩, fun x => isoOfEq (centerHom_comm g x.as),
        fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩)
      exact ⟨f.as, Center.ext _ _ (congrArg Discrete.as (eq_of_hom e.hom.1))⟩⟩
    have hess : K.toCenter.EssSurj := ⟨fun X => by
      obtain ⟨b, f, e, he⟩ := hK.exists_equivalence ⟨X.1⟩ (.ofHalfBraiding X.2)
      exact ⟨b.as, ⟨centerIsoMk (isoOfEquivalence e he)
        fun x => congrArg Discrete.as (eq_of_hom (f.cell ⟨x⟩).hom)⟩⟩⟩
    exact {}
  · intro hK
    refine ⟨fun a h => ?_, fun X Y => ?_⟩
    · let φ := K.toCenter.objObjPreimageIso ⟨a.as, h.toHalfBraiding⟩
      exact ⟨⟨K.toCenter.objPreimage ⟨a.as, h.toHalfBraiding⟩⟩, ⟨⟨φ.hom.f⟩,
        fun x => isoOfEq (centerHom_comm φ.hom x.as), fun _ => Subsingleton.elim _ _,
        fun _ _ => Subsingleton.elim _ _⟩, equivOfIso ((Center.forget C).mapIso φ), rfl⟩
    · have hfull : (K.lift X Y).Full := ⟨fun {f g} η => by
        have h : K.toCenter.map f.as = K.toCenter.map g.as :=
          Center.ext _ _ (congrArg Discrete.as (eq_of_hom η.1))
        exact ⟨eqToHom (Discrete.ext (K.toCenter.map_injective h)),
          Subtype.ext (Subsingleton.elim _ _)⟩⟩
      have hess : (K.lift X Y).EssSurj := ⟨fun g => by
        let f : K.toCenter.obj X.as ⟶ K.toCenter.obj Y.as := centerHomMk g.hom.as
          fun x => congrArg Discrete.as (eq_of_hom (g.cell ⟨x⟩).hom)
        have e : (K.map (⟨K.toCenter.preimage f⟩ : X ⟶ Y)).as = g.hom.as :=
          congrArg Center.Hom.f (K.toCenter.map_preimage f)
        exact ⟨⟨K.toCenter.preimage f⟩, ⟨⟨(isoOfEq e).hom, fun _ => Subsingleton.elim _ _⟩,
          ⟨(isoOfEq e).inv, fun _ => Subsingleton.elim _ _⟩,
            Subtype.ext (Subsingleton.elim _ _), Subtype.ext (Subsingleton.elim _ _)⟩⟩⟩
      exact { faithful := ⟨fun _ => Subsingleton.elim _ _⟩ }

/-- The functor to the centre of the central homomorphism of `G` is `G`. -/
def toCenterOfCenter (G : B ⥤ Center C) [G.Braided] : (ofCenter G).toCenter ≅ G :=
  NatIso.ofComponents (fun b => centerIsoMk (Iso.refl (G.obj b).1)
      fun x => centerHom_comm (𝟙 (G.obj b)) x)
    fun _ => Center.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The centre of a monoidal category is its Drinfeld centre**, and so is what is braided
equivalent to it. -/
theorem isDrinfeldCentre_ofCenter_iff (G : B ⥤ Center C) [G.Braided] :
    (ofCenter G).IsDrinfeldCentre ↔ G.IsEquivalence :=
  (isDrinfeldCentre_iff _).trans ⟨fun _ => Functor.isEquivalence_of_iso (toCenterOfCenter G),
    fun _ => Functor.isEquivalence_of_iso (toCenterOfCenter G).symm⟩

end CentralHomomorphism

end HigherFusion

end
