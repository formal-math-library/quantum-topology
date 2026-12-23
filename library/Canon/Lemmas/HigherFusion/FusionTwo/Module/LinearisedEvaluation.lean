/-
Linear module endofunctors of a linearised monoidal category are translations.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.Bicategory.LinearisationLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearisedEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.RegularEndCells
import Mathlib.Algebra.Field.ZMod

/-!
# Evaluation at the unit for linearised monoidal categories

Over the field with two elements let a monoidal category `D`, linearised, act on itself. A 1-cell
of `End` is a natural family of morphisms of `D` that commutes with the comparisons, up to unique
isomorphism. Translations are joined by the morphisms between the translating objects, and every
linear module endofunctor `F` is equivalent to translation by `F(I)`.

## Main results

* `HigherFusion.LinearisedEndo.exists_hom`: 1-cells from natural families.
* `HigherFusion.LinearisedEndo.exists_translate_hom`: translations are joined by morphisms.
* `HigherFusion.LinearisedEndo.equivalent_translate`: linear endofunctors are translations.
-/

namespace HigherFusion.LinearisedEndo

open CategoryTheory MonoidalCategory Linearisation CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The field with two elements has two elements. -/
theorem eq_zero_or_eq_one : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide

variable [Fact (Nat.Prime 2)] [Subsingleton (ZMod 2)ˣ] {D : Type} [SmallCategory D]
  [MonoidalCategory D]

attribute [local instance] Linearisation.isIso_bicategoricalComp

variable (D) in
/-- The regular module of the linearisation of `D`. -/
abbrev regularModule := ModuleTwoCategory.regular (monoidalBicategory (ZMod 2) D)

variable (D) in
/-- The 2-category of linear module endofunctors of the linearisation of `D`. -/
abbrev RegularEnd := LinearModuleEnd (ZMod 2) (regularModule D)

omit [Fact (Nat.Prime 2)] [MonoidalCategory D] in
/-- Isomorphic 1-cells of the linearisation lie over one morphism. -/
theorem as_eq_of_iso {a b : CategoryTheory.Linearisation (ZMod 2) D} {f g : a ⟶ b} (e : f ≅ g) :
    f.as = g.as :=
  e.hom.2.resolve_left fun h =>
    absurd ((scalar_eq_one_of_isIso e.hom).symm.trans h) one_ne_zero

/-- A linear endofunctor does not change scalars. -/
theorem scalar_map₂_regular (X : RegularEnd D) {a b : CategoryTheory.Linearisation (ZMod 2) D} {x y : a ⟶ b}
    (η : x ⟶ y) : scalar (X.1.map₂ η) = scalar η := by
  rcases eq_zero_or_eq_one (scalar η) with h | h
  · have := X.2.additive a b
    have e : η = 0 := hom_ext h
    subst e
    exact congrArg scalar ((X.1.toPseudofunctor.mapFunctor a b).map_zero x y)
  · have hxy : x.as = y.as := η.2.resolve_left fun h0 => zero_ne_one (h0.symm.trans h)
    obtain rfl : η = (cellOfEq hxy).hom := hom_ext h
    exact (scalar_eq_one_of_isIso (X.1.toPseudofunctor.map₂Iso (cellOfEq hxy)).hom).trans h.symm

/-- A natural family of morphisms that commutes with the comparisons gives a 1-cell. -/
theorem exists_hom (X Y : RegularEnd D) (app : ∀ c, (X.1.obj c).as ⟶ (Y.1.obj c).as)
    (nat : ∀ {c c' : CategoryTheory.Linearisation (ZMod 2) D} (f : c ⟶ c'),
      (X.1.map f).as ≫ app c' = app c ≫ (Y.1.map f).as)
    (act : ∀ c m : CategoryTheory.Linearisation (ZMod 2) D,
      (X.1.χApp c m).as ≫ app ((monoidalBicategory (ZMod 2) D).tensorObj c m) =
        (𝟙 c.as ⊗ₘ app m) ≫ (Y.1.χApp c m).as) :
    ∃ T : X ⟶ Y, ∀ c, (T.hom.trans.app c).as = app c :=
  ⟨Bicategory.InducedBicategory.mkHom
    { trans := transOfNat app nat
        fun η => (scalar_map₂_regular X η).trans (scalar_map₂_regular Y η).symm
      comparison := fun c m => cellOfEq (act c m)
      comparison_naturality := fun _ _ => eq_of_isIso _ _
      assoc_axiom := fun _ _ _ => eq_of_isIso _ _
      unit_axiom := fun _ => eq_of_isIso _ _ }, fun _ => rfl⟩

/-- Translation by `t` as an object of `End`. -/
def translateEnd (t : D) : RegularEnd D :=
  ⟨translate (ZMod 2) t, isLinear_translate (ZMod 2) t⟩

/-- Every morphism `t ⟶ t'` gives a 1-cell between the translations. -/
theorem exists_translate_hom {t t' : D} (f : t ⟶ t') :
    ∃ T : translateEnd t ⟶ translateEnd t', ∀ c, (T.hom.trans.app c).as = c.as ◁ f :=
  exists_hom (translateEnd t) (translateEnd t') (fun c => c.as ◁ f)
    (fun g => (whisker_exchange g.as f).symm)
    (fun c m => by
      change (α_ c.as m.as t).inv ≫ (c.as ⊗ m.as) ◁ f =
        (𝟙 c.as ⊗ₘ m.as ◁ f) ≫ (α_ c.as m.as t').inv
      rw [id_tensorHom, associator_inv_naturality_right])

omit [Fact (Nat.Prime 2)] [Subsingleton (ZMod 2)ˣ] in
/-- For a functor `G` with a strength `a ⊗ G b ⟶ G (a ⊗ b)` that is associative, the family
`c ⊗ G 𝟙_ ⟶ G c` is natural and commutes with the strength. -/
theorem natural_strength (G : D ⥤ D) (χ : ∀ a b, a ⊗ G.obj b ⟶ G.obj (a ⊗ b))
    (χnat : ∀ {a a' b b' : D} (f : a ⟶ a') (x : b ⟶ b'),
      (f ⊗ₘ G.map x) ≫ χ a' b' = χ a b ≫ G.map (f ⊗ₘ x))
    (χassoc : ∀ a b c, (α_ a b (G.obj c)).hom ≫ (𝟙 a ⊗ₘ χ b c) ≫ χ a (b ⊗ c) =
      χ (a ⊗ b) c ≫ G.map (α_ a b c).hom) :
    (∀ {c c' : D} (g : c ⟶ c'), g ▷ G.obj (𝟙_ D) ≫ χ c' (𝟙_ D) ≫ G.map (ρ_ c').hom =
        (χ c (𝟙_ D) ≫ G.map (ρ_ c).hom) ≫ G.map g) ∧
      ∀ c m : D, (α_ c m (G.obj (𝟙_ D))).inv ≫ χ (c ⊗ m) (𝟙_ D) ≫ G.map (ρ_ (c ⊗ m)).hom =
        (𝟙 c ⊗ₘ (χ m (𝟙_ D) ≫ G.map (ρ_ m).hom)) ≫ χ c m := by
  refine ⟨fun {c c'} g => ?_, fun c m => ?_⟩
  · have h := χnat g (𝟙 (𝟙_ D))
    rw [G.map_id, tensorHom_id, tensorHom_id] at h
    rw [reassoc_of% h, Category.assoc, ← G.map_comp, ← G.map_comp, rightUnitor_naturality]
  · rw [show (ρ_ (c ⊗ m)).hom = (α_ c m (𝟙_ D)).hom ≫ (𝟙 c ⊗ₘ (ρ_ m).hom) by
      rw [id_tensorHom]; monoidal]
    rw [G.map_comp, ← reassoc_of% (χassoc c m (𝟙_ D)), Iso.inv_hom_id_assoc, ← χnat,
      id_tensorHom, id_tensorHom, id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The functor of `D` under a module endofunctor. -/
def underlying (F : ModuleTwoFunctor (regularModule D) (regularModule D)) : D ⥤ D where
  obj a := (F.obj ⟨a⟩).as
  map {a b} f := (F.map (⟨f⟩ : (⟨a⟩ : CategoryTheory.Linearisation (ZMod 2) D) ⟶ ⟨b⟩)).as
  map_id a := as_eq_of_iso (F.toPseudofunctor.mapId ⟨a⟩)
  map_comp f g := as_eq_of_iso (F.toPseudofunctor.mapComp ⟨f⟩ ⟨g⟩)

/-- Every linear module endofunctor `F` is equivalent to translation by `F(I)`. -/
theorem equivalent_translate (X : RegularEnd D) :
    Bicategory.Equivalent _ (translateEnd
      (X.1.obj (monoidalBicategory (ZMod 2) D).tensorUnit.unit).as) X := by
  let F : ModuleTwoFunctor (regularModule D) (regularModule D) := X.1
  let G := underlying F
  let χ : ∀ a b : D, a ⊗ G.obj b ⟶ G.obj (a ⊗ b) := fun a b => (F.χApp ⟨a⟩ ⟨b⟩).as
  let e : ∀ c : D, c ⊗ G.obj (𝟙_ D) ⟶ G.obj c := fun c => χ c (𝟙_ D) ≫ G.map (ρ_ c).hom
  have eI : ∀ c, IsIso (e c) := fun c => by
    have : IsIso (χ c (𝟙_ D)) := by
      obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := F.isEquivalence_χApp ⟨c⟩ ⟨𝟙_ D⟩
      exact ⟨g.as, (as_eq_of_iso η).symm, as_eq_of_iso ε⟩
    exact IsIso.comp_isIso
  obtain ⟨nat, act⟩ := natural_strength G χ
    (fun f x => as_eq_of_iso (F.χNat ⟨f⟩ ⟨x⟩))
    (fun a b c => (as_eq_of_iso (F.ω ⟨a⟩ ⟨b⟩ ⟨c⟩)).symm)
  let t := G.obj (𝟙_ D)
  obtain ⟨T, hT⟩ := exists_hom (translateEnd t) X (fun c => e c.as) (fun g => nat g.as)
    (fun c m => act c.as m.as)
  have nat' : ∀ {c c' : D} (g : c ⟶ c'), G.map g ≫ inv (e c') = inv (e c) ≫ g ▷ t :=
    fun {c c'} g => by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (nat g).symm
  have act' : ∀ c m : D, χ c m ≫ inv (e (c ⊗ m)) = (𝟙 c ⊗ₘ inv (e m)) ≫ (α_ c m t).inv :=
    fun c m => by
    rw [IsIso.comp_inv_eq, Category.assoc, act, id_tensorHom, id_tensorHom, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  obtain ⟨T', hT'⟩ := exists_hom X (translateEnd t) (fun c => @CategoryTheory.inv _ _ _ _ (e c.as) (eI c.as)) (fun g => nat' g.as)
    (fun c m => act' c.as m.as)
  refine ⟨T, T', LinearModuleEnd.nonempty_iso_of_evalUnit _ _ (cellOfEq ?_),
    LinearModuleEnd.nonempty_iso_of_evalUnit _ _ (cellOfEq ?_)⟩
  · exact ((congrArg₂ (· ≫ ·) (hT ⟨𝟙_ D⟩) (hT' ⟨𝟙_ D⟩)).trans
      (IsIso.hom_inv_id (e (𝟙_ D)))).symm
  · exact (congrArg₂ (· ≫ ·) (hT' ⟨𝟙_ D⟩) (hT ⟨𝟙_ D⟩)).trans (IsIso.inv_hom_id (e (𝟙_ D)))

end HigherFusion.LinearisedEndo
