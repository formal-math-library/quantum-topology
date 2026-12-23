import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The functor of 2-morphisms between 1-morphisms of coherent sections

The comparisons of coherent sections carry the 2-morphisms between the values of two 1-morphisms
along the index category. The 2-morphisms of coherent sections are the families that are preserved.

## Main definitions

* `TwoDiagram.Section.carry u`: the linear map on the 2-morphisms between values;
* `TwoDiagram.Section.values f K`: the functor of 2-morphisms from the values of a 1-morphism to
  those of a functor.
-/

universe w v' u' u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram.Section

variable {x y : D.Section} (f g : x ⟶ y) {p q r : P} (u : p ⟶ q) (v : q ⟶ r)

theorem exists_carry (η : f.app p ⟶ g.app p) : ∃ θ : f.app q ⟶ g.app q,
    D.act₂ u η ▷ y.map u ≫ (g.naturality u).hom = (f.naturality u).hom ≫ x.map u ◁ θ := by
  have := isEquivalence_precomp (x.isEquivalence u) (y.obj q)
  refine ⟨(precomp _ (x.map u)).preimage
    ((f.naturality u).inv ≫ D.act₂ u η ▷ y.map u ≫ (g.naturality u).hom), ?_⟩
  exact (Iso.inv_comp_eq _).1 ((precomp _ (x.map u)).map_preimage _).symm

variable {f g} in
theorem carry_unique {θ θ' : f.app q ⟶ g.app q} (h : (f.naturality u).hom ≫ x.map u ◁ θ =
    (f.naturality u).hom ≫ x.map u ◁ θ') : θ = θ' :=
  whiskerLeft_injective (x.isEquivalence u) ((cancel_epi _).1 h)

theorem exists_carry_linear : ∃ c : (f.app p ⟶ g.app p) →ₗ[k] (f.app q ⟶ g.app q), ∀ η,
    D.act₂ u η ▷ y.map u ≫ (g.naturality u).hom = (f.naturality u).hom ≫ x.map u ◁ c η := by
  choose c hc using exists_carry f g u
  refine ⟨{ toFun := c, map_add' := fun η θ => carry_unique u ?_,
            map_smul' := fun a η => carry_unique u ?_ }, hc⟩
  · rw [← hc, act₂_add, LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, hc, hc,
      LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
  · rw [← hc, act₂_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp, hc, RingHom.id_apply,
      LocallyLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The 2-morphisms between values are carried along the index category. -/
noncomputable def carry : (f.app p ⟶ g.app p) →ₗ[k] (f.app q ⟶ g.app q) :=
  (exists_carry_linear f g u).choose

theorem carry_spec (η : f.app p ⟶ g.app p) : D.act₂ u η ▷ y.map u ≫ (g.naturality u).hom =
    (f.naturality u).hom ≫ x.map u ◁ carry f g u η :=
  (exists_carry_linear f g u).choose_spec η

theorem cell_carry (η : f.app p ⟶ g.app p) :
    right (y.map u) (cell (D.act₂ u η)) * cell (g.naturality u).hom =
      cell (f.naturality u).hom * left (x.map u) (cell (carry f g u η)) := by
  rw [left_cell, right_cell, ← cell_comp, ← cell_comp, carry_spec]

variable {f g} in
theorem eq_carry {η : f.app p ⟶ g.app p} {θ : f.app q ⟶ g.app q}
    (h : right (y.map u) (cell (D.act₂ u η)) * cell (g.naturality u).hom =
      cell (f.naturality u).hom * left (x.map u) (cell θ)) : carry f g u η = θ :=
  carry_unique u (cell_injective (by
    rw [cell_comp, cell_comp, ← left_cell, ← left_cell, ← cell_carry, h]))

theorem carry_injective : Function.Injective (carry f g u) := fun η θ h =>
  D.act₂_injective u (whiskerRight_injective (y.isEquivalence u)
    ((cancel_mono (g.naturality u).hom).1 (by rw [carry_spec, carry_spec, h])))

theorem carry_comp (η : f.app p ⟶ g.app p) :
    carry f g (u ≫ v) η = carry f g v (carry f g u η) := by
  refine eq_carry _ ?_
  have hf := f.comp u v
  have hg := g.comp u v
  have h₁ := cell_carry f g v (carry f g u η)
  have h₂ := congrArg (fun t => cell (D.act₂ v t)) (carry_spec f g u η)
  simp only [act₂_comp, cell_comp, cell_act₂_whiskerRight, cell_act₂_whiskerLeft] at h₂
  have e₁ := exchange (D.act₂ v (D.act₂ u η)) (y.comp u v).hom
  have e₂ := exchange (x.comp u v).hom (carry f g v (carry f g u η))
  rw [right_eqToHom_comp, right_comp_apply] at e₁
  rw [left_eqToHom_comp, left_comp_apply] at e₂
  have hu : IsUnit (left (D.act v (D.act u (f.app p))) (cell (y.comp u v).hom)) :=
    (isUnit_cell (y.comp u v)).map _
  refine hu.mul_left_cancel ?_
  rw [cell_act₂, ← mul_assoc, e₁, mul_assoc, hg, ← mul_assoc, ← mul_assoc, ← mul_assoc, hf,
    ← map_mul, h₂, map_mul, ← left_right_apply, mul_assoc (right _ _) (left _ _) (left _ _),
    ← map_mul, h₁, map_mul, mul_assoc, mul_assoc, e₂, mul_assoc, mul_assoc]

theorem carry_id (η : f.app p ⟶ g.app p) : carry f g (𝟙 p) η = η :=
  carry_injective f g (𝟙 p) (by
    have h := carry_comp f g (𝟙 p) (𝟙 p) η
    rw [← h, Category.comp_id])

variable {f g}

/-- A family of 2-morphisms that is preserved is a 2-morphism of coherent sections. -/
def ofCarry (η : ∀ p, f.app p ⟶ g.app p) (h : ∀ {p q : P} (u : p ⟶ q), carry f g u (η p) = η q) :
    f ⟶ g where
  app := η
  naturality u := (carry_spec f g u (η _)).trans (by rw [h])

theorem carry_app (η : f ⟶ g) : carry f g u (η.app p) = η.app q :=
  carry_unique u ((carry_spec f g u _).symm.trans (η.naturality u))

theorem carry_comp_app {h : x ⟶ y} (η : f.app p ⟶ g.app p) (θ : g ⟶ h) :
    carry f h u (η ≫ θ.app p) = carry f g u η ≫ θ.app q :=
  carry_unique u (by
    rw [← carry_spec, act₂_comp, comp_whiskerRight, Category.assoc, θ.naturality,
      ← Category.assoc, carry_spec, Category.assoc, whiskerLeft_comp])

variable (f g) in
theorem carry_bijective (h : ∀ a b, ((D.fn u).map a b).Full) :
    Function.Bijective (carry f g u) := by
  refine ⟨carry_injective f g u, fun θ => ?_⟩
  have := h (x.obj p) (y.obj p)
  have := isEquivalence_postcomp (y.isEquivalence u) (D.onObj u (x.obj p))
  obtain ⟨η, hη⟩ := (postcomp _ (y.map u)).map_surjective (X := D.act u (f.app p))
    (Y := D.act u (g.app p)) ((f.naturality u).hom ≫ x.map u ◁ θ ≫ (g.naturality u).inv)
  obtain ⟨η, rfl⟩ := ((D.fn u).map (x.obj p) (y.obj p)).map_surjective η
  refine ⟨η, carry_unique u ((carry_spec f g u η).symm.trans ((Iso.eq_comp_inv _).1 ?_))⟩
  exact hη.trans (Category.assoc _ _ _).symm

/-- The 2-morphisms from the values of a 1-morphism to those of a functor. -/
noncomputable def values (f : x ⟶ y) {C : Type u'} [Category.{v'} C] (K : C ⥤ (x ⟶ y)) :
    P ⥤ C ⥤ ModuleCat k where
  obj p :=
    { obj := fun s => ModuleCat.of k (f.app p ⟶ (K.obj s).app p)
      map := fun m => ModuleCat.ofHom (Linear.rightComp k (f.app p) ((K.map m).app p))
      map_id := fun s => ModuleCat.hom_ext (LinearMap.ext fun η =>
        (congrArg (fun m : K.obj s ⟶ K.obj s => η ≫ m.app p) (K.map_id s)).trans
          (Category.comp_id η))
      map_comp := fun m n => ModuleCat.hom_ext (LinearMap.ext fun η =>
        (congrArg (fun m : K.obj _ ⟶ K.obj _ => η ≫ m.app p) (K.map_comp m n)).trans
          (Category.assoc η _ _).symm) }
  map u :=
    { app := fun s => ModuleCat.ofHom (carry f (K.obj s) u)
      naturality := fun _ _ m => ModuleCat.hom_ext (LinearMap.ext fun η =>
        carry_comp_app u η (K.map m)) }
  map_id _ := NatTrans.ext (funext fun s => ModuleCat.hom_ext (LinearMap.ext fun η =>
    carry_id f (K.obj s) η))
  map_comp u v := NatTrans.ext (funext fun s => ModuleCat.hom_ext (LinearMap.ext fun η =>
    carry_comp f (K.obj s) u v η))

end TwoDiagram.Section

end FurtherProofs.CoherentSections
