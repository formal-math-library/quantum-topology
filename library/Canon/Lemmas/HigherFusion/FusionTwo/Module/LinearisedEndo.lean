import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal

/-!
# Module endofunctors of linearised categories

Over a monoidal category `D` right translation by an object is a linear module endofunctor of the
regular module of the linearisation. On the linearisation of a point with the projection as
action, the pseudofunctor sending every 2-cell to `1` is a module endofunctor and is not linear.

## Main definitions

* `HigherFusion.LinearisedEndo.translate t`: right translation by `t`.
* `HigherFusion.LinearisedEndo.constOne MC`: the endofunctor with value `1` on all 2-cells.
-/

universe w₁ v₁ u₁

namespace HigherFusion.LinearisedEndo

open CategoryTheory Bicategory MonoidalCategory Linearisation CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

attribute [local instance] Linearisation.isIso_bicategoricalComp

section Translate

variable (R : Type) [CommRing R] [Subsingleton Rˣ] {D : Type} [SmallCategory D] [MonoidalCategory D]

/-- The pseudofunctor `x ↦ x ⊗ t`, with the same scalars. -/
def translateFunctor (t : D) : CategoryTheory.Linearisation R D ⥤ᵖ
    CategoryTheory.Linearisation R D where
  obj X := ⟨X.as ⊗ t⟩
  map f := ⟨f.as ▷ t⟩
  map₂ η := ⟨scalar η, η.2.imp (fun h => h) fun h => congrArg (· ▷ t) h⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId X := cellOfEq (MonoidalCategory.id_whiskerRight _ _)
  mapComp f g := cellOfEq (MonoidalCategory.comp_whiskerRight _ _ _)
  map₂_whisker_left _ _ _ η := hom_ext (by
    show scalar η = 1 * (scalar η * 1)
    rw [one_mul, mul_one])
  map₂_whisker_right η _ := hom_ext (by
    show scalar η = 1 * (scalar η * 1)
    rw [one_mul, mul_one])
  map₂_associator _ _ _ := hom_ext (by
    show (1 : R) = 1 * (1 * (1 * (1 * 1)))
    simp)
  map₂_left_unitor _ := hom_ext (by
    show (1 : R) = 1 * (1 * 1)
    simp)
  map₂_right_unitor _ := hom_ext (by
    show (1 : R) = 1 * (1 * 1)
    simp)

/-- Right translation by `t` is a module 2-functor of the regular module. -/
def translate (t : D) : ModuleTwoFunctor (ModuleTwoCategory.regular (monoidalBicategory R D))
    (ModuleTwoCategory.regular (monoidalBicategory R D)) where
  toPseudofunctor := translateFunctor R t
  χ := transOfNat (fun p => (α_ p.1.as p.2.as t).inv) (fun {p q} f => by
      show (f.1.as ⊗ₘ (f.2.as ▷ t)) ≫ (α_ q.1.as q.2.as t).inv =
        (α_ p.1.as p.2.as t).inv ≫ (f.1.as ⊗ₘ f.2.as) ▷ t
      rw [← tensorHom_id, ← tensorHom_id, associator_inv_naturality]) fun _ => rfl
  χ_isEquivalence p := ⟨equivalenceOfIso (α_ p.1.as p.2.as t).symm, rfl⟩
  ω a b m := cellOfEq (by
    show (α_ (a.as ⊗ b.as) m.as t).inv ≫ (α_ a.as b.as m.as).hom ▷ t =
      (α_ a.as b.as (m.as ⊗ t)).hom ≫ (𝟙 a.as ⊗ₘ (α_ b.as m.as t).inv) ≫
        (α_ a.as (b.as ⊗ m.as) t).inv
    rw [id_tensorHom]
    monoidal)
  ω_naturality _ _ _ := eq_of_isIso _ _
  γ m := cellOfEq (by
    show (λ_ (m.as ⊗ t)).hom = (α_ (𝟙_ D) m.as t).inv ≫ (λ_ m.as).hom ▷ t
    monoidal)
  γ_naturality _ := eq_of_isIso _ _
  assoc_axiom _ _ _ _ := eq_of_isIso _ _
  unit_axiom _ _ := eq_of_isIso _ _

/-- Right translation is linear. -/
theorem isLinear_translate (t : D) : (translate R t).toPseudofunctor.IsLinear R where
  additive _ _ := { map_add := rfl }
  linear _ _ := { map_smul := fun _ _ => rfl }

end Translate

section Point

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (MC : MonoidalBicategory C)

/-- The linearisation of the point over the field with two elements. -/
abbrev Point := CategoryTheory.Linearisation (ZMod 2) (Discrete PUnit.{1})

/-- Any two parallel 1-cells of the point are joined by the scalar `1`. -/
def one {a b : Point} (f g : a ⟶ b) : f ≅ g := cellOfEq (Subsingleton.elim _ _)

/-- The isomorphism between two objects of the point. -/
def objIso (a b : Point) : a.as ≅ b.as := eqToIso (Subsingleton.elim _ _)

/-- The trivial action on the point: the projection. -/
def trivialAction : ModuleTwoCategory MC Point where
  act := (CategoryTheory.Bicategory.Prod.snd C Point).toPseudofunctor
  assoc := equivOfNatIso (fun _ => objIso _ _) (fun _ => Subsingleton.elim _ _) fun _ => rfl
  unit := equivOfNatIso (fun _ => objIso _ _) (fun _ => Subsingleton.elim _ _) fun _ => rfl
  pentagonator _ _ _ _ := one _ _
  pentagonator_naturality _ _ _ _ := eq_of_isIso _ _
  lambda _ _ := one _ _
  lambda_naturality _ _ := eq_of_isIso _ _
  mu _ _ := one _ _
  mu_naturality _ _ := eq_of_isIso _ _
  associahedron _ _ _ _ _ := eq_of_isIso _ _
  unitPrism₂ _ _ _ := eq_of_isIso _ _
  unitPrism₃ _ _ _ := eq_of_isIso _ _

/-- The pseudofunctor of the point with the scalar `1` at every 2-cell. -/
def constOneFunctor : Point ⥤ᵖ Point where
  obj X := X
  map f := f
  map₂ _ := (one _ _).hom
  map₂_id _ := eq_of_isIso _ _
  map₂_comp _ _ := eq_of_isIso _ _
  mapId _ := one _ _
  mapComp _ _ := one _ _
  map₂_whisker_left _ _ _ _ := eq_of_isIso _ _
  map₂_whisker_right _ _ := eq_of_isIso _ _
  map₂_associator _ _ _ := eq_of_isIso _ _
  map₂_left_unitor _ := eq_of_isIso _ _
  map₂_right_unitor _ := eq_of_isIso _ _

/-- It commutes with the trivial action. -/
def constOne : ModuleTwoFunctor (trivialAction MC) (trivialAction MC) where
  toPseudofunctor := constOneFunctor
  χ := transOfNat (fun _ => (objIso _ _).hom) (fun _ => Subsingleton.elim _ _) fun η => by
      show (1 : ZMod 2) = 1
      rfl
  χ_isEquivalence _ := ⟨equivalenceOfIso (objIso _ _), rfl⟩
  ω _ _ _ := one _ _
  ω_naturality _ _ _ := eq_of_isIso _ _
  γ _ := one _ _
  γ_naturality _ := eq_of_isIso _ _
  assoc_axiom _ _ _ _ := eq_of_isIso _ _
  unit_axiom _ _ := eq_of_isIso _ _

/-- The identity of the point commutes with the trivial action. -/
def idPoint : ModuleTwoFunctor (trivialAction MC) (trivialAction MC) where
  toPseudofunctor := Pseudofunctor.id Point
  χ := transOfNat (fun _ => (objIso _ _).hom) (fun _ => Subsingleton.elim _ _) fun _ => by rfl
  χ_isEquivalence _ := ⟨equivalenceOfIso (objIso _ _), rfl⟩
  ω _ _ _ := one _ _
  ω_naturality _ _ _ := eq_of_isIso _ _
  γ _ := one _ _
  γ_naturality _ := eq_of_isIso _ _
  assoc_axiom _ _ _ _ := eq_of_isIso _ _
  unit_axiom _ _ := eq_of_isIso _ _

/-- A module endofunctor of the point that is linear does not change scalars. -/
theorem scalar_map₂ (F : ModuleTwoFunctor (trivialAction MC) (trivialAction MC))
    (hF : F.toPseudofunctor.IsLinear (ZMod 2)) {a b : Point} {x y : a ⟶ b} (η : x ⟶ y) :
    scalar (F.map₂ η) = scalar η := by
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (scalar η) with h | h
  · haveI := hF.additive a b
    have e : η = 0 := hom_ext h
    subst e
    exact congrArg scalar ((F.toPseudofunctor.mapFunctor a b).map_zero x y)
  · obtain rfl : η = (one x y).hom := hom_ext h
    exact (scalar_eq_one_of_isIso (F.toPseudofunctor.map₂Iso (one x y)).hom).trans h.symm

/-- Linear module endofunctors of the point are joined by module transformations. -/
theorem exists_transformation (F F' : ModuleTwoFunctor (trivialAction MC) (trivialAction MC))
    (hF : F.toPseudofunctor.IsLinear (ZMod 2)) (hF' : F'.toPseudofunctor.IsLinear (ZMod 2)) :
    Nonempty (ModuleTwoFunctor.Transformation F F') :=
  ⟨{ trans := transOfNat (fun _ => (objIso _ _).hom) (fun _ => Subsingleton.elim _ _)
        fun η => (scalar_map₂ MC F hF η).trans (scalar_map₂ MC F' hF' η).symm
     comparison := fun _ _ => one _ _
     comparison_naturality := fun _ _ => eq_of_isIso _ _
     assoc_axiom := fun _ _ _ => eq_of_isIso _ _
     unit_axiom := fun _ => eq_of_isIso _ _ }⟩

/-- No transformation joins the constant endofunctor to the identity. -/
theorem isEmpty_transformation :
    IsEmpty (ModuleTwoFunctor.Transformation (constOne MC) (idPoint MC)) :=
  ⟨fun θ => by
    let X : Point := ⟨⟨PUnit.unit⟩⟩
    have h : (1 : ZMod 2) * scalar (θ.trans.naturality (𝟙 X)).hom =
        scalar (θ.trans.naturality (𝟙 X)).hom * 0 :=
      congrArg scalar (θ.trans.naturality_naturality (0 : (𝟙 X : X ⟶ X) ⟶ 𝟙 X))
    rw [scalar_eq_one_of_isIso (θ.trans.naturality (𝟙 X)).hom] at h
    exact absurd h (by decide)⟩

/-- It is not linear: it sends `0` to `1`. -/
theorem not_isLinear_constOne : ¬ (constOne MC).toPseudofunctor.IsLinear (ZMod 2) := fun h => by
  let X : Point := ⟨⟨PUnit.unit⟩⟩
  haveI := h.additive X X
  have e := congrArg scalar (((constOne MC).toPseudofunctor.mapFunctor X X).map_zero (𝟙 X) (𝟙 X))
  exact absurd (show (1 : ZMod 2) = 0 from e) one_ne_zero

end Point

end HigherFusion.LinearisedEndo
