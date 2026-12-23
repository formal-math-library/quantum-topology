import Canon.LambdaLattice.Associated
import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.Unitary

/-!
# Alternating products for a monoidal category acting on itself

For a monoidal category `C` acting on itself, both sides `Side C C b` of the Morita context are
`C`, but only after a case distinction on `b`. This file gives the identity functor
`TensorCat.sideId C b : Side C C b ⥤ C` and translates the factors `altFactor`, their module
structures `altFactorDelta`, the solutions `altCup` and the alternating products `altObj`, formed
with an object `X`, the functor `selfConj C Y` and the families `selfCup R̄`, `selfCap R`, into
the tensor product of `C`: the factor in position `n + 1` is tensoring with `selfFactor X Y n`,
its module structure is the associator, the solution is `selfCoev R̄ R n` inserted on the right,
and `altObj` becomes `selfObj X Y j`. The objects agree on the nose, so the translations are
equalities of objects, and morphisms are compared through `eqToHom`.

The endomorphisms are translated by the homomorphism of algebras `TensorCat.toSelfEnd X Y j`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section SideId

variable (C : Type u) [Category.{v} C]

/-- The identity functor from the side `Side C C b` of a category acting on itself to `C`. -/
def sideId : (b : Bool) → Side C C b ⥤ C
  | false => 𝟭 C
  | true => 𝟭 C

variable {C}

/-- The identity functor `sideId C b` is injective on morphisms. -/
theorem sideId_map_injective (b : Bool) {y y' : Side C C b} :
    Function.Injective ((sideId C b).map : (y ⟶ y') → _) := by
  cases b <;> exact fun _ _ h => h

/-- The identity functor `sideId C b` is additive. -/
theorem sideId_map_add [Preadditive C] (b : Bool) {y y' : Side C C b} (f g : y ⟶ y') :
    (sideId C b).map (f + g) = (sideId C b).map f + (sideId C b).map g := by
  cases b <;> rfl

/-- The identity functor `sideId C b` is linear. -/
theorem sideId_map_smul [Preadditive C] [Linear ℂ C] (b : Bool) {y y' : Side C C b} (a : ℂ)
    (f : y ⟶ y') : (sideId C b).map (a • f) = a • (sideId C b).map f := by
  cases b <;> rfl

/-- The dagger of an identification of equal objects is the inverse identification. -/
theorem dagger_eqToHom [Preadditive C] [Linear ℂ C] [DaggerCategory C] {a a' : C} (h : a = a') :
    dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact DaggerCategory.dagger_id a

/-- The identity functor `sideId C b` commutes with the daggers. -/
theorem sideId_map_dagger [Preadditive C] [Linear ℂ C] [DaggerCategory C] (b : Bool)
    {y y' : Side C C b} (f : y ⟶ y') :
    (sideId C b).map (dagger f) = dagger ((sideId C b).map f) := by
  cases b <;> rfl

end SideId

section Factor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The identification of `c ⊙ₗ y`, formed in the side `Side C C b`, with `c ⊗ y` in `C`: an
identity. -/
def sideAct : (b : Bool) → (c : C) → (y : Side C C b) →
    ((sideId C b).obj (c ⊙ₗ y) ≅ c ⊗ (sideId C b).obj y)
  | false, _, _ => Iso.refl _
  | true, _, _ => Iso.refl _

variable (X Y : C)

/-- The factor in position `n + 1` of the alternating product sends `y` to
`y ⊗ selfFactor X Y n`. -/
theorem sideId_obj_altFactor : ∀ (n : ℕ) (y : Side C C (altSide n)),
    (sideId C (altSide (n + 1))).obj ((altFactor C X (selfConj C Y) n).obj y) =
      (sideId C (altSide n)).obj y ⊗ selfFactor X Y n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, y => sideId_obj_altFactor n y

/-- The factor in position `n + 1` of the alternating product sends a morphism `f` to
`f ▷ selfFactor X Y n`. -/
theorem sideId_map_altFactor : ∀ (n : ℕ) {y y' : Side C C (altSide n)} (f : y ⟶ y'),
    (sideId C (altSide (n + 1))).map ((altFactor C X (selfConj C Y) n).map f) =
      eqToHom (sideId_obj_altFactor X Y n y) ≫ (sideId C (altSide n)).map f ▷ selfFactor X Y n ≫
        eqToHom (sideId_obj_altFactor X Y n y').symm
  | 0, _, _, f => ((Category.id_comp _).trans (Category.comp_id (f ▷ X))).symm
  | 1, _, _, f => ((Category.id_comp _).trans (Category.comp_id (f ▷ Y))).symm
  | n + 2, _, _, f => sideId_map_altFactor n f

/-- The factor in position `n + 1` of the alternating product on endomorphisms, read in `C`
along equalities of objects `y = a` and `F y = a ⊗ selfFactor X Y n`: it is
`f ↦ f ▷ selfFactor X Y n`. -/
theorem eqToHom_comp_sideId_map_altFactor (n : ℕ) {y : Side C C (altSide n)} {a : C}
    (h : (sideId C (altSide n)).obj y = a)
    (h' : (sideId C (altSide (n + 1))).obj ((altFactor C X (selfConj C Y) n).obj y) =
      a ⊗ selfFactor X Y n) (f : y ⟶ y) :
    eqToHom h'.symm ≫ (sideId C (altSide (n + 1))).map
        ((altFactor C X (selfConj C Y) n).map f) ≫ eqToHom h' =
      (eqToHom h.symm ≫ (sideId C (altSide n)).map f ≫ eqToHom h) ▷ selfFactor X Y n := by
  subst h
  rw [sideId_map_altFactor]
  simp

/-- The module structure of the factor in position `n + 1` of the alternating product is the
associator `(c ⊗ y) ⊗ selfFactor X Y n ⟶ c ⊗ (y ⊗ selfFactor X Y n)`. -/
theorem sideId_map_altFactorDelta : ∀ (n : ℕ) (c : C) (y : Side C C (altSide n)),
    (sideId C (altSide (n + 1))).map (altFactorDelta C X (selfConj C Y) n c y) ≫
      (sideAct (altSide (n + 1)) c ((altFactor C X (selfConj C Y) n).obj y)).hom ≫
        c ◁ eqToHom (sideId_obj_altFactor X Y n y) =
      eqToHom (sideId_obj_altFactor X Y n (c ⊙ₗ y)) ≫
        (sideAct (altSide n) c y).hom ▷ selfFactor X Y n ≫
          (α_ c ((sideId C (altSide n)).obj y) (selfFactor X Y n)).hom
  | 0, c, y => by
    change (α_ c y X).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ X ≫ (α_ c y X).hom
    simp
  | 1, c, y => by
    change (α_ c y Y).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ Y ≫ (α_ c y Y).hom
    simp
  | n + 2, c, y => sideId_map_altFactorDelta n c y

variable {X Y}

/-- The solution of the conjugate equations for the factors in positions `n + 1` and `n + 2`,
made from `R̄ : 𝟙 ⟶ X ⊗ Y` and `R : 𝟙 ⟶ Y ⊗ X`, inserts `selfCoev R̄ R n` on the right. -/
theorem sideId_map_altCup (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) :
    ∀ (n : ℕ) (y : Side C C (altSide n)),
    (sideId C (altSide n)).map ((altCup (selfCup Rbar) (selfCap R) n).app y) =
      (ρ_ _).inv ≫ (sideId C (altSide n)).obj y ◁ selfCoev Rbar R n ≫ (α_ _ _ _).inv ≫
        eqToHom ((sideId_obj_altFactor X Y (n + 1) _).trans
          (congrArg (· ⊗ selfFactor X Y (n + 1)) (sideId_obj_altFactor X Y n y))).symm
  | 0, y => by
    change (ρ_ y).inv ≫ y ◁ Rbar ≫ (α_ y X Y).inv =
      (ρ_ y).inv ≫ y ◁ Rbar ≫ (α_ y X Y).inv ≫ 𝟙 _
    simp
  | 1, y => by
    change (ρ_ y).inv ≫ y ◁ R ≫ (α_ y Y X).inv =
      (ρ_ y).inv ≫ y ◁ R ≫ (α_ y Y X).inv ≫ 𝟙 _
    simp
  | n + 2, y => sideId_map_altCup Rbar R n y

variable (X Y)

/-- The alternating product `altObj C X (selfConj C Y) j` is `selfObj X Y j`. -/
theorem sideId_obj_altObj : ∀ j : ℕ,
    (sideId C (altSide j)).obj (altObj C X (selfConj C Y) j) = selfObj X Y j
  | 0 => rfl
  | j + 1 => (sideId_obj_altFactor X Y j _).trans
      (congrArg (· ⊗ selfFactor X Y j) (sideId_obj_altObj j))

end Factor

section ToSelf

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (X Y : C)

/-- The identification of the endomorphisms of the alternating product
`altObj C X (selfConj C Y) j`, for `C` acting on itself, with those of `selfObj X Y j`. -/
noncomputable def toSelfEnd (j : ℕ) :
    End (altObj C X (selfConj C Y) j) →ₐ[ℂ] End (selfObj X Y j) :=
  AlgHom.ofLinearMap
    { toFun := fun f => eqToHom (sideId_obj_altObj X Y j).symm ≫
        (sideId C (altSide j)).map f ≫ eqToHom (sideId_obj_altObj X Y j)
      map_add' := fun f g => by
        rw [sideId_map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun a f => by
        rw [sideId_map_smul, Linear.smul_comp, Linear.comp_smul]
        rfl }
    (by
      change eqToHom _ ≫ (sideId C (altSide j)).map (𝟙 _) ≫ eqToHom _ = 𝟙 _
      simp)
    (fun f g => by
      change eqToHom _ ≫ (sideId C (altSide j)).map (g ≫ f) ≫ eqToHom _ =
        (eqToHom _ ≫ (sideId C (altSide j)).map g ≫ eqToHom _) ≫
          eqToHom _ ≫ (sideId C (altSide j)).map f ≫ eqToHom _
      simp)

/-- The identification `toSelfEnd X Y j` is the identity functor `sideId` on morphisms, between
the two ways of writing the alternating product. -/
theorem toSelfEnd_apply (j : ℕ) (f : End (altObj C X (selfConj C Y) j)) :
    toSelfEnd X Y j f = eqToHom (sideId_obj_altObj X Y j).symm ≫
      (sideId C (altSide j)).map f ≫ eqToHom (sideId_obj_altObj X Y j) :=
  rfl

/-- The identification `toSelfEnd X Y j` of endomorphisms is injective. -/
theorem toSelfEnd_injective (j : ℕ) : Function.Injective (toSelfEnd X Y j) := by
  intro f g h
  rw [toSelfEnd_apply, toSelfEnd_apply, cancel_epi, cancel_mono] at h
  exact sideId_map_injective _ h

/-- The identification `toSelfEnd X Y j` of endomorphisms commutes with the daggers. -/
theorem toSelfEnd_dagger [DaggerCategory C] (j : ℕ)
    (f : altObj C X (selfConj C Y) j ⟶ altObj C X (selfConj C Y) j) :
    toSelfEnd X Y j (dagger f) = dagger (toSelfEnd X Y j f) := by
  rw [toSelfEnd_apply, toSelfEnd_apply, sideId_map_dagger, dagger_comp, dagger_comp,
    dagger_eqToHom, dagger_eqToHom, Category.assoc]

/-- Under the identifications `toSelfEnd`, the inclusion of the endomorphisms of the
alternating product of `j` factors into those of `j + 1` factors is `f ↦ f ▷ selfFactor X Y j`. -/
theorem toSelfEnd_map_altFactor (j : ℕ) (f : End (altObj C X (selfConj C Y) j)) :
    toSelfEnd X Y (j + 1) ((altFactor C X (selfConj C Y) j).map f) =
      toSelfEnd X Y j f ▷ selfFactor X Y j :=
  eqToHom_comp_sideId_map_altFactor X Y j (sideId_obj_altObj X Y j)
    (sideId_obj_altObj X Y (j + 1)) f

end ToSelf

end TensorCat
