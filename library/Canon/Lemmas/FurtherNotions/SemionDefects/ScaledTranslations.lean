/-
Graded vector spaces with translations that fix the lines and a crossed braiding.
-/
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.TensorCat.GCrossed

/-!
# Crossed braidings with translations that fix the lines

Let `A` and `Z` be abelian groups. A family of 2-cocycles on `A`, multiplicative in `z ∈ Z`, makes
the identity functor of `Vec_A^ω` a monoidal functor for every `z`, and these functors are an
action of `Z`. Scalars `R` on pairs of lines are a crossed braiding for it when two hexagons hold.

* `FurtherNotions.SemionDefects.Scalars`: such a family of 2-cocycles.
* `FurtherNotions.SemionDefects.action`: the action.
* `FurtherNotions.SemionDefects.crossed`: the crossed structure.
-/

noncomputable section

namespace FurtherNotions.SemionDefects

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type} [Field k] {A Z : Type} [CommGroup A] [CommGroup Z] (ω : mulCocycles₃ A kˣ)

/-- A family of 2-cocycles on `A`, multiplicative in its parameter in `Z`. -/
structure Scalars (A Z : Type) [CommGroup A] [CommGroup Z] (k : Type) [Field k] where
  /-- The scalars. -/
  toFun : Z → A → A → kˣ
  cocycle (z : Z) (a b c : A) : toFun z b c * toFun z a (b * c) = toFun z a b * toFun z (a * b) c
  map_mul (z z' : Z) (a b : A) : toFun (z * z') a b = toFun z a b * toFun z' a b

variable (ψ : Scalars A Z k)

/-- The translation by an element of `Z`, the identity functor. -/
def translation (_ : Scalars A Z k) (_ : Z) : VecG k ω ⥤ VecG k ω := relabel (ω := ω) ω

/-- Its tensor structure multiplies by the scalars. -/
instance translationMonoidal (z : Z) : (translation ω ψ z).Monoidal :=
  relabelMonoidal (ω := ω) (ω' := ω) (ψ.toFun z) fun a b c => by
    rw [mul_assoc, ψ.cocycle, mul_assoc]

instance (z : Z) : (translation ω ψ z).IsEquivalence :=
  inferInstanceAs (relabel (ω := ω) ω).IsEquivalence

/-- Two translations compose without scalars. -/
def compIso (z z' : Z) : translation ω ψ z' ⋙ translation ω ψ z ≅ translation ω ψ (z * z') :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

instance (z z' : Z) : NatTrans.IsMonoidal (compIso ω ψ z z').hom where
  unit := by
    refine (Category.comp_id _).trans ?_
    change (unitComparison (ω := ω) (ω' := ω) (ψ.toFun z)).hom ≫
        relabelMap ω (unitComparison (ω := ω) (ω' := ω) (ψ.toFun z')).hom =
      (unitComparison (ω := ω) (ω' := ω) (ψ.toFun (z * z'))).hom
    rw [unitComparison_hom, unitComparison_hom, unitComparison_hom, relabelMap_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun _ => ?_
    rw [← Units.val_mul, ← mul_inv, ψ.map_mul]
  tensor X Y := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
    change (tensorator (ω := ω) (ω' := ω) (ψ.toFun z) X Y).hom ≫
        relabelMap ω (tensorator (ω := ω) (ω' := ω) (ψ.toFun z') X Y).hom =
      (tensorator (ω := ω) (ω' := ω) (ψ.toFun (z * z')) X Y).hom
    rw [tensorator_hom, tensorator_hom, tensorator_hom, relabelMap_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun _ => ?_
    rw [ψ.map_mul, Units.val_mul]
    rfl

/-- The action of `Z` by these translations. -/
def action : GroupAction Z (VecG k ω) where
  F := translation ω ψ
  monoidal := translationMonoidal ω ψ
  isEquivalence _ := inferInstance
  γ := compIso ω ψ
  γ_monoidal _ _ := inferInstance
  assoc z z' z'' X := by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
    simp

/-- The inverse of the tensor structure of a translation. -/
def descale (z : Z) (X Y : VecG k ω) : X ⊗ Y ⟶ X ⊗ Y :=
  mono (Equiv.refl (X.ι × Y.ι)) (Obj.DegPreserving.refl (X ⊗ Y))
    (fun p => (((ψ.toFun z (X.deg p.1) (Y.deg p.2))⁻¹ : kˣ) : k))

variable {ω} {φ : A →* Z} {R : A → A → kˣ}
  (hf : ∀ a b c, ω.1 a b c * R a (b * c) * (ψ.toFun (φ a) b c)⁻¹ * ω.1 b c a =
    R a b * ω.1 b a c * R a c)
  (hr : ∀ a b c, (ω.1 a b c)⁻¹ * R (a * b) c * (ω.1 c a b)⁻¹ = R b c * (ω.1 a c b)⁻¹ * R a c)
  (hs : ∀ z a b, ψ.toFun z a b = ψ.toFun z b a)

/-- **The crossed structure** of `Vec_A^ω`, graded along `φ`, with these translations and the
crossed braiding by the scalars `R`. -/
def crossed : BraidedGCrossed k Z (VecG k ω) where
  grading := gradingOfHom φ
  action := action ω ψ
  braiding _ X _ Y := braidingIso R X Y
  map_add _ _ _ _ _ := rfl
  map_smul _ _ _ _ _ := rfl
  map_component g h X hX i := by
    rw [mul_comm g h, mul_inv_cancel_right]
    exact hX i
  braiding_naturality_left _ X X' _ _ f Y := by
    change f ▷ Y ≫ (braidingIso R X' Y).hom = (braidingIso R X Y).hom ≫ Y ◁ f
    rw [← tensorHom_id, braidingIso_naturality, id_tensorHom]
  braiding_naturality_right _ X _ Y Y' f := by
    change X ◁ f ≫ (braidingIso R X Y').hom = (braidingIso R X Y).hom ≫ f ▷ X
    rw [← id_tensorHom, braidingIso_naturality, tensorHom_id]
  hexagon_forward g X hX Y Z := by
    change (α_ X Y Z).hom ≫ (braidingIso R X (Y ⊗ Z)).hom ≫ descale ω ψ g Y Z ▷ X ≫
        (α_ Y Z X).hom =
      (braidingIso R X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braidingIso R X Z).hom
    rw [descale, braidingIso_hom R X (Y ⊗ Z), braidingIso_hom R X Y, braidingIso_hom R X Z,
      associator_hom_eq X Y Z, associator_hom_eq Y Z X, associator_hom_eq Y X Z,
      mono_whiskerRight, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    rintro ⟨⟨x, y⟩, z⟩
    have h₁ := congrArg Units.val (hf (X.deg x) (Y.deg y) (Z.deg z))
    rw [hX x] at h₁
    simp only [Units.val_mul] at h₁
    change (ω.1 (X.deg x) (Y.deg y) (Z.deg z) : k) *
        ((R (X.deg x) (Y.deg y * Z.deg z) : k) *
          ((((ψ.toFun g (Y.deg y) (Z.deg z))⁻¹ : kˣ) : k) *
            (ω.1 (Y.deg y) (Z.deg z) (X.deg x) : k))) =
      (R (X.deg x) (Y.deg y) : k) *
        ((ω.1 (Y.deg y) (X.deg x) (Z.deg z) : k) * (R (X.deg x) (Z.deg z) : k))
    linear_combination h₁
  hexagon_reverse g h X Y hX hY Z := by
    change (α_ X Y Z).inv ≫ (braidingIso R (X ⊗ Y) Z).hom ≫ 𝟙 Z ▷ (X ⊗ Y) ≫ (α_ Z X Y).inv =
      X ◁ (braidingIso R Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidingIso R X Z).hom ▷ Y
    rw [id_whiskerRight, Category.id_comp, braidingIso_hom R (X ⊗ Y) Z, braidingIso_hom R Y Z,
      braidingIso_hom R X Z, associator_inv_eq X Y Z, associator_inv_eq Z X Y,
      associator_inv_eq X Z Y, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    rintro ⟨x, y, z⟩
    have h₁ := congrArg Units.val (hr (X.deg x) (Y.deg y) (Z.deg z))
    simp only [Units.val_mul] at h₁
    change (((ω.1 (X.deg x) (Y.deg y) (Z.deg z))⁻¹ : kˣ) : k) *
        ((R (X.deg x * Y.deg y) (Z.deg z) : k) *
          (((ω.1 (Z.deg z) (X.deg x) (Y.deg y))⁻¹ : kˣ) : k)) =
      (R (Y.deg y) (Z.deg z) : k) *
        ((((ω.1 (X.deg x) (Z.deg z) (Y.deg y))⁻¹ : kˣ) : k) * (R (X.deg x) (Z.deg z) : k))
    linear_combination h₁
  braiding_action g h X hX Y := by
    change (braidingIso R X Y).hom ≫ descale ω ψ g Y X ≫ 𝟙 Y ▷ X =
      descale ω ψ g X Y ≫ (braidingIso R X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y) ▷ X
    rw [Category.id_comp, id_whiskerRight, Category.comp_id, Category.comp_id, descale,
      descale, braidingIso_hom, mono_comp_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun p => ?_
    rw [hs g (X.deg p.1), mul_comm]
    rfl

end FurtherNotions.SemionDefects

end
