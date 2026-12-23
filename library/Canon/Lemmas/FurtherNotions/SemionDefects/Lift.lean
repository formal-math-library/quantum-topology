/-
The lift of the semion category extended by defects that fuse to the semion.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.LineEntry
import Canon.Lemmas.FurtherTheory.FourthInvariant.TwistedLift
import Canon.Lemmas.ModularExtension.SpinModular
import Canon.Lemmas.FurtherNotions.SemionDefects.Extension

/-!
# The lift of the semion category with defects that fuse to the semion

The defects of `FurtherNotions.SemionDefects.extension` act on the semion category by the identity
functor. Two of them compose to the double braiding with the semion, their product: the associated
lift is the twist of the trivial one by the cocycle of lines with value the semion.

* `FurtherNotions.SemionDefects.semionCocycle`: the cocycle of lines.
* `FurtherNotions.SemionDefects.lifted`: the extension with its lift.
-/

noncomputable section

namespace FurtherNotions.SemionDefects

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG
open FurtherTheory.FourthInvariant
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] SemionLift.semionCatBraided

/-- The semion for two defects, and the unit otherwise. -/
def fusion (g h : Two) : Two := if g = genTwo ∧ h = genTwo then genTwo else 1

/-- The products of two defects satisfy the cocycle identity. -/
theorem fusion_assoc :
    ∀ g h l : Two, fusion (g * h) l * fusion g h = fusion g (h * l) * fusion h l := by
  decide

/-- **Two defects fuse to the semion**: the cocycle of lines. -/
def semionCocycle : LineCocycle SemionLift.semionCat Two where
  line g h := single ℂ _ (fusion g h)
  isInvertible _ _ := isInvertible_single _ _
  iso {g h l gh hl} p q := lineIso ℂ _ (by
    subst p q
    exact fusion_assoc g h l)

/-- The braiding of the semion category. -/
theorem semion_braid_eq (a b : Two) : semion.1.2 a b = e (4 * a.toAdd.val * b.toAdd.val) := by
  rw [semion_braid, ← e_four, ← e_zero, ← apply_ite]
  congr 1
  revert a b
  decide

/-- The double braiding of the lines of degrees `a` and `b`. -/
def monodromy (a b : Two) : ℂˣ := semion.1.2 a b * semion.1.2 b a

/-- The automorphism of an object by a function of the degree. -/
def scaleAut (χ : Two → ℂˣ) (b : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) : b ≅ b :=
  monoIso (Equiv.refl _) (Obj.DegPreserving.refl b) fun i => χ (b.deg i)

/-- The double braiding with the line of two defects acts on an object by a scalar in each degree.
-/
theorem monodromyApp_eq (g h : Two) (b : SemionLift.semionCat.carrier) :
    monodromyApp (semionCocycle.isInvertible g h) b =
      (scaleAut (monodromy (fusion g h)) b).hom := by
  refine (whiskerRight_bijective_of_isInvertible (semionCocycle.isInvertible g h) b b).1 ?_
  refine (monodromyApp_whiskerRight _ b).trans ?_
  let b' : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := b
  let z : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := single ℂ _ (fusion g h)
  change (β_ b' z).hom ≫ (β_ z b').hom = (scaleAut (monodromy (fusion g h)) b').hom ▷ z
  rw [double_braiding_eq, scaleAut, monoIso_hom, mono_whiskerRight]
  refine mono_congr (fun _ => rfl) fun p => ?_
  exact congrArg Units.val (mul_comm _ _)

/-- Functions of the degree are natural. -/
theorem scaleAut_naturality (χ : Two → ℂˣ) {b b' : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)}
    (f : b ⟶ b') : f ≫ (scaleAut χ b').hom = (scaleAut χ b).hom ≫ f := by
  apply hom_ext
  intro i j
  rw [scaleAut, scaleAut, monoIso_hom, monoIso_hom, mat_comp_mono, mat_mono_comp]
  change mat f i j * (χ (b'.deg j) : ℂ) = (χ (b.deg i) : ℂ) * mat f i j
  by_cases h : b.deg i = b'.deg j
  · rw [h, mul_comm]
  · rw [mat_eq_zero f h, zero_mul, mul_zero]

/-- The square root of the double braiding by which a defect acts on the semion. -/
def halfCharge (g a : Two) : ℂˣ := e (4 * g.toAdd.val * a.toAdd.val)

/-- The signs are trivial when the two elements of `ℤ/4` are trivial. -/
theorem signs_one (g : Two) : signs.toFun g 1 1 = 1 := by
  change e (8 * g.toAdd.val * carry 1 1) = 1
  rw [← e_zero]
  exact congrArg e (mul_zero _)

/-- A defect acts trivially on the unit. -/
theorem halfCharge_one (g : Two) : halfCharge g 1 = 1 := by
  rw [halfCharge, ← e_zero]
  exact congrArg e (mul_zero _)

/-- The square roots are characters up to the signs of the translations. -/
theorem halfCharge_mul (g a b : Two) :
    signs.toFun g (double a) (double b) * halfCharge g (a * b) =
      halfCharge g a * halfCharge g b := by
  simp only [halfCharge, signs, ← e_add]
  congr 1
  revert g a b
  decide

/-- Two of them compose to the double braiding with the fusion of the two defects. -/
theorem halfCharge_comp (g h a : Two) :
    halfCharge (g * h) a = halfCharge h a * (halfCharge g a * monodromy (fusion g h) a) := by
  simp only [halfCharge, monodromy, semion_braid_eq, ← e_add]
  congr 1
  revert g h a
  decide

/-- **The extension with its lift.** -/
def lifted : LiftedExtension semionCocycle.lift where
  extension := extension
  liftIso g := NatIso.ofComponents
    (fun b => (extension.total.crossed.grading.component 1).isoMk
      (semionFunctor.mapIso (scaleAut (halfCharge g) b)))
    (fun {b b'} f => ObjectProperty.hom_ext _ (by
      have h := congrArg semionFunctor.map (scaleAut_naturality (halfCharge g) f)
      exact ((semionFunctor.map_comp _ _).symm.trans h).trans (semionFunctor.map_comp _ _)))
  liftIso_monoidal g :=
    { unit := ObjectProperty.hom_ext _ (by
        change ((unitComparison (ω := cocycleFour) (ω' := cocycleFour) (signs.toFun g)).hom ≫
            relabelMap cocycleFour (pushε doubleHom).hom) ≫
              pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge g) (𝟙_ _)).hom =
          (pushε doubleHom).hom ≫ 𝟙 _
        rw [unitComparison_hom, pushε_hom_eq, relabelMap_mono, scaleAut, monoIso_hom,
          pushMap_mono, Category.comp_id, mono_comp_mono, mono_comp_mono]
        refine mono_congr (fun _ => rfl) fun i => ?_
        change (((signs.toFun g 1 1)⁻¹ : ℂˣ) : ℂ) * 1 * (halfCharge g 1 : ℂ) = 1
        rw [signs_one, halfCharge_one, inv_one, Units.val_one, mul_one, mul_one])
      tensor := fun X Y => ObjectProperty.hom_ext _ (by
        let X' : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := X
        let Y' : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := Y
        change ((tensorator (ω := cocycleFour) (ω' := cocycleFour) (signs.toFun g)
            (pushObj cocycleFour doubleHom.toMonoidHom X')
            (pushObj cocycleFour doubleHom.toMonoidHom Y')).hom ≫
            relabelMap cocycleFour (pushμ doubleHom X' Y').hom) ≫
              pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge g) (X' ⊗ Y')).hom =
          (pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge g) X').hom ⊗ₘ
            pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge g) Y').hom) ≫
              (pushμ doubleHom X' Y').hom ≫ 𝟙 _
        rw [tensorator_hom, pushμ_hom_eq, relabelMap_mono, scaleAut, scaleAut, scaleAut,
          monoIso_hom, monoIso_hom, monoIso_hom, pushMap_mono, pushMap_mono, pushMap_mono,
          Category.comp_id, MonoidalCategory.tensorHom_def, mono_whiskerRight, whiskerLeft_mono,
          mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
        refine mono_congr (fun _ => rfl) fun i => ?_
        have h := congrArg Units.val (halfCharge_mul g (X'.deg i.1) (Y'.deg i.2))
        simp only [Units.val_mul] at h
        change (signs.toFun g (double (X'.deg i.1)) (double (Y'.deg i.2)) : ℂ) * 1 *
            (halfCharge g (X'.deg i.1 * Y'.deg i.2) : ℂ) =
          (halfCharge g (X'.deg i.1) : ℂ) * (halfCharge g (Y'.deg i.2) : ℂ) * 1
        rw [mul_one, mul_one, h]) }
  liftIso_γ g h b := by
    rw [semionCocycle.autTensorator_lift, monodromyApp_eq]
    let b' : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := b
    change 𝟙 _ ≫ pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge (g * h)) b').hom =
      pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge h) b').hom ≫
        pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (halfCharge g) b').hom ≫
          pushMap cocycleFour doubleHom.toMonoidHom (scaleAut (monodromy (fusion g h)) b').hom
    rw [Category.id_comp, scaleAut, scaleAut, scaleAut, scaleAut, monoIso_hom, monoIso_hom,
      monoIso_hom, monoIso_hom, pushMap_mono, pushMap_mono, pushMap_mono, pushMap_mono,
      mono_comp_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun i => ?_
    have key := congrArg Units.val (halfCharge_comp g h (b'.deg i))
    simp only [Units.val_mul] at key
    exact key

end FurtherNotions.SemionDefects

end
