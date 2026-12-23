/-
The semion category extended by defects that fuse to the semion.
-/
import Canon.Lemmas.FurtherNotions.SemionDefects.ScaledTranslations
import Canon.Lemmas.FurtherNotions.TwistedDouble
import Canon.Lemmas.TensorCat.Picard.LiftDistinguishes
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Semions with defects that fuse to the semion

The graded vector spaces of `ℤ/4` with the cocycle `exp (-2πi a (b + c - [b + c]) / 16)` are graded
by `ℤ/2`. With the crossed braiding `exp (2πi a b / 16)` they extend the semion category, the part
of degrees `0` and `2`: the lines of degrees `1` and `3` are defects whose square is the semion.

* `FurtherNotions.SemionDefects.crossedFour`: the crossed structure.
* `FurtherNotions.SemionDefects.extension`: the extension of the semion category.
* `FurtherNotions.SemionDefects.selfBraiding_defect`: the defect of degree `1` has spin `exp (πi / 8)`.
* `FurtherNotions.SemionDefects.exists_selfBraiding_defect_iff`: its spins after a twist.
-/

noncomputable section

namespace FurtherNotions.SemionDefects

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG
open Functor.LaxMonoidal Functor.OplaxMonoidal

section Unit

variable {k : Type} [Field k] {A Z : Type} [CommGroup A] [CommGroup Z] (ω : mulCocycles₃ A kˣ)
  (ψ : Scalars A Z k)

/-- The identification of the translation by `1` with the identity is the identity. -/
theorem unitIso_action (X : VecG k ω) : (action ω ψ).unitIso.hom.app X = 𝟙 X := by
  refine ((action ω ψ).F 1).map_injective ?_
  rw [GroupAction.map_unitIso_hom_app, NatTrans.comp_app, GroupAction.congrIso_hom_app]
  change 𝟙 X ≫ 𝟙 X = 𝟙 X
  simp

end Unit

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- The cyclic group with four elements. -/
abbrev Four : Type := Multiplicative (ZMod 4)

/-- The sixteenth roots of unity. -/
def root : Multiplicative (ZMod 16) →* ℂˣ := (ZMod.stdAddChar (N := 16)).toMonoidHom.toHomUnits

/-- The root of unity `exp (2πi x / 16)`. -/
def e (x : ZMod 16) : ℂˣ := root (Multiplicative.ofAdd x)

/-- Sums go to products of roots of unity. -/
theorem e_add (x y : ZMod 16) : e (x + y) = e x * e y := map_mul root _ _

/-- The opposite element gives the inverse root of unity. -/
theorem e_neg (x : ZMod 16) : e (-x) = (e x)⁻¹ := map_inv root _

/-- Zero gives one. -/
theorem e_zero : e 0 = 1 := map_one root

/-- The carry of two elements of `ℤ/4`. -/
def carry (a b : Four) : ℕ := (a.toAdd.val + b.toAdd.val) / 4

/-- Multiples go to powers of roots of unity. -/
theorem e_pow (x : ZMod 16) (m : ℕ) : e x ^ m = e (m * x) := by
  rw [e, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  rfl

/-- The cocycle `(a, b, c) ↦ exp (-2πi a (b + c - [b + c]) / 16)` of `ℤ/4`. -/
def cocycleFour : mulCocycles₃ Four ℂˣ :=
  ⟨carryCocycle₃ 4 (e 12), mem_mulCocycles₃.2 (isMulCocycle₃_carryCocycle₃ (by
    rw [e_pow, ← e_zero]
    rfl))⟩

/-- The values of the cocycle in terms of the carry of the last two elements. -/
theorem cocycleFour_apply (a b c : Four) :
    cocycleFour.1 a b c = e (a.toAdd.val * carry b c * 12) := by
  change e 12 ^ _ = _
  rw [e_pow, Nat.cast_mul]
  rfl

/-- The braiding scalars `exp (2πi a b / 16)`. -/
def braid (a b : Four) : ℂˣ := e (a.toAdd.val * b.toAdd.val)

/-- The signs `(-1) ^ (z * carry)` of the tensor structures. -/
def signs : Scalars Four Two ℂ where
  toFun z a b := e (8 * z.toAdd.val * carry a b)
  cocycle z a b c := by
    rw [← e_add, ← e_add]
    congr 1
    revert z a b c
    decide
  map_mul z z' a b := by
    rw [← e_add]
    congr 1
    revert z z' a b
    decide

/-- The crossed structure. -/
def crossedFour : BraidedGCrossed ℂ Two (VecG ℂ cocycleFour) :=
  crossed signs (φ := parity) (R := braid)
    (fun a b c => by
      simp only [cocycleFour_apply, signs, braid, ← e_neg, ← e_add]
      congr 1
      revert a b c
      decide)
    (fun a b c => by
      simp only [cocycleFour_apply, braid, ← e_neg, ← e_add]
      congr 1
      revert a b c
      decide)
    (fun z a b => by
      simp only [signs]
      congr 1
      revert z a b
      decide)

/-- The root of unity `e j` as a complex exponential. -/
theorem e_coe (j : ℤ) : (e (j : ZMod 16) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * j / 16) :=
  ZMod.stdAddChar_coe (N := 16) j

/-- The fourth root of unity `e 4` is the imaginary unit. -/
theorem e_four : e 4 = imagUnit := by
  refine Units.ext ((e_coe 4).trans (Eq.trans (congrArg Complex.exp ?_)
    Complex.exp_pi_div_two_mul_I))
  push_cast
  ring

/-- The root of unity `e 8` is minus one. -/
theorem e_eight : e 8 = -1 := by
  refine Units.ext ((e_coe 8).trans (Eq.trans (congrArg Complex.exp ?_) Complex.exp_pi_mul_I))
  push_cast
  ring

/-- The elements of order two carry the cocycle of the semion. -/
def doubleHom : CocycleHom (k := ℂ) (mulAbelianCocycles₃.toCocycle semion) cocycleFour where
  toMonoidHom := double
  map_cocycle a b c := by
    rw [cocycleFour_apply]
    change _ = if a = genTwo ∧ b = genTwo ∧ c = genTwo then (-1 : ℂˣ) else 1
    rw [← e_eight, ← e_zero, ← apply_ite]
    congr 1
    revert a b c
    decide

/-- The elements of order two carry the braiding of the semion. -/
theorem braid_double (a b : Two) : braid (double a) (double b) = semion.1.2 a b := by
  rw [semion_braid, braid, ← e_four, ← e_zero, ← apply_ite]
  congr 1
  revert a b
  decide

/-- `Vec_{ℤ/4}` with the crossed structure, graded by `ℤ/2`. -/
def total : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ Two where
  carrier := VecG ℂ cocycleFour
  crossed := crossedFour

/-- The semion category in it. -/
def semionFunctor : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) ⥤ total.carrier :=
  pushforward doubleHom

instance : semionFunctor.Monoidal := inferInstanceAs (pushforward doubleHom).Monoidal
instance : semionFunctor.Additive := inferInstanceAs (pushforward doubleHom).Additive
instance : semionFunctor.Linear ℂ := inferInstanceAs ((pushforward doubleHom).Linear ℂ)
instance : semionFunctor.Faithful := inferInstanceAs (pushforward doubleHom).Faithful
instance : semionFunctor.Full := pushforward_full doubleHom (by decide)

/-- An element of `ℤ/4` has trivial parity exactly when it comes from `ℤ/2`. -/
theorem parity_eq_one_iff : ∀ a, parity a = 1 ↔ a ∈ Set.range double := by decide

/-- The semion category lies in the part of trivial degree. -/
theorem semionFunctor_mem (X : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) :
    total.crossed.grading.component 1 (semionFunctor.obj X) :=
  fun i => (parity_eq_one_iff _).2 ⟨X.deg i, rfl⟩

/-- The braiding of an object of degree `1`. -/
theorem trivialBraiding_hom (X : VecG ℂ cocycleFour) (hX : crossedFour.grading.component 1 X)
    (Y : VecG ℂ cocycleFour) :
    (crossedFour.trivialBraiding X hX Y).hom = (braidingIso braid X Y).hom := by
  change (braidingIso braid X Y).hom ≫ (action cocycleFour signs).unitIso.hom.app Y ▷ X = _
  rw [unitIso_action]
  change (braidingIso braid X Y).hom ≫ 𝟙 Y ▷ X = _
  simp

/-- The semion category keeps its braiding. -/
theorem semionFunctor_braided (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) :
    (pushμ doubleHom X Y).hom ≫ pushMap cocycleFour doubleHom.toMonoidHom (β_ X Y).hom =
      (braidingIso braid (pushObj cocycleFour doubleHom.toMonoidHom X)
        (pushObj cocycleFour doubleHom.toMonoidHom Y)).hom ≫ (pushμ doubleHom Y X).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, braiding_hom_eq, braidingIso_hom, pushMap_mono,
    mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, y⟩
  rw [one_mul, mul_one]
  exact congrArg Units.val (braid_double (X.deg x) (Y.deg y)).symm

/-- The extension of the semion category. -/
def extensionBase :
    BraidedGCrossedExtension ℂ Two (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) :=
  letI P := total.crossed.grading.component 1
  letI F := semionFunctor
  letI := SubcategoryLift.monoidal P F semionFunctor_mem
  haveI := SubcategoryLift.additive P F semionFunctor_mem
  haveI := SubcategoryLift.linear (k := ℂ) P F semionFunctor_mem
  haveI : (P.lift F semionFunctor_mem).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (essImage_pushforward_iff doubleHom Y.obj).2
      fun i => (parity_eq_one_iff _).1 (Y.property i)
    exact ⟨X, ⟨P.isoMk e⟩⟩⟩
  haveI : (P.lift F semionFunctor_mem).IsEquivalence := { }
  { total := total
    isFaithful := (gradingOfHom_isFaithful_iff parity).2 (by decide)
    emb := P.lift F semionFunctor_mem
    isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    isEquivalence := inferInstance
    map_braiding := fun X Y => by
      refine ObjectProperty.hom_ext _ ?_
      change μ F X Y ≫ F.map (β_ X Y).hom =
        (total.crossed.trivialBraiding (F.obj X) (semionFunctor_mem X) (F.obj Y)).hom ≫ μ F Y X
      exact (semionFunctor_braided X Y).trans
        (congrArg (· ≫ _) (trivialBraiding_hom _ (semionFunctor_mem X) _).symm) }

attribute [local instance] SemionLift.semionCatBraided

/-- **The semion category extended by defects that fuse to the semion.** -/
def extension : BraidedGCrossedExtension ℂ Two SemionLift.semionCat.carrier :=
  extensionBase

open EquivariantSpin TwistedDouble

/-- The defect of degree `1` in `ℤ/4`, with trivial charge. -/
def defect : Equivariant extension.total.crossed.action where
  obj := single ℂ cocycleFour (Multiplicative.ofAdd 1)
  u _ := Iso.refl _
  comm _ _ := rfl

/-- Its spin is `exp (πi / 8)`. -/
theorem selfBraiding_defect :
    selfBraiding extension.total.crossed defect = (e 1 : ℂ) • 𝟙 (defect.obj ⊗ defect.obj) := by
  rw [selfBraiding_eq _ defect (g := genTwo) fun _ => rfl]
  refine (congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans ((Category.comp_id _).trans ?_)
  let x : VecG ℂ cocycleFour := single ℂ cocycleFour (Multiplicative.ofAdd 1)
  have h : braid (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = e 1 := congrArg e (by decide)
  change (braidingIso braid x x).hom = (e 1 : ℂ) • 𝟙 (x ⊗ x)
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_smul_apply, mat_id_apply_self, mul_one, ← h, braidingIso_hom, mat_mono_apply]
  exact if_pos rfl

/-- **The spins of the defect** after a twist by the carry cocycle of `ζ`. -/
theorem exists_selfBraiding_defect_iff {ζ : ℂˣ} (hζ : ζ ^ 2 = 1) (θ : ℂ) :
    (∃ Y : Equivariant (twist extension hζ).total.crossed.action,
      Nonempty (@Iso extension.total.carrier _ defect.obj Y.obj) ∧
        selfBraiding (twist extension hζ).total.crossed Y = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ t : ℂˣ, t ^ 2 * ζ = 1 ∧ θ = t * e 1 := by
  have : Simple defect.obj := single_simple (k := ℂ) (Multiplicative.ofAdd 1)
  have h := exists_selfBraiding_twist_iff extension hζ (a := 1) defect (fun _ => rfl)
    selfBraiding_defect θ
  simpa [show (1 : ZMod 2).val = 1 from rfl] using h

end FurtherNotions.SemionDefects

end
