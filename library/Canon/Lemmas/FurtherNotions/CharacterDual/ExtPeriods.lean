import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Extensions by the periods of the exponential

The group `Ext¹ (A, ℤ(1))` of extensions of an abelian group `A` by the group `ℤ(1) = 2πi ℤ` is the
cokernel of `exp : Hom (A, ℂ) → Hom (A, ℂˣ)`, as `ℂ` is divisible.

## Main statements

* `FurtherNotions.CharacterDual.surjective_characterExtension`,
  `FurtherNotions.CharacterDual.characterExtension_eq_zero_iff`: extensions are characters modulo
  exponentials.
* `FurtherNotions.CharacterDual.exists_comp_characterExtension`,
  `FurtherNotions.CharacterDual.exists_injective_ext`: homomorphisms on the group of extensions.
-/

open CategoryTheory Abelian

noncomputable section

namespace FurtherNotions.CharacterDual

/-- The group `ℤ(1)` of the periods of the exponential. -/
abbrev Periods : AddSubgroup ℂ := AddSubgroup.zmultiples (2 * Real.pi * Complex.I)

/-- The exponential `ℂ → ℂˣ`, written additively. -/
def expInt : ℂ →ₗ[ℤ] Additive ℂˣ :=
  (AddMonoidHom.mk' (fun z => Additive.ofMul (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)))
    fun z w => Additive.toMul.injective (Units.ext (Complex.exp_add z w))).toIntLinearMap

/-- The values of the exponential. -/
theorem expInt_eq_iff {z : ℂ} {u : ℂˣ} : expInt z = Additive.ofMul u ↔ Complex.exp z = u :=
  Additive.ofMul.injective.eq_iff.trans Units.ext_iff

/-- The periods are the solutions of `exp z = 1`. -/
theorem mem_periods_iff {z : ℂ} : z ∈ Periods ↔ Complex.exp z = 1 :=
  Iff.symm (Complex.exp_eq_one_iff.trans
    ⟨fun ⟨n, hn⟩ => ⟨n, (zsmul_eq_mul _ n).trans hn.symm⟩,
      fun ⟨n, hn⟩ => ⟨n, hn.symm.trans (zsmul_eq_mul _ n)⟩⟩)

/-- The kernel of the exponential is the group of the periods. -/
theorem exact_expInt : Function.Exact Periods.subtype.toIntLinearMap expInt := fun z =>
  (expInt_eq_iff (u := 1)).trans (mem_periods_iff.symm.trans
    ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨w, h⟩ => h ▸ w.2⟩)

/-- The exponential sequence `0 → ℤ(1) → ℂ → ℂˣ → 0`. -/
abbrev expSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ModuleCat.shortComplexOfCompEqZero Periods.subtype.toIntLinearMap expInt
    exact_expInt.linearMap_comp_eq_zero

/-- The exponential sequence is exact. -/
theorem shortExact_expSequence : expSequence.ShortExact :=
  ModuleCat.shortComplex_shortExact _ exact_expInt Subtype.val_injective fun u =>
    ⟨Complex.log (Additive.toMul u : ℂˣ),
      expInt_eq_iff.2 (Complex.exp_log (Units.ne_zero _))⟩

/-- The group `ℂ` is an injective `ℤ`-module. -/
theorem injective_expSequence : Injective expSequence.X₂ := by
  have : DivisibleBy ℂ ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn z =>
    ⟨z / n, (zsmul_eq_mul _ n).trans (mul_div_cancel₀ z (Int.cast_ne_zero.2 hn))⟩
  exact (AddCommGrpCat.injective_as_module_iff ℂ).2 (AddCommGrpCat.injective_of_divisible ℂ)

variable (A : Type) [CommGroup A]

/-- A character of `A` as a homomorphism of `ℤ`-modules to `ℂˣ`. -/
def characterHom : Additive (A →* ℂˣ) ≃+ (ModuleCat.of ℤ (Additive A) ⟶ expSequence.X₃) where
  toFun c := ModuleCat.ofHom (MonoidHom.toAdditive c.toMul).toIntLinearMap
  invFun f := Additive.ofMul (MonoidHom.toAdditive.symm f.hom.toAddMonoidHom)
  map_add' _ _ := rfl

/-- The extension of `A` by `ℤ(1)` that is pulled back from the exponential sequence along a
character of `A`. -/
def characterExtension :
    Additive (A →* ℂˣ) →+ Ext (ModuleCat.of ℤ (Additive A)) (ModuleCat.of ℤ Periods) 1 :=
  (shortExact_expSequence.extClass.postcomp _ (zero_add 1)).comp
    ((characterHom A).trans Ext.addEquiv₀.symm).toAddMonoidHom

/-- Every extension of `A` by `ℤ(1)` is pulled back from the exponential sequence. -/
theorem surjective_characterExtension : Function.Surjective (characterExtension A) := fun e => by
  have := injective_expSequence
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ shortExact_expSequence e
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨c, rfl⟩ := ((characterHom A).trans Ext.addEquiv₀.symm).surjective x
  exact ⟨c, hx⟩

variable {A}

/-- The extension along a character splits exactly when the character is an exponential. -/
theorem characterExtension_eq_zero_iff (c : A →* ℂˣ) :
    characterExtension A (Additive.ofMul c) = 0 ↔
      ∃ a : A →* Multiplicative ℂ, ∀ x, (c x : ℂ) = Complex.exp (Multiplicative.toAdd (a x)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ shortExact_expSequence _ (zero_add 1) h
    obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    have key : a ≫ expSequence.g = characterHom A (Additive.ofMul c) :=
      Ext.addEquiv₀.symm.injective ((Ext.mk₀_comp_mk₀ _ _).symm.trans hx)
    refine ⟨MonoidHom.toAdditive.symm a.hom.toAddMonoidHom, fun x => ?_⟩
    exact (expInt_eq_iff.1 (ConcreteCategory.congr_hom key (Additive.ofMul x))).symm
  · rintro ⟨a, ha⟩
    let a' : ModuleCat.of ℤ (Additive A) ⟶ expSequence.X₂ :=
      ModuleCat.ofHom (MonoidHom.toAdditive a).toIntLinearMap
    have key : characterHom A (Additive.ofMul c) = a' ≫ expSequence.g := by
      refine ConcreteCategory.hom_ext _ _ fun x => Additive.toMul.injective (Units.ext ?_)
      exact ha x
    have h : ((Ext.mk₀ a').comp (Ext.mk₀ expSequence.g) (zero_add 0)).comp
        shortExact_expSequence.extClass (zero_add 1) = 0 := by
      rw [Ext.comp_assoc_of_second_deg_zero, shortExact_expSequence.comp_extClass, Ext.comp_zero]
    rw [Ext.mk₀_comp_mk₀, ← key] at h
    exact h

/-- The extension along a character is natural in the group. -/
theorem mk₀_comp_characterExtension {A' : Type} [CommGroup A'] (f : A' →* A) (c : A →* ℂˣ) :
    (Ext.mk₀ (ModuleCat.ofHom (MonoidHom.toAdditive f).toIntLinearMap)).comp
        (characterExtension A (Additive.ofMul c)) (zero_add 1) =
      characterExtension A' (Additive.ofMul (c.comp f)) :=
  Ext.mk₀_comp_mk₀_assoc _ (characterHom A (Additive.ofMul c)) _

variable {C : Type*} [AddCommGroup C] (Φ : (A →* ℂˣ) →* Multiplicative C)
  (hΦ : ∀ c, Φ c = 1 ↔
    ∃ a : A →* Multiplicative ℂ, ∀ x, (c x : ℂ) = Complex.exp (Multiplicative.toAdd (a x)))

include hΦ

/-- A homomorphism on the characters of `A` whose kernel is the group of the exponentials factors
through an injective homomorphism on the extensions of `A` by `ℤ(1)`. -/
theorem exists_comp_characterExtension :
    ∃ i : Ext (ModuleCat.of ℤ (Additive A)) (ModuleCat.of ℤ Periods) 1 →+ C,
      Function.Injective i ∧
        ∀ c, i (characterExtension A (Additive.ofMul c)) = Multiplicative.toAdd (Φ c) := by
  have hd := surjective_characterExtension A
  have hker := characterExtension_eq_zero_iff (A := A)
  generalize characterExtension A = d at hd hker ⊢
  have key (x y : Additive (A →* ℂˣ)) : d x = d y ↔ Φ x.toMul = Φ y.toMul := by
    rw [← sub_eq_zero, ← map_sub, ← div_eq_one (a := Φ x.toMul), ← map_div]
    exact (hker _).trans (hΦ _).symm
  have hs (e) : d (Function.surjInv hd e) = e := Function.surjInv_eq hd e
  refine ⟨AddMonoidHom.mk' (fun e => (Φ (Function.surjInv hd e).toMul).toAdd) fun e e' => ?_,
    fun e e' h => ?_, fun c => congrArg Multiplicative.toAdd ((key _ _).1 (hs _))⟩
  · refine congrArg Multiplicative.toAdd (((key _ _).1 ?_).trans (map_mul Φ _ _))
    exact (hs _).trans ((congrArg₂ _ (hs e) (hs e')).symm.trans (map_add d _ _).symm)
  · rw [← hs e, ← hs e']
    exact (key _ _).2 h

/-- A homomorphism on the characters of `A` whose kernel is the group of the exponentials is an
injective homomorphism on the extensions of `A` by `ℤ(1)`. -/
theorem exists_injective_ext :
    ∃ i : Ext (ModuleCat.of ℤ (Additive A)) (ModuleCat.of ℤ Periods) 1 →+ C,
      Function.Injective i ∧ ∀ g, (∃ e, i e = g) ↔ ∃ c, Φ c = Multiplicative.ofAdd g := by
  obtain ⟨i, hi, h⟩ := exists_comp_characterExtension Φ hΦ
  refine ⟨i, hi, fun g => ⟨?_, fun ⟨c, hc⟩ => ⟨_, (h c).trans (congrArg _ hc)⟩⟩⟩
  rintro ⟨e, rfl⟩
  obtain ⟨c, rfl⟩ := surjective_characterExtension A e
  exact ⟨c.toMul, congrArg Multiplicative.ofAdd (h c.toMul).symm⟩

end FurtherNotions.CharacterDual
