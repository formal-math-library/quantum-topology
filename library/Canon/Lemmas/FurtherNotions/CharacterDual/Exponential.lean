import Canon.Lemmas.FurtherNotions.CharacterDual.Connective
import Canon.Lemmas.FurtherNotions.CharacterDual.EilenbergMacLane
import Canon.Lemmas.StableHomotopy.FiberInvariance
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The exponential map of spectra

The exponential `ℂ → ℂˣ` is a homomorphism `π_0 Hℂ → ℂˣ`, so it gives a map of spectra from the
Eilenberg–MacLane spectrum `Hℂ` to the spectrum `I_{ℂˣ}` that represents the characters of `π_0`.

## Main results

* `FurtherNotions.CharacterDual.exists_exponentialMap`: the exponential map exists.
* `FurtherNotions.CharacterDual.nonempty_iso_fiber`: its homotopy fibre is unique.
-/

open CategoryTheory Limits SequentialSpectrum Triangulated.CompactThick

namespace FurtherNotions.CharacterDual

/-- The exponential as a homomorphism to the non-zero complex numbers. -/
noncomputable def expUnits : Multiplicative ℂ →* ℂˣ := Complex.expMonoidHom.toHomUnits

/-- The value of `expUnits`. -/
theorem coe_expUnits (z : Multiplicative ℂ) :
    (expUnits z : ℂ) = Complex.exp (Multiplicative.toAdd z) := rfl

/-- The group of non-zero complex numbers is divisible. -/
theorem baer_units : Module.Baer ℤ (Additive ℂˣ) := by
  have : DivisibleBy (Additive ℂˣ) ℤ :=
    Function.Surjective.divisibleBy
      (fun z : ℂ => Additive.ofMul (expUnits (Multiplicative.ofAdd z)))
      (fun w => ⟨Complex.log w.toMul, Additive.toMul.injective (Units.ext
        (Complex.exp_log w.toMul.ne_zero))⟩)
      fun z n => congrArg Additive.ofMul (map_zpow expUnits (Multiplicative.ofAdd z) n)
  exact .of_divisible _

/-- A spectrum that represents the characters of `π_0` is a Brown–Comenetz dual. -/
theorem isBrownComenetzDual_of_representsCharacters {I : SequentialSpectrum.{0}}
    {ε : I.homotopyGroup 0 →* ℂˣ} (h : I.RepresentsCharacters ε) : I.IsBrownComenetzDual ε :=
  fun B => ⟨h B, fun f g => MonoidHom.ext fun z =>
    (congrArg ε (hoHomotopyGroupCommGrp_map_add 0 f g z)).trans (map_mul ε _ _)⟩

/-- **The exponential map.** From an Eilenberg–MacLane spectrum of `ℂ` there is a map to the
spectrum that represents the characters of `π_0` which is the exponential on `π_0`. -/
theorem exists_representsExponential {H I : SequentialSpectrum.{0}}
    {θ : H.homotopyGroup 0 →* Multiplicative ℂ} (hH : H.IsEilenbergMacLane θ)
    {ε : I.homotopyGroup 0 →* ℂˣ} (hI : I.RepresentsCharacters ε) :
    ∃ (H' : SequentialSpectrum.{0}) (θ' : H'.homotopyGroup 0 →* Multiplicative ℂ) (f : H' ⟶ I),
      H'.IsEilenbergMacLane θ' ∧ RepresentsExponential f θ' ε := by
  obtain ⟨g, hg⟩ := (hI H).2 (expUnits.comp θ)
  obtain ⟨⟨A, w, hw, p⟩, rfl⟩ := Roof.exists_toHom_eq g
  refine ⟨A, θ.comp (w.homotopyGroupMap 0), p, ⟨?_, fun k hk => ?_⟩, fun x => ?_⟩
  · exact hH.1.comp (hw 0)
  · have := hH.2 k hk
    exact (hw k).1.subsingleton
  · let y := w.homotopyGroupMap 0 x
    have h := Functor.congr_map (hoHomotopyGroupCommGrp 0) (Roof.map_back_comp_toHom ⟨A, w, hw, p⟩)
    rw [Functor.map_comp] at h
    refine Eq.trans ?_ (congrArg Units.val (DFunLike.congr_fun hg y))
    exact congrArg (fun z => (ε z : ℂ)) (ConcreteCategory.congr_hom h x).symm

/-- **The exponential map exists**: there are an Eilenberg–MacLane spectrum of `ℂ`, a spectrum that
represents the characters of `π_0`, and a map between them that is the exponential on `π_0`. -/
theorem exists_exponentialMap :
    ∃ (H I : SequentialSpectrum.{0}) (θ : H.homotopyGroup 0 →* Multiplicative ℂ)
      (ε : I.homotopyGroup 0 →* ℂˣ) (f : H ⟶ I),
      H.IsEilenbergMacLane θ ∧ I.IsBrownComenetzDual ε ∧ RepresentsExponential f θ ε := by
  obtain ⟨H, θ, hH⟩ := exists_isEilenbergMacLane ℂ
  obtain ⟨I, ε, hI⟩ := exists_representsCharacters ℂˣ baer_units
  obtain ⟨H', θ', f, hH', hf⟩ := exists_representsExponential hH hI
  exact ⟨H', I, θ', ε, f, hH', isBrownComenetzDual_of_representsCharacters hI, hf⟩

/-- The character that a composite pulls back. -/
theorem pullbackCharacter_comp {A B J : SequentialSpectrum.{0}} (ε : J.homotopyGroup 0 →* ℂˣ)
    (a : HomotopyClasses A B) (b : HomotopyClasses B J) :
    pullbackCharacter ε (a ≫ b) =
      (pullbackCharacter ε b).comp ((hoHomotopyGroupCommGrp 0).map a).hom := by
  rw [pullbackCharacter, Functor.map_comp]
  rfl

/-- Two spectra that represent the characters of `π_0` are isomorphic. -/
theorem exists_iso_of_isBrownComenetzDual {I I' : SequentialSpectrum.{0}}
    {ε : I.homotopyGroup 0 →* ℂˣ} {ε' : I'.homotopyGroup 0 →* ℂˣ} (h : I.IsBrownComenetzDual ε)
    (h' : I'.IsBrownComenetzDual ε') :
    ∃ b : toHomotopyCategory.obj I ≅ toHomotopyCategory.obj I',
      pullbackCharacter ε' b.hom = ε := by
  have id {J : SequentialSpectrum.{0}} (ε : J.homotopyGroup 0 →* ℂˣ) :
      pullbackCharacter ε (𝟙 (toHomotopyCategory.obj J)) = ε :=
    MonoidHom.ext fun x => congrArg ε (ConcreteCategory.congr_hom
      (CategoryTheory.Functor.map_id (hoHomotopyGroupCommGrp 0) (toHomotopyCategory.obj J)) x)
  obtain ⟨b, hb⟩ := (h' I).1.2 ε
  obtain ⟨a, ha⟩ := (h I').1.2 ε'
  refine ⟨⟨b, a, (h I).1.1 ?_, (h' I').1.1 ?_⟩, hb⟩
  · rw [pullbackCharacter_comp, ha, id]
    exact hb
  · rw [pullbackCharacter_comp, hb, id]
    exact ha

/-- **The homotopy fibre of the exponential map is unique.** -/
theorem nonempty_iso_fiber {H I H' I' : SequentialSpectrum.{0}}
    {θ : H.homotopyGroup 0 →* Multiplicative ℂ} {ε : I.homotopyGroup 0 →* ℂˣ} {f : H ⟶ I}
    {θ' : H'.homotopyGroup 0 →* Multiplicative ℂ} {ε' : I'.homotopyGroup 0 →* ℂˣ} {f' : H' ⟶ I'}
    (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε) (hf : RepresentsExponential f θ ε)
    (hH' : H'.IsEilenbergMacLane θ') (hI' : I'.IsBrownComenetzDual ε')
    (hf' : RepresentsExponential f' θ' ε') :
    Nonempty (toHomotopyCategory.obj (fiber f) ≅ toHomotopyCategory.obj (fiber f')) := by
  obtain ⟨a, ha, haθ⟩ := exists_isIso_of_isEilenbergMacLane (.of_divisible ℂ) hH hH'
  obtain ⟨b, hb⟩ := exists_iso_of_isBrownComenetzDual hI hI'
  refine nonempty_iso_fiber_of_iso f f' (asIso a) b ((hI' H).1.1 (MonoidHom.ext fun x =>
    Units.ext ?_))
  rw [pullbackCharacter_comp, hb]
  refine (hf x).trans ?_
  rw [asIso_hom, pullbackCharacter_comp]
  refine Eq.trans ?_ (hf' _).symm
  exact congrArg (fun z => Complex.exp (Multiplicative.toAdd z)) (haθ x).symm

end FurtherNotions.CharacterDual
