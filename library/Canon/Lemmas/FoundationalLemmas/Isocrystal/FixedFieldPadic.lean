import Canon.Lemmas.FoundationalLemmas.Isocrystal.SlopeSubspace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.Compare

/-!
# The fixed field of the Frobenius is the field of `p`-adic numbers

A Witt vector over a field of characteristic `p` that is fixed by the Frobenius has its coefficients
in the prime field, and `W(𝔽_p) = ℤ_p`. So the fixed field `L₀` of `σ` in `L = W(k)[1/p]`, over
which representations are taken in an isocrystal with `G`-structure, is `ℚ_p`.

## Main results

* `FoundationalLemmas.Isocrystal.nonempty_ringEquiv_padic`
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]

/-- The inclusion `ℤ_p = W(𝔽_p) → W(k)`. -/
def padicIntToWitt : ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.equiv p).symm.toRingHom

/-- The inclusion `ℤ_p → L`. -/
def padicIntToFraction : ℤ_[p] →+* K(p, k) :=
  (algebraMap (WittVector p k) K(p, k)).comp (padicIntToWitt p k)

/-- `ℤ_p → L` is injective. -/
theorem padicIntToFraction_injective : Function.Injective (padicIntToFraction p k) :=
  (IsFractionRing.injective (WittVector p k) K(p, k)).comp
    ((WittVector.map_injective _ (RingHom.injective _)).comp (RingEquiv.injective _))

/-- The inclusion `ℚ_p → L`. -/
def padicToFraction : ℚ_[p] →+* K(p, k) :=
  IsFractionRing.lift (padicIntToFraction_injective p k)

variable {p k}

/-- A Witt vector over `k` fixed by the Frobenius comes from `ℤ_p`. -/
theorem exists_padicInt_of_frobenius_eq {x : WittVector p k}
    (hx : WittVector.frobenius x = x) : ∃ z : ℤ_[p], padicIntToWitt p k z = x := by
  have hc : ∀ n, ∃ a : ZMod p, ZMod.castHom (dvd_refl p) k a = x.coeff n := fun n => by
    have h : x.coeff n ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).2
      ((WittVector.coeff_frobenius_charP (p := p) x n).symm.trans
          (congrArg (fun y => y.coeff n) hx))
    rw [← ZMod.fieldRange_castHom_eq_bot p] at h
    exact RingHom.mem_fieldRange.1 h
  choose a ha using hc
  refine ⟨WittVector.equiv p (WittVector.mk p a), ?_⟩
  refine WittVector.ext fun n => ?_
  rw [padicIntToWitt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, WittVector.map_coeff, WittVector.coeff_mk, ha]

variable [PerfectRing k p]

/-- `ℤ_p` is fixed by the Frobenius of `L`. -/
theorem frobenius_padicIntToFraction (z : ℤ_[p]) :
    φ(p, k) (padicIntToFraction p k z) = padicIntToFraction p k z := by
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans ?_
  refine congrArg (algebraMap (WittVector p k) K(p, k)) (WittVector.ext fun n => ?_)
  change (WittVector.frobenius (padicIntToWitt p k z)).coeff n = _
  rw [WittVector.coeff_frobenius_charP, padicIntToWitt, RingHom.comp_apply, WittVector.map_coeff,
    ← map_pow, ZMod.pow_card]
  rfl

/-- `ℚ_p` is fixed by the Frobenius of `L`. -/
theorem frobenius_padicToFraction (x : ℚ_[p]) :
    φ(p, k) (padicToFraction p k x) = padicToFraction p k x := by
  suffices h : φ(p, k).comp (padicToFraction p k) = padicToFraction p k from
    RingHom.congr_fun h x
  refine IsFractionRing.ringHom_ext fun z : ℤ_[p] => ?_
  rw [RingHom.comp_apply, padicToFraction, IsFractionRing.lift_algebraMap]
  exact frobenius_padicIntToFraction z

/-- An element of `L` fixed by the Frobenius comes from `ℚ_p`. -/
theorem exists_padic_of_frobenius_eq {c : K(p, k)} (hc : φ(p, k) c = c) :
    ∃ x : ℚ_[p], padicToFraction p k x = c := by
  rcases eq_or_ne c 0 with rfl | h
  · exact ⟨0, map_zero _⟩
  obtain ⟨a, w, rfl⟩ := exists_eq_zpow_mul_unitImage h
  rw [map_mul, map_zpow₀, map_natCast] at hc
  have hw : φ(p, k) (unitImage w) = unitImage w :=
    mul_left_cancel₀ (zpow_ne_zero a (FractionRing.p_nonzero p k)) hc
  have hw' : WittVector.frobenius (w : WittVector p k) = w :=
    IsFractionRing.injective (WittVector p k) K(p, k)
      ((IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).symm.trans hw)
  obtain ⟨z, hz⟩ := exists_padicInt_of_frobenius_eq hw'
  refine ⟨(p : ℚ_[p]) ^ a * algebraMap ℤ_[p] ℚ_[p] z, ?_⟩
  rw [map_mul, map_zpow₀, map_natCast, padicToFraction, IsFractionRing.lift_algebraMap,
    padicIntToFraction, RingHom.comp_apply, hz]
  rfl

variable (p k) in
/-- The fixed field of the Frobenius of `L = W(k)[1/p]` is `ℚ_p`. -/
theorem nonempty_ringEquiv_padic :
    Nonempty (ℚ_[p] ≃+* FractionRing.frobeniusFixedField p k) := by
  refine ⟨RingEquiv.ofBijective ((padicToFraction p k).codRestrict
    (FractionRing.frobeniusFixedField p k) frobenius_padicToFraction) ⟨RingHom.injective _, ?_⟩⟩
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ := exists_padic_of_frobenius_eq hc
  exact ⟨x, Subtype.ext hx⟩

end FoundationalLemmas.Isocrystal

end
