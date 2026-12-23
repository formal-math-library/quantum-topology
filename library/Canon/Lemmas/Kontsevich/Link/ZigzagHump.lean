/-
The series of a zigzag is the Kontsevich integral of the hump.
-/
import Canon.Lemmas.Kontsevich.Invariance.Final

/-!
# The series of a zigzag is the integral of the hump

A birth of a pair of critical points of the height on a knot multiplies the Kontsevich integral
by the series of the ascending or of the descending zigzag of a profile, for any profile
(`Kontsevich.Invariance.birth_factor_of_profile`).  Following a generic isotopy from the round
unknot to the hump, and the same isotopy turned by a half-turn about the vertical axis, shows
that both series are the Kontsevich integral of the hump
(`Kontsevich.Invariance.ZigzagProfile.series_eq_integral_hump`).  So a birth on a component of
a link multiplies the integral by the integral of the hump along that component, whatever the
direction of the strand: the invariance of the final Kontsevich integral of links needs no
half-turn of links.
-/

open scoped Manifold ContDiff
open Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- **The factor of a birth, for a given profile.**  A birth of a pair of critical points of the
height multiplies the Kontsevich integral of a knot by the series of the zigzag of the profile
`Z`, ascending or descending with the strand, and adds two critical points. -/
theorem birth_factor_of_profile (Z : ZigzagProfile) {F : ℝ → Knot3} {e s₀ ρ u v : ℝ}
    (S : Finset ℝ) (hF : IsSmoothFamily F) (hbd : IsBirthDeathAt F e s₀) (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    (hu : u ∈ Icc (e - ρ) (e + ρ)) (hv : v ∈ Icc (e - ρ) (e + ρ))
    (hub : (u - e) * birthSign F e s₀ < 0) (hvb : 0 < (v - e) * birthSign F e s₀) :
    integral (F u) =
        (if 0 < iteratedDeriv 3 ((F e).height 0) s₀ then Z.series true else Z.series false) *
          integral (F v) ∧
      numCritical (F u) 0 = numCritical (F v) 0 + 2 := by
  have hMorse : ∀ (G : ℝ → Knot3), IsSmoothFamily G → ∀ a b : ℝ, a ≤ b →
      (∀ w ∈ Icc a b, (G w).IsMorse) → ∀ T : Finset ℝ,
      (∀ w ∈ Icc a b, w ∉ T → HasDistinctCriticalValues (G w)) →
      integral (G a) = integral (G b) :=
    fun _ hG _ _ hab hGM T hT => integral_eq_of_isMorse_family hG hab hGM T hT
  obtain ⟨K, s₁, ρ', εs, V, hKM, hvK, hεs, hρ', hstr, hβV, hpl, hreg, hins, hcount⟩ :=
    exists_birth_geometry hF hbd hρ hM S hS Z hu hv hub hvb
  have hIv : integral (F v) = integral K := MorseJoined.eq_of_forall integral hMorse hvK
  have hV2 : V 2 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hβV
    exact lt_irrefl _ hβV
  have hX := integral_eq_series_mul_of_isInsert Z hKM hρ' hstr hV2 hpl hreg hεs (integral (F u))
    (fun ε hε hle => by
      obtain ⟨K', hK', hK'M, hj⟩ := hins ε hε hle
      exact ⟨K', hK', hK'M, (MorseJoined.eq_of_forall integral hMorse hj).symm⟩)
  refine ⟨?_, hcount⟩
  rw [hX, hIv]
  congr 1
  by_cases hβ : 0 < iteratedDeriv 3 ((F e).height 0) s₀
  · rw [if_pos hβ, if_pos (pos_of_mul_pos_right hβV hβ.le)]
  · have hV : ¬ 0 < V 2 := fun hV => hβ (pos_of_mul_pos_left hβV hV.le)
    rw [if_neg hβ, if_neg hV]

/-- **The series of a zigzag is the integral of the hump.**  The series of the ascending and of
the descending zigzag of a profile are both the Kontsevich integral of the hump. -/
theorem ZigzagProfile.series_eq_integral_hump (Z : ZigzagProfile) (b : Bool) :
    Z.series b = integral hump := by
  set Sup : (Completed ℂ 1)ˣ :=
    (Completed.isUnit_of_apply_zero _ (Z.series_apply_zero true)).unit with hSupdef
  set Sdown : (Completed ℂ 1)ˣ :=
    (Completed.isUnit_of_apply_zero _ (Z.series_apply_zero false)).unit with hSdowndef
  have hSupval : (Sup : Completed ℂ 1) = Z.series true := IsUnit.unit_spec _
  have hSdownval : (Sdown : Completed ℂ 1) = Z.series false := IsUnit.unit_spec _
  have hSup : ((Sup : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 := by
    rw [hSupval]
    exact Z.series_apply_zero true
  have hSdown : ((Sdown : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 := by
    rw [hSdownval]
    exact Z.series_apply_zero false
  -- the rule at a birth, for the two units
  have hB : ∀ (F : ℝ → Knot3) (e s₀ ρ u v : ℝ) (S : Finset ℝ), IsSmoothFamily F →
      IsBirthDeathAt F e s₀ → 0 < ρ →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
      u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
      (u - e) * birthSign F e s₀ < 0 → 0 < (v - e) * birthSign F e s₀ →
        integral (F u) =
            (if 0 < iteratedDeriv 3 ((F e).height 0) s₀ then (Sup : Completed ℂ 1)
              else (Sdown : Completed ℂ 1)) * integral (F v) ∧
          numCritical (F u) 0 = numCritical (F v) 0 + 2 := by
    intro F e s₀ ρ u v S hF hbd hρ hM hS hu hv hub hvb
    rw [hSupval, hSdownval]
    exact birth_factor_of_profile Z S hF hbd hρ hM hS hu hv hub hvb
  -- the round unknot and the hump are related along a generic isotopy
  obtain ⟨G, hG, hG0, hG1, Bs, S, σ, hBD, hM, hS⟩ :=
    exists_generic_isotopy isMorse_roundUnknot isMorse_hump isotopic_roundUnknot_hump
  have hrel : Related Sup Sdown (G 0) (G 1) :=
    related_of_generic
      (fun _ hF _ _ hab hM S hS => integral_eq_of_isMorse_family hF hab hM S hS)
      (fun _ hF _ _ hab hM => numCritical_eq_of_isMorse_family hF hab hM) hB hG Bs S σ hBD hM hS
      _ 0 1 le_rfl zero_le_one le_rfl (fun h0 => lt_irrefl _ (hBD 0 h0).1)
      (fun h1 => lt_irrefl _ (hBD 1 h1).2.1) rfl
  rw [hG0, hG1] at hrel
  obtain ⟨a, c, hc, hZ, hZ'⟩ := hrel
  rw [numCritical_hump, numCritical_roundUnknot] at hc
  rw [integral_roundUnknot, mul_one] at hZ
  rw [flip_hump, flip_roundUnknot, integral_roundUnknot, mul_one, hZ] at hZ'
  have hu : Sup ^ a * Sdown ^ c = Sdown ^ a * Sup ^ c := Units.ext hZ'
  have hac : a + c = 1 := by
    push_cast at hc
    omega
  have hpow : Sup ^ (a - c) = Sdown ^ (a - c) := by
    rw [zpow_sub, zpow_sub, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    exact hu
  have hx : (Sup * Sdown⁻¹) ^ (a - c) = 1 := by
    rw [mul_zpow, inv_zpow, hpow, mul_inv_cancel]
  have hd : a - c ≠ 0 := by omega
  have hx0 : (((Sup * Sdown⁻¹ : (Completed ℂ 1)ˣ) : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 := by
    rw [Units.val_mul, mul_apply_zero, hSup, inv_apply_zero hSdown, one_mul]
  have hSS : Sup = Sdown := mul_inv_eq_one.mp (eq_one_of_zpow_eq_one hx0 hd hx)
  have hhump : integral hump = (Sup : Completed ℂ 1) := by
    rw [hZ, ← hSS, ← zpow_add, hac, zpow_one]
  cases b
  · rw [hhump, hSS, hSdownval]
  · rw [hhump, hSupval]

end Invariance

end Kontsevich

end
