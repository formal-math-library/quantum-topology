/-
The factor of a birth: a birth of a pair of critical points multiplies the Kontsevich integral
by the series of a zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.BirthGeometry
import Canon.Lemmas.Kontsevich.Invariance.InsertFactor
import Canon.Lemmas.Kontsevich.Invariance.ZigzagModel

/-!
# The factor of a birth

If the Kontsevich integral is constant along families of Morse knots, a birth of a pair of
critical points of the height multiplies it by one of two universal series, the series of the
ascending and of the descending zigzag of a profile
(`Kontsevich.Invariance.exists_birth_factor_of`).  The knot after the birth is joined by such
families to a straight knot with an inserted zigzag (`exists_birth_geometry`), and the integral
of that knot is the integral of the straight knot times the series of the zigzag
(`integral_eq_series_mul_of_isInsert`).
-/

open scoped Manifold ContDiff
open Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- **The factor of a birth.**  If the Kontsevich integral is constant along families of Morse
knots whose critical values are pairwise different off finitely many times, then a birth of a
pair of critical points multiplies the integral by one of two universal series, the series of
the ascending and of the descending zigzag of a profile, according to the direction of the
strand, and adds two critical points. -/
theorem exists_birth_factor_of
    (hMorse : ∀ (F : ℝ → Knot3), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
      (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) →
      integral (F a) = integral (F b)) :
    ∃ Sup Sdown : (Completed ℂ 1)ˣ,
      ((Sup : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 ∧
      ((Sdown : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 ∧
      ∀ (F : ℝ → Knot3) (e s₀ ρ u v : ℝ) (S : Finset ℝ), IsSmoothFamily F →
        IsBirthDeathAt F e s₀ → 0 < ρ →
        (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
        (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
        u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
        (u - e) * birthSign F e s₀ < 0 → 0 < (v - e) * birthSign F e s₀ →
          integral (F u) =
              (if 0 < iteratedDeriv 3 ((F e).height 0) s₀ then (Sup : Completed ℂ 1)
                else (Sdown : Completed ℂ 1)) * integral (F v) ∧
            numCritical (F u) 0 = numCritical (F v) 0 + 2 := by
  obtain ⟨Z⟩ := nonempty_zigzagProfile
  refine ⟨(Completed.isUnit_of_apply_zero _ (Z.series_apply_zero true)).unit,
    (Completed.isUnit_of_apply_zero _ (Z.series_apply_zero false)).unit,
    Z.series_apply_zero true, Z.series_apply_zero false, ?_⟩
  intro F e s₀ ρ u v S hF hbd hρ hM hS hu hv hub hvb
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
  rw [hX, hIv, IsUnit.unit_spec, IsUnit.unit_spec]
  congr 1
  by_cases hβ : 0 < iteratedDeriv 3 ((F e).height 0) s₀
  · rw [if_pos hβ, if_pos (pos_of_mul_pos_right hβV hβ.le)]
  · have hV : ¬ 0 < V 2 := fun hV => hβ (pos_of_mul_pos_left hβV hV.le)
    rw [if_neg hβ, if_neg hV]

end Invariance

end Kontsevich

end
