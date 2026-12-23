/-
The factor of a birth for links: a birth of a pair of critical points on a component of a link
multiplies the Kontsevich integral, by the connected sum along the component, by the series of
a zigzag.
-/
import Canon.Lemmas.Kontsevich.Link.BirthGeometry
import Canon.Lemmas.Kontsevich.Link.InsertFactor

/-!
# The factor of a birth, for links

If the Kontsevich integral is constant along families of Morse links, a birth of a pair of
critical points of the height on the component `i` changes it by the connected sum along that
component with the series of the ascending or of the descending zigzag of any profile
(`Kontsevich.LinkInvariance.birth_factor_of`).  The link after the birth is joined by such
families to a link with a straight piece and an inserted zigzag (`exists_birth_geometry`), and
the integral of that link is the connected sum of the series of the zigzag and the integral of
the straight link (`integral_eq_connectedSum_series_of_isInsert`).
-/

open scoped Manifold ContDiff
open Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance (ZigzagProfile)

variable {k : ℕ}

/-- **The factor of a birth.**  If the Kontsevich integral is constant along families of Morse
links whose critical values are pairwise different off finitely many times, then a birth of a
pair of critical points on the component `i` multiplies the integral, by the connected sum along
that component, by the series of the ascending or of the descending zigzag of a profile,
according to the direction of the strand, and adds two critical points on that component and
none on the others. -/
theorem birth_factor_of (Z : ZigzagProfile)
    (hMorse : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
      (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) →
      integral (F a) = integral (F b))
    {F : ℝ → Link3 k} {e : ℝ} {i : Fin k} {s₀ ρ u v : ℝ} (S : Finset ℝ)
    (hF : IsSmoothFamily F) (hbd : IsBirthDeathAt F e i s₀) (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    (hu : u ∈ Icc (e - ρ) (e + ρ)) (hv : v ∈ Icc (e - ρ) (e + ρ))
    (hub : (u - e) * birthSign F e i s₀ < 0) (hvb : 0 < (v - e) * birthSign F e i s₀) :
    integral (F u) =
        Completed.connectedSum i
          (if 0 < iteratedDeriv 3 ((F e).height i) s₀ then Z.series true else Z.series false)
          (integral (F v)) ∧
      numCritical (F u) i = numCritical (F v) i + 2 ∧
      ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j := by
  obtain ⟨K, s₁, ρ', εs, V, hKM, hvK, hεs, hρ', hstr, hβV, hpl, hreg, hins, hcount⟩ :=
    exists_birth_geometry hF hbd hρ hM S hS Z hu hv hub hvb
  have hIv : integral (F v) = integral K := MorseJoined.eq_of_forall integral hMorse hvK
  have hV2 : V 2 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hβV
    exact lt_irrefl _ hβV
  have hX := integral_eq_connectedSum_series_of_isInsert Z hKM hρ' hstr hV2 hpl hreg hεs
    (integral (F u)) (fun ε hε hle => by
      obtain ⟨K', hK', hK'M, hj⟩ := hins ε hε hle
      exact ⟨K', hK', hK'M, (MorseJoined.eq_of_forall integral hMorse hj).symm⟩)
  refine ⟨?_, hcount⟩
  rw [hX, hIv]
  by_cases hβ : 0 < iteratedDeriv 3 ((F e).height i) s₀
  · rw [if_pos hβ, if_pos (pos_of_mul_pos_right hβV hβ.le)]
  · have hV : ¬ 0 < V 2 := fun hV => hβ (pos_of_mul_pos_left hβV hV.le)
    rw [if_neg hβ, if_neg hV]

end LinkInvariance

end Kontsevich

end
