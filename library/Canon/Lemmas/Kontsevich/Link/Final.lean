/-
The final Kontsevich integral is an isotopy invariant of Morse links.
-/
import Canon.Lemmas.Kontsevich.Link.Assembly
import Canon.Lemmas.Kontsevich.Link.GenericIsotopy
import Canon.Lemmas.Kontsevich.Link.MorseFamily
import Canon.Lemmas.Kontsevich.Link.BirthFactor
import Canon.Lemmas.Kontsevich.Link.ZigzagHump

/-!
# Invariance of the final Kontsevich integral of links

The final Kontsevich integral takes the same value on isotopic Morse links.  An isotopy between
Morse links is replaced by a generic one (`exists_generic_isotopy`); along it the Kontsevich
integral is constant while the link stays a Morse link (`integral_eq_of_isMorse_family`), the
numbers of critical points of the components are constant as well
(`numCritical_eq_of_isMorse_family`), and a birth of a pair of critical points on a component
changes the integral by the connected sum along that component with the integral of the hump
(`birth_factor_of`, `Invariance.ZigzagProfile.series_eq_integral_hump`), which the normalisation
by the integral of the hump cancels (`finalIntegral_ofMorse_eq_of_isotopic_of`).

## Main results

* `Kontsevich.LinkInvariance.integral_eq_connectedSum_hump_of_isBirthDeathAt`: the birth rule.
* `Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic`: the invariance for all links.
-/

open scoped Manifold
open Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- **The birth rule.**  A birth of a pair of critical points on the component `i` of a link
changes the Kontsevich integral by the connected sum along that component with the integral of
the hump, adds two critical points to that component and none to the others. -/
theorem integral_eq_connectedSum_hump_of_isBirthDeathAt {F : ℝ → Link3 k} {e : ℝ} {i : Fin k}
    {s₀ ρ u v : ℝ} (S : Finset ℝ) (hF : IsSmoothFamily F) (hbd : IsBirthDeathAt F e i s₀)
    (hρ : 0 < ρ) (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    (hu : u ∈ Icc (e - ρ) (e + ρ)) (hv : v ∈ Icc (e - ρ) (e + ρ))
    (hub : (u - e) * birthSign F e i s₀ < 0) (hvb : 0 < (v - e) * birthSign F e i s₀) :
    integral (F u) = Completed.connectedSum i (integral hump) (integral (F v)) ∧
      numCritical (F u) i = numCritical (F v) i + 2 ∧
      ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j := by
  obtain ⟨Z⟩ := Invariance.nonempty_zigzagProfile
  have h := birth_factor_of Z
    (fun _ hF _ _ hab hM S hS => integral_eq_of_isMorse_family hF hab hM S hS) S hF hbd hρ hM hS
    hu hv hub hvb
  rwa [Z.series_eq_integral_hump, Z.series_eq_integral_hump, ite_self] at h

/-- The final Kontsevich integral takes the same value on isotopic links. -/
theorem finalIntegral_eq_of_isotopic {L L' : Link3 k} (h : L.IsotopicB L') :
    finalIntegral L = finalIntegral L' :=
  finalIntegral_eq_of_isotopic_of
    (fun _ hF _ _ hab hM S hS => integral_eq_of_isMorse_family hF hab hM S hS)
    (fun _ hF _ _ hab hM => numCritical_eq_of_isMorse_family hF hab hM)
    (fun _ _ _ _ _ _ _ S hF hbd hρ hM hS hu hv hub hvb =>
      integral_eq_connectedSum_hump_of_isBirthDeathAt S hF hbd hρ hM hS hu hv hub hvb)
    (fun _ _ hA hB hAB => exists_generic_isotopy hA hB hAB) h

end LinkInvariance

end Kontsevich

end
