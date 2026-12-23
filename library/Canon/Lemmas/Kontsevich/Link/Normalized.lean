/-
The final and the normalised Kontsevich integral of links, Morse or not.
-/
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Kontsevich.RationalReduction

/-!
# The final and the normalised Kontsevich integral of links

The final Kontsevich integral takes the same value on isotopic links
(`Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic`). This file draws the consequences
for links that need not be Morse links, and for the normalised integral.

* `Kontsevich.LinkInvariance.two_le_numCritical`: the height has at least two critical points on
  every component of a Morse link.
* `Kontsevich.LinkInvariance.normalizedIntegral_ofMorse_eq`: on a Morse link the normalised
  quotient is the final quotient with the integral of the hump joined to every circle.
* `Kontsevich.LinkInvariance.normalizedIntegral_ofMorse_eq_of_isotopic`,
  `Kontsevich.LinkInvariance.normalizedIntegral_eq_of_isotopic`: the normalised integral is an
  isotopy invariant of links.
* `Kontsevich.LinkInvariance.finalIntegral_eq_ofMorse`,
  `Kontsevich.LinkInvariance.normalizedIntegral_eq_ofMorse`: the value of each of the two
  integrals on a link is the quotient formed on any Morse link isotopic to it.
* `Kontsevich.LinkInvariance.normalizedIntegral_eq_foldr_finalIntegral`: for every link the
  normalised integral is the final integral with the integral of the hump joined to every
  circle.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open ChordDiagram

variable {k : ℕ}

/-- On a Morse link the height has at least two critical points on every component: as many
minima as maxima, and at least one maximum. -/
theorem two_le_numCritical {L : Link3 k} (hL : L.IsMorse) (i : Fin k) : 2 ≤ numCritical L i := by
  have h := L.encard_critical_coord_eq_two_mul i 2 (hL i)
  have hfin : {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.Finite :=
    L.finite_setOf_isLocalMax_coord i 2 (hL i)
  obtain ⟨t, ht⟩ := L.exists_isLocalMax_coord i 2
  have hpos : 0 < {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.ncard :=
    (Set.ncard_pos hfin).2 ⟨L i t, t, rfl, ht⟩
  have h' : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (L.height i) s = 0}.encard =
      2 * {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.encard := h
  have e : numCritical L i = 2 * {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.ncard := by
    unfold numCritical
    rw [Set.ncard, Set.ncard, h', ENat.toNat_mul]
    rfl
  omega

/-- On a Morse link the quotient of the Kontsevich integral by the powers `c / 2 - 1` of the
integral of the hump is the quotient by the powers `c / 2` with the integral of the hump joined
to every circle. -/
theorem normalizedIntegral_ofMorse_eq {L : Link3 k} (hL : L.IsMorse) :
    normalizedIntegral.ofMorse L = (List.finRange k).foldr
      (fun i x => Completed.connectedSum i (integral hump) x) (finalIntegral.ofMorse L) := by
  unfold normalizedIntegral.ofMorse finalIntegral.ofMorse
  rw [← Completed.foldr_connectedSum_mul]
  have h : ∀ i : Fin k, Ring.inverse (integral hump) ^ (finalIntegral.numMaxima L i - 1) =
      integral hump * Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i := fun i => by
    have h2 := two_le_numCritical hL i
    obtain ⟨m, hm⟩ : ∃ m, finalIntegral.numMaxima L i = m + 1 :=
      ⟨finalIntegral.numMaxima L i - 1, by unfold finalIntegral.numMaxima; omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ, ← mul_assoc, mul_comm (integral hump), mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_integral hump), mul_one]
  simp only [h]

/-- The quotient of the Kontsevich integral by the powers `c / 2 - 1` of the integral of the
hump takes the same value on isotopic Morse links. -/
theorem normalizedIntegral_ofMorse_eq_of_isotopic {L L' : Link3 k} (hL : L.IsMorse)
    (hL' : L'.IsMorse) (h : L.IsotopicB L') :
    normalizedIntegral.ofMorse L = normalizedIntegral.ofMorse L' := by
  rw [normalizedIntegral_ofMorse_eq hL, normalizedIntegral_ofMorse_eq hL',
    ← finalIntegral_of_isMorse hL, ← finalIntegral_of_isMorse hL', finalIntegral_eq_of_isotopic h]

/-- The normalised Kontsevich integral takes the same value on isotopic links. -/
theorem normalizedIntegral_eq_of_isotopic {L L' : Link3 k} (h : L.IsotopicB L') :
    normalizedIntegral L = normalizedIntegral L' :=
  finalIntegral.extend_eq_of_isotopic
    (fun _ _ h₁ h₂ h₁₂ => normalizedIntegral_ofMorse_eq_of_isotopic h₁ h₂ h₁₂) h

/-- The final Kontsevich integral of a link, Morse or not, is the quotient of the Kontsevich
integral by the powers of the integral of the hump formed on any Morse link isotopic to it. -/
theorem finalIntegral_eq_ofMorse {L L' : Link3 k} (h : L.IsotopicB L') (hL' : L'.IsMorse) :
    finalIntegral L = finalIntegral.ofMorse L' := by
  rw [finalIntegral_eq_of_isotopic h, finalIntegral_of_isMorse hL']

/-- The normalised Kontsevich integral of a link, Morse or not, is the quotient of the Kontsevich
integral by the powers of the integral of the hump formed on any Morse link isotopic to it. -/
theorem normalizedIntegral_eq_ofMorse {L L' : Link3 k} (h : L.IsotopicB L') (hL' : L'.IsMorse) :
    normalizedIntegral L = normalizedIntegral.ofMorse L' := by
  rw [normalizedIntegral_eq_of_isotopic h, normalizedIntegral_of_isMorse hL']

/-- For every link, Morse or not, the normalised Kontsevich integral is the final Kontsevich
integral with the integral of the hump joined to every circle. -/
theorem normalizedIntegral_eq_foldr_finalIntegral (L : Link3 k) :
    normalizedIntegral L = (List.finRange k).foldr
      (fun i x => Completed.connectedSum i (integral hump) x) (finalIntegral L) := by
  obtain ⟨L', h, hL'⟩ := L.exists_isotopic_isMorse
  rw [normalizedIntegral_eq_ofMorse h hL', finalIntegral_eq_ofMorse h hL',
    normalizedIntegral_ofMorse_eq hL']

end LinkInvariance

end Kontsevich

end
