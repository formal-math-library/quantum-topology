/-
Invariance of the final framed Kontsevich integral of framed links.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Kontsevich.MorseExtension

/-!
# The final framed Kontsevich integral of isotopic framed Morse links

The lift of series of unframed chord diagrams to series of chord diagrams respects connected
sums along a circle (`Canon.Lemmas.Kontsevich.FramedLift`). The final framed integral of a link
with framing numbers `w` is therefore the lift of the final Kontsevich integral of the link,
with `exp (w i Θ / 2)` joined to the `i`-th circle, and the invariance of the final integral of
Morse links gives that of the final framed integral, for fixed framing numbers.

## Main results

* `Kontsevich.finalFramedIntegral_eq_foldr_toFramed`: the final framed integral in terms of the
  lift of the final integral, both formed on the link as it is given.
* `Kontsevich.finalFramedIntegral_eq_of_isotopic_of_isMorse`: isotopic Morse links with the same
  framing numbers have the same final framed integral.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

variable {n : ℕ}

/-- For a link with framing numbers `w` the final framed integral is the lift of the quotient of
the Kontsevich integral by the powers of the integral of the hump, with `exp (w i Θ / 2)` joined
to the `i`-th circle, all formed on the link as it is given. -/
theorem finalFramedIntegral_eq_foldr_toFramed
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    finalFramedIntegral L w
      = (List.finRange n).foldr
          (fun i y => Space.Completed.connectedSum i (framedIntegral.expTheta ((w i : ℂ) / 2)) y)
          (framedIntegral.toFramed (finalIntegral.ofMorse L)) := by
  have e1 : finalFramedIntegral L w
      = (List.finRange n).foldr
          (fun i y => Space.Completed.connectedSum i
            (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i) y)
          ((List.finRange n).foldr
            (fun i y =>
              Space.Completed.connectedSum i (framedIntegral.expTheta ((w i : ℂ) / 2)) y)
            (framedIntegral.toFramed (integral L))) := rfl
  have e2 : finalIntegral.ofMorse L
      = (List.finRange n).foldr
          (fun i y =>
            Completed.connectedSum i (Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i) y)
          (integral L) := rfl
  have hpow : ∀ i : Fin n,
      framedIntegral.toFramed (Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i)
        = Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i :=
    fun i => by
      rw [framedIntegral.toFramed_pow, framedIntegral.toFramed_ringInverse (isUnit_integral hump),
        framedIntegral_hump_zero_eq_toFramed]
  rw [e1, e2, framedIntegral.toFramed_foldr_connectedSum]
  simp only [hpow]
  rw [← Space.Completed.foldr_connectedSum_mul, ← Space.Completed.foldr_connectedSum_mul]
  congr 1
  funext i y
  rw [mul_comm]

/-- Isotopic Morse links with the same framing numbers have the same final framed Kontsevich
integral. -/
theorem finalFramedIntegral_eq_of_isotopic_of_isMorse
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) (hL' : L'.IsMorse) (h : L.IsotopicB L') (w : Fin n → ℤ) :
    finalFramedIntegral L w = finalFramedIntegral L' w := by
  rw [finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed,
    ← finalIntegral_of_isMorse hL, ← finalIntegral_of_isMorse hL',
    LinkInvariance.finalIntegral_eq_of_isotopic h]

end Kontsevich

end
