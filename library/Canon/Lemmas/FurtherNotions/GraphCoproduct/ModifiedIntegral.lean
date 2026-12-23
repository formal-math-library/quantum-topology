import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.RationalReduction
import Canon.Lemmas.FurtherNotions.ModifiedIntegral

/-!
# The coproduct of the modified integral

Splitting the chords of a diagram into two sets in all ways sends the modified framed Kontsevich
integral of a link to its tensor square (Le, Murakami and Ohtsuki, Theorem 1.2).

## Main results

* `FurtherNotions.GraphCoproduct.isComulSquare_finalFramedIntegral`: the final framed integral.
* `FurtherNotions.GraphCoproduct.isComulSquare_modifiedIntegral`: the modified integral.
-/

open scoped Manifold
open Kontsevich StrandChord ChordDiagram.Space.Completed

noncomputable section

namespace FurtherNotions.GraphCoproduct

variable {k : ℕ}

/-- The final framed integral of a Morse link has coproduct equal to its square. -/
theorem isComulSquare_finalFramedIntegral
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.IsMorse) (w : Fin k → ℤ) :
    IsComulSquare (finalFramedIntegral L w) := by
  obtain ⟨Φ, hΦ, hsq, heven⟩ := exists_isAssociator_even_complex
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0 := by
    have h := heven 1
    rw [pow_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents
    (⟨L, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
  have h := D.comul_normalizedCombinatorialIntegral hΦ.component_zero h1 hsq
  rw [hD.normalized_eq_framedLinkIntegral hΦ h1 hsq] at h
  have e : framedLinkIntegral (⟨L, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) =
      finalFramedIntegral L w :=
    finalFramedIntegral_eq_of_isotopic_of_isMorse
      (framedLinkIntegral.morsePosition _).2.2 hL (framedLinkIntegral.morsePosition _).2.1.symm w
  rwa [e] at h

/-- The element `ν` has coproduct equal to its square: it is the final integral of the hump. -/
theorem isComulSquare_nu : IsComulSquare LMO.modifiedIntegral.nu := by
  have h : LMO.modifiedIntegral.nu = finalFramedIntegral hump 0 := by
    rw [finalFramedIntegral, show List.finRange 1 = [0] from rfl, List.foldr_cons, List.foldr_nil,
      finalIntegral.numMaxima_hump, ← ChordDiagram.Space.Completed.mul_eq_connectedSum,
      LMO.modifiedIntegral.nu, pow_two, mul_assoc,
      Ring.inverse_mul_cancel _ isUnit_framedIntegral_hump, mul_one]
  exact h ▸ isComulSquare_finalFramedIntegral Invariance.isMorse_hump 0

/-- **The modified integral** of a framed link has coproduct equal to its square. -/
theorem isComulSquare_modifiedIntegral
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    IsComulSquare (LMO.modifiedIntegral L) := by
  obtain ⟨D, hD, hm⟩ := L.toLink.exists_isotopic_isMorse
  rw [FurtherNotions.ModifiedIntegral.eq_foldr hD hm]
  induction List.finRange k with
  | nil => exact isComulSquare_finalFramedIntegral hm L.framing
  | cons i l ih => exact isComulSquare_nu.connectedSum ih i

end FurtherNotions.GraphCoproduct

end
