/-
The Kontsevich integral among open diagrams is an isotopy invariant that sees the trefoil.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.KnotInvariant
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.SkeinStructure.LoopExpansion.MorsePosition

/-!
# Invariance and a value of `Kontsevich.openIntegral`

For Morse knots the Kontsevich integral among open diagrams depends only on the isotopy class,
and on the left trefoil it differs from the value on the hump, a trivial knot.

## Main results

* `Kontsevich.openIntegral_eq_of_isotopic`
* `Kontsevich.openIntegral_leftTrefoil_ne_hump`
* `Kontsevich.normalizedOpenIntegral_eq_toFramed`,
  `Kontsevich.normalizedOpenIntegral_eq_of_isotopic`,
  `Kontsevich.normalizedOpenIntegral_leftTrefoil_ne_hump`
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open Knot SkeinStructure.LoopExpansion

/-- Isotopic Morse knots have the same Kontsevich integral among open diagrams. -/
theorem openIntegral_eq_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') :
    openIntegral K = openIntegral K' := by
  rw [openIntegral, openIntegral, framedLinkIntegral_mk_of_isMorse hK,
    framedLinkIntegral_mk_of_isMorse hK', finalFramedIntegral_eq_of_isotopic hK hK' h 0]

/-- The Kontsevich integral among open diagrams separates the left trefoil from the hump, so it
is not constant on knots. -/
theorem openIntegral_leftTrefoil_ne_hump : openIntegral leftTrefoil ≠ openIntegral hump := by
  intro h
  have hG := symmetrizationInverse.injective h
  have h' : framedIntegral.toFramed (finalIntegral leftTrefoil) =
      framedIntegral.toFramed (finalIntegral hump) := by
    rw [← finalFramedIntegral_zero isMorse_leftTrefoil,
      ← finalFramedIntegral_zero Invariance.isMorse_hump,
      ← framedLinkIntegral_mk_of_isMorse isMorse_leftTrefoil,
      ← framedLinkIntegral_mk_of_isMorse Invariance.isMorse_hump]
    refine funext fun d => Subtype.ext (Jacobi.ofChordSpace_injective ℂ ?_)
    have hd := congrArg (GradedCompletion.component _ d) hG
    rw [Jacobi.component_ofCompletedChordSpace, Jacobi.component_ofCompletedChordSpace] at hd
    exact hd
  have h'' := congrArg (ChordDiagram.Space.Completed.toReduced ℂ 1) h'
  rw [framedIntegral.toReduced_toFramed, framedIntegral.toReduced_toFramed] at h''
  exact finalIntegral_leftTrefoil_ne_hump h''

/-- On a Morse knot the normalised integral among open diagrams is the preimage of the normalised
integral, lifted to chord diagrams modulo the four-term relations alone. -/
theorem normalizedOpenIntegral_eq_toFramed
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) :
    normalizedOpenIntegral K = symmetrizationInverse
      (Jacobi.ofCompletedChordSpace ℂ (framedIntegral.toFramed (normalizedIntegral K))) := by
  rw [normalizedOpenIntegral, normalizedIntegral_eq_integral_hump_mul,
    framedLinkIntegral_mk_of_isMorse hK, finalFramedIntegral_zero hK,
    finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump),
    framedIntegral.toFramed_mul, mul_comm]
  congr 3
  have hu : IsUnit (framedIntegral.toFramed (integral hump)) :=
    IsUnit.of_mul_eq_one (framedIntegral.toFramed (Ring.inverse (integral hump))) <| by
      rw [← framedIntegral.toFramed_mul, Ring.mul_inverse_cancel _ (isUnit_integral hump),
        framedIntegral.toFramed_one]
  obtain ⟨u, hu⟩ := hu
  rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- Isotopic Morse knots have the same normalised integral among open diagrams. -/
theorem normalizedOpenIntegral_eq_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') :
    normalizedOpenIntegral K = normalizedOpenIntegral K' := by
  rw [normalizedOpenIntegral, normalizedOpenIntegral, framedLinkIntegral_mk_of_isMorse hK,
    framedLinkIntegral_mk_of_isMorse hK', finalFramedIntegral_eq_of_isotopic hK hK' h 0]

/-- The normalised integral among open diagrams separates the left trefoil from the hump. -/
theorem normalizedOpenIntegral_leftTrefoil_ne_hump :
    normalizedOpenIntegral leftTrefoil ≠ normalizedOpenIntegral hump := by
  intro h
  refine openIntegral_leftTrefoil_ne_hump ?_
  rw [normalizedOpenIntegral_eq_toFramed isMorse_leftTrefoil,
    normalizedOpenIntegral_eq_toFramed Invariance.isMorse_hump] at h
  have hG := symmetrizationInverse.injective h
  have h' : framedIntegral.toFramed (normalizedIntegral leftTrefoil) =
      framedIntegral.toFramed (normalizedIntegral hump) := by
    refine funext fun d => Subtype.ext (Jacobi.ofChordSpace_injective ℂ ?_)
    have hd := congrArg (GradedCompletion.component _ d) hG
    rw [Jacobi.component_ofCompletedChordSpace, Jacobi.component_ofCompletedChordSpace] at hd
    exact hd
  rw [normalizedIntegral_eq_integral_hump_mul, normalizedIntegral_eq_integral_hump_mul,
    framedIntegral.toFramed_mul, framedIntegral.toFramed_mul] at h'
  have hu : IsUnit (framedIntegral.toFramed (integral hump)) :=
    IsUnit.of_mul_eq_one (framedIntegral.toFramed (Ring.inverse (integral hump))) <| by
      rw [← framedIntegral.toFramed_mul, Ring.mul_inverse_cancel _ (isUnit_integral hump),
        framedIntegral.toFramed_one]
  rw [openIntegral, openIntegral, framedLinkIntegral_mk_of_isMorse isMorse_leftTrefoil,
    framedLinkIntegral_mk_of_isMorse Invariance.isMorse_hump,
    finalFramedIntegral_zero isMorse_leftTrefoil,
    finalFramedIntegral_zero Invariance.isMorse_hump, hu.mul_right_inj.1 h']

end Kontsevich

end
