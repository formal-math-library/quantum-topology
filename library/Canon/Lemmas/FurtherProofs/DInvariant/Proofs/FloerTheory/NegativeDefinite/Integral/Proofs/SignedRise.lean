import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedWindow

/-!
# The inequality from signed windows of turns

Let the structures of a two-handle over each structure of the incoming end be numbered by
integers, with their restrictions to the outgoing end and their degrees, and let there be signed
windows of turns of every width for this numbering.  Then the two-handle raises the correction
terms over the integers, and over the field with two elements as well.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_of_signedWindows`: the two
  inequalities.
-/

open scoped Manifold ContDiff

open AlgebraicTopology HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- **The inequalities from signed windows.** -/
theorem raises_of_signedWindows {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hTM : HasIntegralTowers M) (hTN : HasIntegralTowers N)
    (hb : Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 1)
    (hwin : ∀ t : Manifold.VectorFieldClass (𝓡 3) M.carrier,
      ∃ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
        (∀ C : ℚ, {k | C ≤ R k}.Finite) ∧
        (∀ (s : SpinCStructure W.orientation) t' q,
          RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
          IsChernSquare W.orientation s q → ∃ k, t' = T k ∧ (q + 1) / 4 = R k) ∧
        ∀ deg, IsAbsoluteGrading deg → ∃ C, ∀ K, HasSignedTurnWindow deg t T R C K) :
    Raises integralCorrectionTerms W ∧ Raises modTwoCorrectionTerms W := by
  have h : ∀ (s : SpinCStructure W.orientation) t t' q,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
      IsChernSquare W.orientation s q → HasSignedOntoMaps M N t t'
        ((q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) / 4) :=
      fun s t t' q hin hout hq => by
    obtain ⟨T, R, hR, hall, hwin⟩ := hwin t
    obtain ⟨k, rfl, hk⟩ := hall s t' q hin hout hq
    rw [hb, Nat.cast_one, hk]
    exact hasSignedOntoMaps_of_windows hM hN hR hwin k
  exact ⟨raises_integral_of_hasSignedOntoMaps hM hN hTM hTN h,
    raises_modTwo_of_hasOntoMaps hM hN fun s t t' q hin hout hq =>
      (h s t t' q hin hout hq).hasOntoMaps hM hN⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
