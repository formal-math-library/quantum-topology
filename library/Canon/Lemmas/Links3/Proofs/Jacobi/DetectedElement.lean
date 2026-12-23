import Canon.Lemmas.Jacobi.VogelElement
import Canon.Lemmas.LieSuper.Ladder.BasicSimple
import Canon.Lemmas.LieSuper.Ladder.DTwoOneWitness
import Canon.Published3.Jacobi.VogelOmega
import Canon.Published3.LieSuper.DTwoOneDetection

/-!
# Two elements of Vogel's algebra

The proofs use an element `W` of degree three of Vogel's algebra `Λ` and a product `vogelU` of five
polynomials in elements of `Λ`.  The first is Vogel's element `ω`, and the second is an element that
only the Lie superalgebras `D(2,1;α)` detect.

## Main results

* `Published3.Links.DetectedElement.W_eq_vogelOmega`.
* `Published3.Links.DetectedElement.isDetectedOnlyByDTwoOne_vogelU`.
-/

open Jacobi LieSuperalgebraB

namespace Published3.Links.DetectedElement

/-- The element `W` is Vogel's element `ω`. -/
theorem W_eq_vogelOmega : Lambda.W = Published3.Jacobi.vogelOmega :=
  congrArg (fun x => (2 / 3 : ℚ) • (x - Lambda.X 3)) (nsmul_eq_mul 4 (Lambda.T ^ 3)).symm

universe u

/-- Among the basic simple Lie superalgebras only those of the family `D(2,1;α)` detect the element
`vogelU`. -/
theorem isDetectedOnlyByDTwoOne_vogelU (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra ℚ K] : LieSuper.IsDetectedOnlyByDTwoOne K Lambda.vogelU := by
  refine ⟨fun L _ _ g B hg hB hD => hg.vogelCharacter_vogelU (not_exists.2 hD) hB, ?_⟩
  obtain ⟨L, _, _, g, B, α, hg, hB, hD, hne⟩ :=
    exists_isDTwoOneAlpha_vogelCharacter_vogelU_ne_zero.{u, u} (K := K)
  exact ⟨L, _, _, g, B, α, hg, hD, hB, hne⟩

end Published3.Links.DetectedElement
