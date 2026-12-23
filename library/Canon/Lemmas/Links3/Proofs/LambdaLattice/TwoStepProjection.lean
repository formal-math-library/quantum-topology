import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.TwoStep
import Canon.Lemmas.Subfactor.TowerRotationExpectation
import Canon.Published2.JonesProjection.MultiStep

/-!
# The Jones projection of two steps

Some proofs use the word `e 2 * e 1 * e 3 * e 2` in the projections of a Jones tower. It is a
multiple of the official Jones projection of two steps.
-/

open Subfactor FarTopology.Subfactor
open Published2 (multiStepJonesProjection)

namespace Published3.Links.TwoStepProjection

universe u

variable {H : Type*} {B : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **The Jones projection of two steps.** In a Jones tower the word of the proofs is `tr (e 1)`
times the official Jones projection of `T 0 ⊆ T 2`. -/
theorem twoStepProj_agreement (hJ : IsJonesTower N M T e tr) :
    twoStepProj e = tr (e 1) • multiStepJonesProjection (jonesDelta N M : ℂ) e 0 2 := by
  have h : multiStepJonesProjection (jonesDelta N M : ℂ) e 0 2 =
      (jonesDelta N M : ℂ) ^ 2 • twoStepProj e := by
    simp [multiStepJonesProjection, twoStepProj, List.range_succ, mul_assoc]
  rw [h, smul_smul, mul_comm, jonesDelta_sq_mul_tr_e_one hJ, one_smul]

end Published3.Links.TwoStepProjection
