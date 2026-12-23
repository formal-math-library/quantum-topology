/-
The lasagna machine over a commutative ring: value (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Order
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.SphereValue

/-!
# Over a commutative ring: value

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `Reading.sphereValue`: **The value of a reading at a parameter.**
* `Reading.sphereValue_invariant`: **The value is constant along paths of parameters.**
* `Reading.sphereValue_eq`: any two parameters have one value.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.Reading

namespace KhovanovStudies.RingMachine.Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

variable [LinearOrder ι] [FiniteDimensional ℝ P] {k : Type} [CommRing k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ}

/-- **The value of a reading at a parameter.** -/
def sphereValue (p : P) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => B.space (mirrorRound (L i)) (d i)) (B.space (mirrorRound T) m) :=
  CappedSystem.SphereEnds.sphereValue Ψ.ends B Bp p (orderRank (ι := ι)) e

/-- **The value is constant along paths of parameters.** -/
theorem sphereValue_invariant {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) (e : ∑ i, d i = m) :
    Reading.sphereValue Ψ B Bp (c 1) e = Reading.sphereValue Ψ B Bp (c 0) e :=
  CappedSystem.SphereEnds.sphereValue_invariant Ψ.ends B Bp hc hrest orderRank_injective e

/-- Any two parameters have one value. -/
theorem sphereValue_eq (p p' : P) (e : ∑ i, d i = m) :
    Reading.sphereValue Ψ B Bp p e = Reading.sphereValue Ψ B Bp p' e := by
  have h := Reading.sphereValue_invariant Ψ B Bp (c := fun u => p + restProfile u • (p' - p))
    (contDiff_const.add (contDiff_restProfile.smul contDiff_const))
    ⟨1 / 8, by norm_num, fun u hu => ?_, fun u hu => ?_⟩ e
  · simpa [restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)] using h.symm
  · simp [restProfile_of_le hu.le, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  · rw [restProfile_of_ge (show (7 / 8 : ℝ) ≤ u by linarith),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

end KhovanovStudies.RingMachine.Reading

end
