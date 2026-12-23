/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, Value).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Straighten
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Order
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereValue
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Step
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Value

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.Value`,
whose other lemmas are used as they are.

## Main definitions and results

* `Reading.sphereValue`
* `Reading.sphereValue_eq`
* `Reading.sphereValue_invariant`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.Reading

namespace FloerLinks.LasagnaMachine.Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

section Ends

variable [DecidableEq ι]

end Ends

variable [LinearOrder ι] [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k}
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

end FloerLinks.LasagnaMachine.Reading

end
