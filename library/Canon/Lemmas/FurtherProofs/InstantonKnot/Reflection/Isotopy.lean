/-
An isotopy from complex conjugation to a map near a line of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Lift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The reflection in a line of the projective plane

Complex conjugation is isotopic to a diffeomorphism which is complex conjugation near one coordinate
line and the identity at some distance from it.  This is the reflection in the line.

## Main definition

* `FurtherProofs.InstantonKnot.Circuit.phase`: the phases of the isotopy.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.isSymmetry_isotopy`: symmetries of the odd bundle.
* `FurtherProofs.InstantonKnot.Circuit.isSymmetry_reflection`: the last one, near the line.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- The phases of an isotopy from complex conjugation, for `l = 0`, to the reflection, for
`l = 1`. -/
def phase (l s : ℝ) : Circle :=
  Circle.exp (Real.pi * (1 - l * Real.smoothTransition (10 * s - 1)))

theorem contDiff_phase : ContDiff ℝ ∞ fun q : ℝ × ℝ => (phase q.1 q.2 : ℂ) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      Real.pi * (1 - q.1 * Real.smoothTransition (10 * q.2 - 1)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_fst.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const))))
  simp only [phase, Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp

theorem phase_of_le (l : ℝ) {s : ℝ} (hs : s ≤ 1 / 10) : (phase l s : ℂ) = -1 := by
  rw [phase, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero, mul_one,
    Circle.coe_exp, Complex.exp_pi_mul_I]

theorem phase_one {s : ℝ} (hs : 1 / 5 ≤ s) : phase 1 s = 1 := by
  rw [phase, Real.smoothTransition.one_of_one_le (by linarith), mul_one, sub_self, mul_zero,
    Circle.exp_zero]

theorem phase_zero (s : ℝ) : (phase 0 s : ℂ) = -1 := by
  rw [phase, zero_mul, sub_zero, mul_one, Circle.coe_exp, Complex.exp_pi_mul_I]

variable {U : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : ProjectivePlane → Fin 3 → ℂ} (k : Fin 3)
  {n : ℕ} {T : MetricFrame (𝓡 4) ProjectivePlane n} {F : QuaternionBundle T}
  (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hs : ∀ p, ProjectsOnto (tautological p) (s p))
  (hi : F.IsSmooth fun x => U x (ofPair Complex.I 0))
  (hf : ∀ a, F.IsSmooth fun x => U x (ofPair 0 (conj (s x a))))
include hU hs hi hf

/-- **The isotopy from complex conjugation to the reflection.** -/
theorem isSymmetry_isotopy : F.IsSymmetry (fun l => planeEquiv k (phase l))
    (fun l => planeLift U s k (phase l)) univ :=
  isSymmetry_planeLift hU hs hi hf contDiff_phase (fun l =>
    ((continuous_snd.tendsto (l, (0 : ℝ))).eventually (eventually_lt_nhds (b := 1 / 10)
      (by norm_num))).mono fun q hq => phase_of_le q.1 hq.le) fun _ p hp => absurd (mem_univ p) hp

/-- **The reflection in a line**, with its lift to the odd bundle. -/
theorem isSymmetry_reflection {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    F.IsSymmetry (fun _ : Λ => planeEquiv k (phase 1)) (fun _ => planeLift U s k (phase 1))
      {p | share k p ≤ 1 / 5} :=
  isSymmetry_planeLift (u := fun _ : Λ => phase 1) hU hs hi hf
    (contDiff_phase.comp (contDiff_const.prodMk contDiff_snd))
    (fun l => ((continuous_snd.tendsto (l, (0 : ℝ))).eventually (eventually_lt_nhds (b := 1 / 10)
      (by norm_num))).mono fun _ hq => phase_of_le 1 hq.le)
      fun _ _ hp => phase_one (not_le.1 hp).le

end FurtherProofs.InstantonKnot.Circuit
