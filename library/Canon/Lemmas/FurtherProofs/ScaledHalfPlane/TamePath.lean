/-
Ends given by tame paths of frames, and the frames of conormal planes along a chord.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.NormalForm
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndIndex

/-!
# Tame paths of frames

The end of a linearised equation at a chord is given by frames whose complex structures are tamed by
one symplectic form and which carry the real vectors, at the beginning and at the end, to transverse
Lagrangian subspaces.

## Main definitions

* `ScaledHalfPlane.IsTamePath E`: such paths of frames of `ℂ^d` with its standard form.
* `ScaledHalfPlane.conormalFrame`: the frames that occur at the chords of conormals.
-/

open Set
open scoped ContDiff
open FloerAnalysis (CR.realSubspace Continuation.standardForm)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ}

/-- A smooth path of frames `E θ`, `0 ≤ θ ≤ π`, whose complex structures `E i E⁻¹` are tamed by the
standard form, and which carries the real vectors at its two ends to transverse Lagrangian
subspaces. -/
structure IsTamePath (E : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ E (Icc 0 Real.pi)
  tame : ∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
    0 < Continuation.standardForm d (E θ v) (E θ (Complex.I • v))
  lagrangian : ∀ a ∈ CR.realSubspace d, ∀ b ∈ CR.realSubspace d,
    Continuation.standardForm d (E 0 a) (E 0 b) = 0 ∧
      Continuation.standardForm d (E Real.pi a) (E Real.pi b) = 0
  transverse : ∀ a ∈ CR.realSubspace d, ∀ b ∈ CR.realSubspace d, E 0 a = E Real.pi b → a = 0

/-- The vector `⟨t, a⟩ t - (σ + i) (a - m ⟨t, a⟩ t)`.  These are frames, with `a` as the variable, of
Lagrangian subspaces; a unit vector `t` gives the tangent space of a conormal, moved by the shear with
the factor `σ`, and `t = 0` that of a fibre. -/
def conormalFrame (σ m : ℝ) (t a : Fin d → ℝ) (i : Fin d) : ℂ :=
  (∑ j, t j * a j) * t i - (σ + Complex.I) * (a i - m * (∑ j, t j * a j) * t i)

end ScaledHalfPlane

end
