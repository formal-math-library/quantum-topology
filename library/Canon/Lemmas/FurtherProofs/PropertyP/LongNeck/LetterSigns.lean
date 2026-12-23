/-
The signs of the solutions on one piece of a net.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetPiece

/-!
# Signs of letters

The solutions on a half of a twisted space which have the same limits at all ends are near each
other, and their relative signs are products of given signs.  The sums of such signs are determined
by the relative signs, up to a common sign.

## Main definition

* `FurtherProofs.PropertyP.NetPiece.HasSigns`: the signs of the solutions.

## Main result

* `FurtherProofs.PropertyP.abs_sum_eq_of_mul_eq`: sums of signs.
-/

open scoped Quaternion Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Sums of signs** are determined by the relative signs, up to a common sign. -/
theorem abs_sum_eq_of_mul_eq {Z : Type*} {t : Finset Z} {ε η : Z → ℤ}
    (hε : ∀ v ∈ t, ε v = 1 ∨ ε v = -1) (hη : ∀ v ∈ t, η v = 1 ∨ η v = -1)
    (h : ∀ v ∈ t, ∀ v' ∈ t, ε v * ε v' = η v * η v') : |∑ v ∈ t, ε v| = |∑ v ∈ t, η v| := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  · have h1 : ∑ v ∈ t, ε v = ε v₀ * η v₀ * ∑ v ∈ t, η v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have h2 := h v hv v₀ hv₀
      rcases hε v₀ hv₀ with h3 | h3 <;> rcases hη v₀ hv₀ with h4 | h4 <;>
        simp only [h3, h4] at h2 ⊢ <;> linarith
    have h5 : |ε v₀ * η v₀| = 1 := by
      rcases hε v₀ hv₀ with h3 | h3 <;> rcases hη v₀ hv₀ with h4 | h4 <;> simp [h3, h4]
    rw [h1, abs_mul, h5, one_mul]

variable {ϑ N E K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [Fintype ϑ]

/-- **The signs of the solutions**: solutions with the same limits are near each other, and the
relative sign of the linearised problems with insertions is the product of their signs `ε`. -/
structure NetPiece.HasSigns (p : NetPiece ϑ N E K) (ε : p.solutions → ℤ) : Prop where
  eq_one_or (v : p.solutions) : ε v = 1 ∨ ε v = -1
  limit_eq {v v' : p.solutions} : p.point v = p.point v' → p.limit v = p.limit v'
  gauge_eq {v v' : p.solutions} : p.point v = p.point v' → p.gauge v = p.gauge v'
  isNear {v v' : p.solutions} : p.point v = p.point v' →
    IsNear p.half.toPiece.frame (p.value v).1 (p.value v').1
  relSign_eq {v v' : p.solutions} {D D' : TwistedJets (twistForm pairTwist) imaginaryForms
      p.half.toPiece.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume p.half.toPiece.frame)}
    {l l' : TwistedJets (twistForm pairTwist) imaginaryForms p.half.toPiece.isLocalFrameOn →L[ℝ]
      Fin p.places.length → ℍ[ℝ] × ℂ} : p.point v = p.point v' →
    IsInsertionLinearization p.perturbation p.insertions (p.value v).1 (p.value v).2 D l →
    IsInsertionLinearization p.perturbation p.insertions (p.value v').1 (p.value v').2 D' l' →
      relSign (border D l (p.insertions.derivPoints pairTwist (p.value v).1 (p.value v).2))
        (border D' l' (p.insertions.derivPoints pairTwist (p.value v').1 (p.value v').2)) =
          ε v * ε v'

end FurtherProofs.PropertyP
