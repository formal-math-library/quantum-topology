/-
Admissible pairs of systems of circles.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Admissible pairs of systems

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.IsAdmissiblePair a b z`: two transverse
  attaching systems off `z` with non-singular intersection matrix.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- The matrix of the exchanged systems is singular when that of the systems is. -/
theorem det_intersectionMatrix_swap_ne_zero {a b : Fin g → Circle → S}
    (h : (intersectionMatrix a b).det ≠ 0) : (intersectionMatrix b a).det ≠ 0 := by
  have e : intersectionMatrix b a = -(intersectionMatrix a b).transpose := by
    ext i j
    simpa using algebraicIntersection_swap (a j) (b i)
  rw [e, Matrix.det_neg, Matrix.det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h

/-- Two systems of attaching circles off `z` that cross transversally with a non-singular matrix
of intersection numbers. -/
structure IsAdmissiblePair [RiemannSurface S] (a b : Fin g → Circle → S) (z : S) : Prop where
  /-- The first system attaches. -/
  lower : IsAttachingFamily a z
  /-- The second system attaches. -/
  upper : IsAttachingFamily b z
  /-- The systems cross transversally. -/
  transverse : IsTransversePair a b
  /-- The matrix is non-singular. -/
  det_ne_zero : (intersectionMatrix a b).det ≠ 0

/-- The exchanged pair is admissible. -/
theorem IsAdmissiblePair.symm [RiemannSurface S] {a b : Fin g → Circle → S} {z : S}
    (h : IsAdmissiblePair a b z) : IsAdmissiblePair b a z where
  lower := h.upper
  upper := h.lower
  transverse i j s t e := by
    rw [Reflection.crossingSign_swap]
    simpa using h.transverse j i t s e.symm
  det_ne_zero := det_intersectionMatrix_swap_ne_zero h.det_ne_zero

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
