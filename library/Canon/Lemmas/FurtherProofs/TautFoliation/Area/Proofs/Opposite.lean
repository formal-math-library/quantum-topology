/-
Positive three-forms and weights for the opposite orientation.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.CollarForm

/-!
# The opposite orientation

A three-form is positive for the opposite orientation when its negative is positive, and a function
is a weight for every multiple of a one-form for which it is one.

## Main results

* `FurtherProofs.TautFoliation.isNonnegAt_neg_one_smul_iff`, `isPositiveAt_neg_one_smul_iff`
* `FurtherProofs.TautFoliation.IsWeight.const_smul`
-/

noncomputable section

open Filter Module Topology
open Canon (ClosedOrientedManifold LinearZeroFlow)
open GaugeAnalysis.ContactExistence (Space3 IsNonnegAt IsPositiveAt exists_positive_basis apply_frame_eq
  isNonnegAt_iff isPositiveAt_iff frame)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

section Sign

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} {x : M}

/-- The values of a three-form on frames of opposite orientations have opposite signs. -/
theorem exists_frame_eq_mul (o : Manifold.Orientation (𝓡 3) M)
    (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) (x : M) :
    ∃ b b' : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x ∧ b'.orientation = (-o).toFun x ∧
        ∃ c < 0, Ω x (frame b) = c * Ω x (frame b') := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  obtain ⟨b', hb'⟩ := exists_positive_basis (-o) x
  refine ⟨b, b', hb, hb', b'.det b, (b'.isUnit_det b).ne_zero.lt_or_gt.resolve_right fun h => ?_,
    apply_frame_eq Ω b b'⟩
  have h1 := (b'.orientation_eq_iff_det_pos b).2 h
  rw [hb, hb'] at h1
  exact Module.Ray.ne_neg_self (o.toFun x) h1.symm

/-- A three-form is non-negative for the opposite orientation when its negative is non-negative. -/
theorem isNonnegAt_neg_one_smul_iff : IsNonnegAt o ((-1 : ℝ) • Ω) x ↔ IsNonnegAt (-o) Ω x := by
  obtain ⟨b, b', hb, hb', c, hc, h⟩ := exists_frame_eq_mul o Ω x
  rw [isNonnegAt_iff _ hb, isNonnegAt_iff _ hb']
  change 0 ≤ (-1 : ℝ) * Ω x (frame b) ↔ _
  rw [h]
  constructor <;> intro h1 <;> nlinarith

/-- A three-form is positive for the opposite orientation when its negative is positive. -/
theorem isPositiveAt_neg_one_smul_iff :
    IsPositiveAt o ((-1 : ℝ) • Ω) x ↔ IsPositiveAt (-o) Ω x := by
  obtain ⟨b, b', hb, hb', c, hc, h⟩ := exists_frame_eq_mul o Ω x
  rw [isPositiveAt_iff _ hb, isPositiveAt_iff _ hb']
  change 0 < (-1 : ℝ) * Ω x (frame b) ↔ _
  rw [h]
  constructor <;> intro h1 <;> nlinarith

end Sign

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g : M.carrier → ℝ}

/-- A weight for a one-form is one for its multiples. -/
theorem IsWeight.const_smul (h : IsWeight H l g) (c : ℝ) : IsWeight H (c • l) g where
  contMDiff := h.contMDiff
  isSmoothForm := h.isSmoothForm.const_smul c
  low := h.low
  high := h.high
  eq_zero_one p hp := (h.eq_zero_one p hp).mono fun x hx => by rw [Pi.smul_apply, hx, smul_zero]
  eq_zero_two p hp := (h.eq_zero_two p hp).mono fun x hx => by rw [Pi.smul_apply, hx, smul_zero]
  unstable p hp x hx hg v := by
    rw [Manifold.extDeriv_smul]
    exact mul_eq_zero_of_right c (h.unstable p hp x hx hg v)
  stable p hp x hx hg v := by
    rw [Manifold.extDeriv_smul]
    exact mul_eq_zero_of_right c (h.stable p hp x hx hg v)

end FurtherProofs.TautFoliation

end
