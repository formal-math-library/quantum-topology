/-
The two inverses of the branched covering over a strip.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.PlaneMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice

/-!
# The sheets of the branched covering

Over the strip of the points with imaginary part between `-1` and `1` the branched covering of the
plane has two inverses, with values in the two half planes.

## Main definition

* `FurtherProofs.Orbifold.Join.sheet b`: the inverses.

## Main results

* `FurtherProofs.Orbifold.Join.analyticAt_sheet`,
  `FurtherProofs.Orbifold.Join.deriv_sheet_ne_zero`: they are holomorphic and not branched.
* `FurtherProofs.Orbifold.Join.exists_sheet_eq`: they cover the unit circle up to two points.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold unfold unfold_ne_zero fold_unfold fold_neg_inv re_unfold_pos
  contDiffAt_unfold norm_unfold_eq_one_iff one_lt_norm_unfold_iff)

/-- The inverse of the covering with values in the left half plane for `true`, in the right one for
`false`. -/
def sheet (b : Bool) (z : ℂ) : ℂ := bif b then -(unfold z)⁻¹ else unfold z

variable {b : Bool} {z : ℂ}

theorem sheet_ne_zero : sheet b z ≠ 0 := by
  cases b
  · exact unfold_ne_zero z
  · exact neg_ne_zero.2 (inv_ne_zero (unfold_ne_zero z))

theorem fold_sheet : fold (sheet b z) = z := by
  cases b
  · exact fold_unfold z
  · exact (fold_neg_inv _).trans (fold_unfold z)

/-- The sheets lie in different half planes. -/
theorem re_sheet (hz : |z.im| < 1) : bif b then (sheet b z).re < 0 else 0 < (sheet b z).re := by
  have h1 := re_unfold_pos hz
  cases b
  · exact h1
  · show (-(unfold z)⁻¹).re < 0
    rw [Complex.neg_re, Complex.inv_re, neg_neg_iff_pos]
    exact div_pos h1 (Complex.normSq_pos.2 (unfold_ne_zero z))

theorem sheet_eq_sheet_iff {b' : Bool} {z' : ℂ} (hz : |z.im| < 1) (hz' : |z'.im| < 1) :
    sheet b z = sheet b' z' ↔ b = b' ∧ z = z' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · have h1 := re_sheet (b := b) hz
    have h2 := re_sheet (b := b') hz'
    rw [h] at h1
    cases b <;> cases b' <;> first | rfl | exact absurd h1 (lt_asymm h2)
  · rw [← fold_sheet (b := b) (z := z), h, fold_sheet]

theorem norm_sheet_eq_one_iff (hz : |z.im| < 1) : ‖sheet b z‖ = 1 ↔ z.re = 0 := by
  rw [← norm_unfold_eq_one_iff hz]
  cases b
  · exact Iff.rfl
  · show ‖-(unfold z)⁻¹‖ = 1 ↔ _
    rw [norm_neg, norm_inv, inv_eq_one]

theorem one_lt_norm_sheet_iff (hz : |z.im| < 1) :
    1 < ‖sheet b z‖ ↔ bif b then z.re < 0 else 0 < z.re := by
  cases b
  · exact one_lt_norm_unfold_iff hz
  · show 1 < ‖-(unfold z)⁻¹‖ ↔ z.re < 0
    have h1 : 0 < ‖unfold z‖ := norm_pos_iff.2 (unfold_ne_zero z)
    rw [norm_neg, norm_inv, one_lt_inv₀ h1]
    have h2 := one_lt_norm_unfold_iff hz
    have h3 := norm_unfold_eq_one_iff hz
    refine ⟨fun h => by_contra fun h4 => ?_, fun h => by_contra fun h4 => ?_⟩ <;>
      rcases (not_lt.1 h4).eq_or_lt with h5 | h5
    exacts [h.ne (h3.2 h5.symm), h.not_gt (h2.2 h5), h.ne (h3.1 h5.symm), h.not_gt (h2.1 h5)]

/-- The sheets are holomorphic and not branched. -/
private theorem hasDerivAt_sheet (hz : |z.im| < 1) : ∃ c ≠ 0, HasDerivAt (sheet b) c z := by
  have h0 := unfold_ne_zero z
  have h1 : HasDerivAt fold ((1 - -(unfold z ^ 2)⁻¹) / 2) (unfold z) :=
    ((hasDerivAt_id _).sub (hasDerivAt_inv h0)).div_const 2
  have h2 : (1 - -(unfold z ^ 2)⁻¹) / 2 ≠ 0 := by
    rw [sub_neg_eq_add]
    refine div_ne_zero (fun h3 => ?_) two_ne_zero
    have h4 : (unfold z - Complex.I) * (unfold z + Complex.I) = 0 := by
      field_simp at h3
      linear_combination h3 - Complex.I_sq
    have h5 := re_unfold_pos hz
    rcases mul_eq_zero.1 h4 with h4 | h4
    · rw [sub_eq_zero.1 h4] at h5
      exact lt_irrefl _ h5
    · rw [eq_neg_of_add_eq_zero_left h4] at h5
      simp at h5
  have h3 := h1.of_local_left_inverse (contDiffAt_unfold hz).continuousAt h2
    (.of_forall fold_unfold)
  cases b
  · exact ⟨_, inv_ne_zero h2, h3⟩
  · exact ⟨_, neg_ne_zero.2 (div_ne_zero (neg_ne_zero.2 (inv_ne_zero h2)) (pow_ne_zero 2 h0)),
      (h3.inv h0).neg⟩

theorem analyticAt_sheet (hz : |z.im| < 1) : AnalyticAt ℂ (sheet b) z := by
  have h1 : IsOpen {z : ℂ | |z.im| < 1} := isOpen_lt Complex.continuous_im.abs continuous_const
  exact DifferentiableOn.analyticAt (s := {z : ℂ | |z.im| < 1}) (fun w hw =>
    let ⟨_, _, h⟩ := hasDerivAt_sheet (b := b) hw
    h.differentiableAt.differentiableWithinAt) (h1.mem_nhds hz)

theorem deriv_sheet_ne_zero (hz : |z.im| < 1) : deriv (sheet b) z ≠ 0 := by
  obtain ⟨c, hc, h⟩ := hasDerivAt_sheet (b := b) hz
  rwa [h.deriv]

/-- The sheets cover the unit circle up to two points. -/
theorem exists_sheet_eq {w : ℂ} (hw : ‖w‖ = 1) (h : w.re ≠ 0) :
    ∃ (b : Bool) (t : ℝ), |t| < 1 ∧ sheet b ⟨0, t⟩ = w := by
  obtain ⟨p | p, t, ht, h1⟩ := InstantonKnot.Join.exists_sheet_eq () hw h
  · exact ⟨true, t, ht, congrArg Prod.snd h1⟩
  · exact ⟨false, t, ht, congrArg Prod.snd h1⟩

end FurtherProofs.Orbifold.Join
