/-
Cut-offs at several places of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutTwice

/-!
# Cut-offs at several places of a neck

A section over an orbifold with a long neck is compared with sections over its halves at several
places of the neck.  The cut-offs at these places are translates of one function.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isSharedCutoff_edge`: it lives on the neck and on the left
  half.
* `FurtherProofs.Orbifold.MetricFrame.IsNeckTime.isSharedCutoff`: a function of the time as a
  cut-off on one orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.InstantonKnot (edge edge_eq_zero abs_edge_le contDiff_edge abs_deriv_edge_le
  neckSlope abs_deriv_neckLeft_le neckLeft_mul_edge)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

variable {a t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ}
  {s' : R → ℝ} {r D : ℝ}

/-- **The cut-off at a place of the neck.** -/
theorem LongNeck.isSharedCutoff_edge (X : LongNeck T' s T'' s' T r) (ha : a < 15 / 16) :
    T'.IsSharedCutoff T X.left (8 * neckSlope / r) (fun x => edge a (s x / r - 1))
      fun y => edge a (X.time y / r) :=
  X.isNeckHalf_left.isSharedCutoff X.isNeckTime_left X.isNeckTime X.pos (contDiff_edge a)
    (abs_edge_le a) (q := a + 1 / 16) (by linarith) (fun _ => edge_eq_zero) (abs_deriv_edge_le a)

/-- **A function of the time** as a cut-off on one orbifold. -/
theorem MetricFrame.IsNeckTime.isSharedCutoff (hs : T'.IsNeckTime s) (hr : 0 < r) {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1) (hD : ∀ t, |deriv p t| ≤ D) :
    T'.IsSharedCutoff T' (.refl L) (D / r) (fun x => p (s x / r - 1)) fun x => p (s x / r - 1) :=
  .self (hp.comp_contMDiff (((contDiff_id.div_const r).sub contDiff_const).comp_contMDiff
    hs.contMDiff)) (fun _ => hp1 _) (div_nonneg ((abs_nonneg _).trans (hD 0)) hr.le)
    (hs.sum_sq_frameDeriv_comp_le hr (p := fun t => p (t - 1))
      (hp.comp (contDiff_id.sub contDiff_const)) fun t => by
        rw [deriv_comp_sub_const]
        exact hD _)

/-- The cut-off in the middle of the neck as a function on the left half. -/
theorem LongNeck.isSharedCutoff_self (X : LongNeck T' s T'' s' T r) :
    T'.IsSharedCutoff T' (.refl L) (neckSlope / r) (fun x => neckLeft (s x / r - 1))
      fun x => neckLeft (s x / r - 1) :=
  X.isNeckTime_left.isSharedCutoff X.pos contDiff_neckLeft (fun _ => Real.abs_cos_le_one _)
    abs_deriv_neckLeft_le

/-- The cut-off at a place of the neck as a function on the left half. -/
theorem LongNeck.isSharedCutoff_edge_self (X : LongNeck T' s T'' s' T r) (a : ℝ) :
    T'.IsSharedCutoff T' (.refl L) (8 * neckSlope / r) (fun x => edge a (s x / r - 1))
      fun x => edge a (s x / r - 1) :=
  X.isNeckTime_left.isSharedCutoff X.pos (contDiff_edge a) (abs_edge_le a) (abs_deriv_edge_le a)

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r)

/-- A later cut-off changes nothing on the left half. -/
theorem edge_mul_neckLeft (ha : 9 / 16 ≤ a) (ha' : a < 15 / 16) (x : L) :
    edge a (s x / r - 1) * neckLeft (X.time (X.left x) / r) = neckLeft (s x / r - 1) := by
  by_cases hx : s x < 2 * r
  · rw [X.isNeckHalf_left.apply_eq x hx, sub_div, div_self X.pos.ne', mul_comm,
      neckLeft_mul_edge ha]
  · have h1 : 2 ≤ s x / r := (le_div_iff₀ X.pos).2 (not_lt.1 hx)
    rw [edge_eq_zero (by linarith), zero_mul, neckLeft_eq_zero (by linarith)]

/-- The cut-off of the left half vanishes on the right of the neck. -/
theorem edge_mul_neckLeft_eq_zero (x : R) :
    edge (-(11 / 16)) (s' x / r - 1) * neckLeft (X.time (X.right x) / r) = 0 := by
  by_cases hx : -(5 / 8) ≤ s' x / r - 1
  · rw [edge_eq_zero (by linarith), zero_mul]
  · have h1 : s' x / r < 3 / 8 := by linarith
    have h2 := X.isNeckHalf_right.apply_eq x (by linarith [(div_lt_iff₀ X.pos).1 h1, X.pos])
    have h3 : X.time (X.right x) / r = 1 - s' x / r := by
      rw [show X.time (X.right x) = r - s' x by linarith, sub_div, div_self X.pos.ne']
    rw [h3, neckLeft_eq_zero (by linarith), mul_zero]

theorem symm_left_of_ne_zero {x : L} (hx : neckLeft (s x / r - 1) ≠ 0) :
    X.left.symm (X.left x) = x :=
  X.left.left_inv (by_contra fun h => hx (X.isSharedCutoff.eq_zero h))

end LongNeck

end FurtherProofs.Orbifold
