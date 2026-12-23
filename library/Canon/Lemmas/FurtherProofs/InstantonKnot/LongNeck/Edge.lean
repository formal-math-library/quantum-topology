/-
Cut-offs at several places of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutTwice

/-!
# Cut-offs at several places of a neck

A section over a manifold with a long neck is compared with sections over its halves at several
places of the neck.  The cut-offs at these places are translates of one function.

## Main definition

* `FurtherProofs.InstantonKnot.edge a`: the cut-off at the place `a`.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isSharedCutoff_edge`: it lives on the neck and on the left
  half.
* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckTime.isSharedCutoff`: a function of the time as a
  cut-off on one manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The cut-off at the place `a` of a neck: one before `a - 1 / 16`, zero from `a + 1 / 16` on. -/
def edge (a t : ℝ) : ℝ := neckLeft (8 * (t - a))

variable {a t : ℝ}

theorem edge_eq_one (h : t ≤ a - 1 / 16) : edge a t = 1 := neckLeft_eq_one (by linarith)

theorem edge_eq_zero (h : a + 1 / 16 ≤ t) : edge a t = 0 := neckLeft_eq_zero (by linarith)

theorem abs_edge_le (a t : ℝ) : |edge a t| ≤ 1 := Real.abs_cos_le_one _

theorem contDiff_edge (a : ℝ) : ContDiff ℝ ∞ (edge a) :=
  contDiff_neckLeft.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem abs_deriv_edge_le (a t : ℝ) : |deriv (edge a) t| ≤ 8 * neckSlope := by
  have h1 : HasDerivAt (edge a) (deriv neckLeft (8 * (t - a)) * (8 * 1)) t :=
    ((contDiff_neckLeft.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const a).const_mul 8)
  rw [h1.deriv, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_deriv_neckLeft_le _) (by norm_num)

/-- The squares of the cut-offs on both sides of a place have the sum one. -/
theorem edge_sq_add (a t : ℝ) : edge a t ^ 2 + edge (-a) (-t) ^ 2 = 1 := by
  rw [edge, edge, show 8 * (-t - -a) = -(8 * (t - a)) by ring, ← neckRight_eq, sq, sq]
  exact neckLeft_mul_self_add _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r D : ℝ}

/-- **The cut-off at a place of the neck.** -/
theorem LongNeck.isSharedCutoff_edge (X : LongNeck T' s T'' s' T r) (ha : a < 15 / 16) :
    T'.IsSharedCutoff T X.left (8 * neckSlope / r) (fun x => edge a (s x / r - 1))
      fun y => edge a (X.time y / r) :=
  X.isNeckHalf_left.isSharedCutoff X.isNeckTime_left X.isNeckTime X.pos (contDiff_edge a)
    (abs_edge_le a) (q := a + 1 / 16) (by linarith) (fun _ => edge_eq_zero) (abs_deriv_edge_le a)

/-- **A function of the time** as a cut-off on one manifold. -/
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

/-- A later cut-off changes nothing. -/
theorem neckLeft_mul_edge (ha : 9 / 16 ≤ a) (t : ℝ) : neckLeft t * edge a t = neckLeft t := by
  rcases le_total (1 / 2) t with h | h
  · rw [neckLeft_eq_zero h, zero_mul]
  · rw [edge_eq_one (by linarith), mul_one]

/-- A later cut-off changes nothing. -/
theorem edge_mul_edge {b : ℝ} (hab : a + 1 / 8 ≤ b) (t : ℝ) : edge a t * edge b t = edge a t := by
  rcases le_total (a + 1 / 16) t with h | h
  · rw [edge_eq_zero h, zero_mul]
  · rw [edge_eq_one (a := b) (by linarith), mul_one]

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

end FurtherProofs.InstantonKnot
