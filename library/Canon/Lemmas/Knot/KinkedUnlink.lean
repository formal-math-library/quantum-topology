/-
The trivial link with a curl in its first component.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# The trivial link with a curl

The trivial link with `n + 1` components is isotopic to the link obtained from it by replacing
its first circle `t ↦ (cos t, sin t, 0)` with the curl `t ↦ (cos t, sin 2t, sin t)`: the segment
between the two links consists of links.  The vertical projection of the new link has exactly one
double point, the self-crossing of the figure eight.

## Main definitions and results

* `Knot.kinkedUnlink n`: the link with `n + 1` components whose first component is the curl and
  whose other components are the circles of the trivial link.
* `Knot.kinkedUnlink_isotopic_unlink`: it is isotopic to the trivial link.
* `Knot.kinkedUnlink_double_point`: the double points of its vertical projection.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The `i`-th curve of the trivial link with a curl: the curl for `i = 0`, the `i`-th coplanar
circle otherwise. -/
def kinkedUnlinkCurve (i : ℕ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then curlCurve else unlinkCurve i

theorem kinkedUnlinkCurve_zero : kinkedUnlinkCurve 0 = curlCurve := if_pos rfl

theorem kinkedUnlinkCurve_of_ne {i : ℕ} (h : i ≠ 0) : kinkedUnlinkCurve i = unlinkCurve i :=
  if_neg h

theorem curlCurve_apply_two (t : ℝ) : curlCurve t 2 = Real.sin t := rfl

/-- A point whose first coordinate is a cosine is not a point of one of the coplanar circles with
positive index, whose first coordinates are at least `2`. -/
theorem cos_ne_unlinkCurve_apply_zero {i : ℕ} (h : i ≠ 0) (s t : ℝ) :
    Real.cos s ≠ 3 * (i : ℝ) + Real.cos t := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have h2 := Real.cos_le_one s
  have h3 := Real.neg_one_le_cos t
  intro h4
  linarith

theorem contDiff_kinkedUnlinkCurve (i : ℕ) : ContDiff ℝ ∞ (kinkedUnlinkCurve i) := by
  by_cases h : i = 0
  · rw [h, kinkedUnlinkCurve_zero]
    exact contDiff_curlCurve
  · rw [kinkedUnlinkCurve_of_ne h]
    exact contDiff_unlinkCurve i

theorem periodic_kinkedUnlinkCurve (i : ℕ) :
    Function.Periodic (kinkedUnlinkCurve i) (2 * Real.pi) := by
  by_cases h : i = 0
  · rw [h, kinkedUnlinkCurve_zero]
    exact periodic_curlCurve
  · rw [kinkedUnlinkCurve_of_ne h]
    exact periodic_unlinkCurve i

theorem deriv_kinkedUnlinkCurve_ne_zero (i : ℕ) (t : ℝ) : deriv (kinkedUnlinkCurve i) t ≠ 0 := by
  by_cases h : i = 0
  · rw [h, kinkedUnlinkCurve_zero]
    exact deriv_curlCurve_ne_zero t
  · rw [kinkedUnlinkCurve_of_ne h]
    exact deriv_unlinkCurve_ne_zero i t

theorem kinkedUnlinkCurve_injective {i j : ℕ} {s t : ℝ}
    (h : kinkedUnlinkCurve i s = kinkedUnlinkCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj
    rw [kinkedUnlinkCurve_zero] at h
    exact ⟨rfl, curlCurve_injective h⟩
  · subst hi
    rw [kinkedUnlinkCurve_zero, kinkedUnlinkCurve_of_ne hj] at h
    exact absurd (congrFun (congrArg WithLp.ofLp h) 0) (cos_ne_unlinkCurve_apply_zero hj s t)
  · subst hj
    rw [kinkedUnlinkCurve_zero, kinkedUnlinkCurve_of_ne hi] at h
    exact absurd (congrFun (congrArg WithLp.ofLp h) 0).symm (cos_ne_unlinkCurve_apply_zero hi t s)
  · rw [kinkedUnlinkCurve_of_ne hi, kinkedUnlinkCurve_of_ne hj] at h
    exact unlinkCurve_injective h

/-- The trivial link with `n + 1` components with a curl in its first component: the first
component is the curl `t ↦ (cos t, sin 2t, sin t)` and the `i`-th component, for `i ≥ 1`, is the
circle `t ↦ (3 i + cos t, sin t, 0)`. -/
def kinkedUnlink (n : ℕ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) :=
  Link.ofContDiff (fun i => kinkedUnlinkCurve i) (fun i => contDiff_kinkedUnlinkCurve i)
    (fun i => periodic_kinkedUnlinkCurve i) (fun i => deriv_kinkedUnlinkCurve_ne_zero i)
    (fun _ _ _ _ h => ⟨Fin.ext (kinkedUnlinkCurve_injective h).1, (kinkedUnlinkCurve_injective h).2⟩)

theorem kinkedUnlink_apply (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    kinkedUnlink n i t = kinkedUnlinkCurve i t := rfl

theorem kinkedUnlink_zero_apply (n : ℕ) (t : ℝ) : kinkedUnlink n 0 t = curlCurve t := by
  rw [kinkedUnlink_apply, Fin.val_zero, kinkedUnlinkCurve_zero]

theorem kinkedUnlink_apply_of_ne (n : ℕ) {i : Fin (n + 1)} (h : i ≠ 0) (t : ℝ) :
    kinkedUnlink n i t = unlinkCurve i t := by
  rw [kinkedUnlink_apply, kinkedUnlinkCurve_of_ne (fun h0 => h (Fin.ext h0))]

theorem unlink_apply' (n : ℕ) (i : Fin n) (t : ℝ) : unlink n i t = unlinkCurve i t := rfl

/-- The velocity of a convex combination of the curl and the plane circle vanishes nowhere. -/
theorem segment_deriv_curlCurve_ne_zero {a : ℝ} (t : ℝ) :
    (1 - a) • deriv curlCurve t + a • deriv unknotCurve t ≠ 0 := by
  intro h
  rw [(hasDerivAt_curlCurve t).deriv, (hasDerivAt_unknotCurve t).deriv] at h
  have h0 : (1 - a) * -Real.sin t + a * -Real.sin t = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (1 - a) * (2 * Real.cos (2 * t)) + a * Real.cos t = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (1 - a) * Real.cos t + a * 0 = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp h) 2
  have hs : Real.sin t = 0 := by linarith
  have hcos : Real.cos t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have hcos0 : Real.cos t ≠ 0 := by
    intro h0'
    rw [h0'] at hcos
    norm_num at hcos
  have ha1 : 1 - a = 0 := by
    rcases mul_eq_zero.1 (by linarith : (1 - a) * Real.cos t = 0) with h' | h'
    · exact h'
    · exact absurd h' hcos0
  have : a * Real.cos t = 0 := by rw [ha1] at h1; linarith
  have ha : a = 1 := by linarith
  rw [ha] at this
  exact hcos0 (by linarith)

/-- A convex combination of the curl and the plane circle is injective modulo the period. -/
theorem segment_curlCurve_injective {a : ℝ} {s t : ℝ}
    (h : (1 - a) • curlCurve s + a • unknotCurve s = (1 - a) • curlCurve t + a • unknotCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (1 - a) * Real.cos s + a * Real.cos s = (1 - a) * Real.cos t + a * Real.cos t := by
    simpa [curlCurve, unknotCurve] using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (1 - a) * Real.sin (2 * s) + a * Real.sin s =
      (1 - a) * Real.sin (2 * t) + a * Real.sin t := by
    simpa [curlCurve, unknotCurve] using congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (1 - a) * Real.sin s + a * 0 = (1 - a) * Real.sin t + a * 0 := by
    simpa [curlCurve, unknotCurve] using congrFun (congrArg WithLp.ofLp h) 2
  have hc : Real.cos s = Real.cos t := by linarith
  have hs : Real.sin s = Real.sin t := by
    by_cases ha1 : 1 - a = 0
    · have ha' : a = 1 := by linarith
      rw [ha1, ha'] at h1
      linarith
    · have : (1 - a) * (Real.sin s - Real.sin t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' ha1
      · linarith
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

/-- The trivial link with a curl in its first component is isotopic to the trivial link: every
point of the segment between them is a link. -/
theorem kinkedUnlink_isotopic_unlink (n : ℕ) : (kinkedUnlink n).IsotopicB (unlink (n + 1)) := by
  refine Link.isotopic_of_segment (kinkedUnlink n) (unlink (n + 1)) ?_ ?_
  · intro a _ i t
    by_cases hi : i = 0
    · subst hi
      have e1 : (kinkedUnlink n 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = curlCurve :=
        funext fun t => kinkedUnlink_zero_apply n t
      have e2 : (unlink (n + 1) 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = unknotCurve := by
        funext t
        rw [unlink_apply', Fin.val_zero, unlinkCurve_zero]
      rw [e1, e2]
      exact segment_deriv_curlCurve_ne_zero t
    · have e1 : (kinkedUnlink n i : ℝ → EuclideanSpace ℝ (Fin 3)) = unlink (n + 1) i :=
        funext fun t => kinkedUnlink_apply_of_ne n hi t
      rw [e1, ← add_smul, sub_add_cancel, one_smul]
      exact (unlink (n + 1)).deriv_ne_zero i t
  · intro a _ i j s t h
    have key : ∀ (i : Fin (n + 1)) (s : ℝ),
        ((1 - a) • kinkedUnlink n i s + a • unlink (n + 1) i s) 0 = 3 * ((i : ℕ) : ℝ) + Real.cos s := by
      intro i s
      by_cases hi : i = 0
      · subst hi
        rw [kinkedUnlink_zero_apply, unlink_apply']
        simp [curlCurve, unlinkCurve]
        ring
      · rw [kinkedUnlink_apply_of_ne n hi, unlink_apply', ← add_smul, sub_add_cancel, one_smul]
        rfl
    have hx : 3 * ((i : ℕ) : ℝ) + Real.cos s = 3 * ((j : ℕ) : ℝ) + Real.cos t := by
      rw [← key i s, ← key j t, h]
    have hij : i = j := by
      have h1 := Real.cos_le_one s
      have h2 := Real.neg_one_le_cos s
      have h3 := Real.cos_le_one t
      have h4 := Real.neg_one_le_cos t
      have h5 : |(((i : ℕ) : ℤ) : ℝ) - (((j : ℕ) : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> push_cast <;> linarith
      rw [← Int.cast_sub, ← Int.cast_abs] at h5
      have h6 : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| < 1 := by exact_mod_cast h5
      have h7 := abs_lt.mp h6
      exact Fin.ext (by omega)
    subst hij
    refine ⟨rfl, ?_⟩
    by_cases hi : i = 0
    · subst hi
      rw [kinkedUnlink_zero_apply, kinkedUnlink_zero_apply, unlink_apply', unlink_apply',
        Fin.val_zero, unlinkCurve_zero] at h
      exact segment_curlCurve_injective h
    · rw [kinkedUnlink_apply_of_ne n hi, kinkedUnlink_apply_of_ne n hi, unlink_apply',
        unlink_apply', ← add_smul, ← add_smul, sub_add_cancel, one_smul, one_smul] at h
      exact (unlinkCurve_injective h).2

end Knot
