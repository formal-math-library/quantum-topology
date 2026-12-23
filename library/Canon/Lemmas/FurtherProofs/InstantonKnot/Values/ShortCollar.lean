/-
Short collars of the fibre of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Short collars

On a short collar of the fibre over `1` a map to the circle has positive real part.  So it has an
angle, which is positive after the middle of the collar and negative before it.

## Main definitions

* `InstantonKnot.IsShortCollar τ u`: the collar `u` of the fibre of `τ` is short.

## Main results

* `InstantonKnot.IsShortCollar.arg_pos`, `InstantonKnot.IsShortCollar.arg_neg`: the sign of the
  angle.
-/

open Set Topology

namespace FurtherProofs.InstantonKnot

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {τ : C(Y, Circle)} {u : S × ℝ → Y}

/-- A short collar of the fibre over `1`: the map has positive real part on it. -/
structure IsShortCollar (τ : C(Y, Circle)) (u : S × ℝ → Y) : Prop
    extends IsDual (fun y => (τ y : ℂ)) u where
  isOpenEmbedding : IsOpenEmbedding u
  re_pos : ∀ p, 0 < (τ (u p) : ℂ).re

namespace IsShortCollar

/-- The angle is continuous. -/
theorem continuous_arg (h : IsShortCollar τ u) : Continuous fun p => Complex.arg (τ (u p)) :=
  continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (f := fun p => (τ (u p) : ℂ))
    (Complex.continuousAt_arg (.inl (h.re_pos p)))
      (h.continuous.comp h.isOpenEmbedding.continuous).continuousAt

/-- The angle is less than a quarter of a turn. -/
theorem abs_arg_lt (h : IsShortCollar τ u) (p : S × ℝ) : |Complex.arg (τ (u p))| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (h.re_pos p))

/-- The angle is zero exactly in the middle of the collar. -/
theorem arg_eq_zero_iff (h : IsShortCollar τ u) {p : S} {t : ℝ} :
    Complex.arg (τ (u (p, t))) = 0 ↔ t = 0 := by
  rw [Circle.arg_eq_zero, ← Circle.coe_eq_one]
  refine (h.eq_one_iff _).trans ⟨fun ⟨q, hq⟩ => ?_, fun ht => ⟨p, by rw [ht]⟩⟩
  exact (congrArg Prod.snd (h.isOpenEmbedding.injective hq)).symm

/-- The angle is positive after the middle of the collar. -/
theorem arg_pos (h : IsShortCollar τ u) (p : S) {t : ℝ} (ht : 0 < t) :
    0 < Complex.arg (τ (u (p, t))) := by
  by_contra! h0
  obtain ⟨s, hs, hst⟩ := ((h.im_pos p).and (Ioo_mem_nhdsGT ht)).exists
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hst.2.le
    (h.continuous_arg.comp (Continuous.prodMk_right p)).continuousOn
      ⟨h0, Complex.arg_nonneg_iff.2 hs.le⟩
  exact (hst.1.trans_le hr.1).ne' (h.arg_eq_zero_iff.1 hr0)

/-- The angle is negative before the middle of the collar. -/
theorem arg_neg (h : IsShortCollar τ u) (p : S) {t : ℝ} (ht : t < 0) :
    Complex.arg (τ (u (p, t))) < 0 := by
  by_contra! h0
  obtain ⟨s, hs, hst⟩ := ((h.im_neg p).and (Ioo_mem_nhdsLT ht)).exists
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hst.1.le
    (h.continuous_arg.comp (Continuous.prodMk_right p)).continuousOn
      ⟨(Complex.arg_neg_iff.2 hs).le, h0⟩
  exact (hr.2.trans_lt hst.2).ne (h.arg_eq_zero_iff.1 hr0)

theorem arg_nonpos (h : IsShortCollar τ u) (p : S) {t : ℝ} (ht : t ≤ 0) :
    Complex.arg (τ (u (p, t))) ≤ 0 :=
  ht.lt_or_eq.elim (fun ht => (h.arg_neg p ht).le) fun ht => (h.arg_eq_zero_iff.2 ht).le

end IsShortCollar

end FurtherProofs.InstantonKnot
