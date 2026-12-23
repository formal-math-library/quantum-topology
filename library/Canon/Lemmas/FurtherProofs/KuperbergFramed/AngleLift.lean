/-
Continuous angles of plane vectors without zeros on convex sets.
-/
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseCode
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous angles

A continuous field of plane vectors without zeros on an open convex set has a continuous angle, in
units of a full turn; two continuous angles on a connected set differ by one integer.

## Main results

* `exists_continuousOn_isAngle`: the angle.
* `exists_int_forall_eq_add`: two angles differ by an integer.
* `isAngle_sub`: the angle from one vector to another one.
-/

open Set Filter Kuperberg
open scoped Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- The number `a` is an angle of the vector `z` if `z` is a positive multiple of the point of the
circle with the angle `2πa`. -/
theorem isAngle_iff_exists {x y a : ℝ} : IsAngle x y a ↔
    ∃ r : ℝ, 0 < r ∧ (⟨x, y⟩ : ℂ) = r * Complex.exp ((2 * π * a : ℝ) * Complex.I) := by
  constructor
  · intro h
    obtain ⟨r, hr, hx, hy⟩ := h.exists_pos_mul
    refine ⟨r, hr, ?_⟩
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact hx
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact hy
  · rintro ⟨r, hr, h⟩
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hx
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hy
    dsimp only at hx hy
    subst hx hy
    refine ⟨by ring, ?_⟩
    have := Real.cos_sq_add_sin_sq (2 * π * a)
    have h1 : r * Real.cos (2 * π * a) * Real.cos (2 * π * a) +
        r * Real.sin (2 * π * a) * Real.sin (2 * π * a) = r := by linear_combination r * this
    rwa [h1]

/-- **The angle from one vector to another one.** -/
theorem isAngle_sub {z w : ℂ} {a b : ℝ} (hz : IsAngle z.re z.im a) (hw : IsAngle w.re w.im b) :
    IsAngle (w * conj z).re (w * conj z).im (b - a) := by
  obtain ⟨r, hr, h1⟩ := isAngle_iff_exists.1 hz
  obtain ⟨s, hs, h2⟩ := isAngle_iff_exists.1 hw
  refine isAngle_iff_exists.2 ⟨s * r, mul_pos hs hr, ?_⟩
  rw [Complex.eta] at h1 h2 ⊢
  rw [h1, h2, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add]
  push_cast
  congr 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}

/-- **A continuous field of plane vectors without zeros on an open convex set has a continuous
angle**, with a given value at one point. -/
theorem exists_continuousOn_isAngle (hD : Convex ℝ D) (hDo : IsOpen D) {f : E → ℂ}
    (hf : ContinuousOn f D) (h0 : ∀ x ∈ D, f x ≠ 0) {x₀ : E} (hx₀ : x₀ ∈ D) {a₀ : ℝ}
    (ha₀ : IsAngle (f x₀).re (f x₀).im a₀) :
    ∃ a : E → ℝ, ContinuousOn a D ∧ (∀ x ∈ D, IsAngle (f x).re (f x).im (a x)) ∧ a x₀ = a₀ := by
  have : ContractibleSpace D := hD.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  obtain ⟨r, hr, hfx⟩ := isAngle_iff_exists.1 ha₀
  rw [Complex.eta] at hfx
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨D.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩ (a₀ := ⟨x₀, hx₀⟩)
    (e₀ := Real.log r + (2 * π * a₀ : ℝ) * Complex.I) (by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
      exact hfx.symm) fun x => h0 x x.2
  classical
  refine ⟨fun x => if h : x ∈ D then (F ⟨x, h⟩).im / (2 * π) else 0, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((Complex.continuous_im.comp F.continuous).div_const (2 * π)).congr fun x => ?_
    simp [domRestrict]
  · have h1 : Complex.exp (F ⟨x, hx⟩) = f x := congrFun hF ⟨x, hx⟩
    refine isAngle_iff_exists.2 ⟨Real.exp (F ⟨x, hx⟩).re, Real.exp_pos _, ?_⟩
    beta_reduce
    rw [Complex.eta, dif_pos hx, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.ofReal_exp,
      ← Complex.exp_add, Complex.re_add_im, h1]
  · have h1 : (F ⟨x₀, hx₀⟩).im = 2 * π * a₀ := by simp [hF0]
    beta_reduce
    rw [dif_pos hx₀, h1, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- **Two continuous angles** of one field on a connected set differ by one integer. -/
theorem exists_int_forall_eq_add {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsPreconnected Q) {f g a b : X → ℝ} (ha : ContinuousOn a Q) (hb : ContinuousOn b Q)
    (haf : ∀ x ∈ Q, IsAngle (f x) (g x) (a x)) (hbf : ∀ x ∈ Q, IsAngle (f x) (g x) (b x)) :
    ∃ m : ℤ, ∀ x ∈ Q, a x = b x + m := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  have hint : ∀ x ∈ Q, ∃ m : ℤ, (m : ℝ) = a x - b x := fun x hx =>
    exists_int_eq_sub (haf x hx) (hbf x hx)
  obtain ⟨m, hm⟩ := hint x₀ hx₀
  refine ⟨m, fun x hx => ?_⟩
  have h1 := hQ.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (ha.sub hb) (fun x hx => hint x hx) hx hx₀
  have h2 : a x - b x = a x₀ - b x₀ := h1
  linarith

end FurtherProofs.KuperbergFramed
