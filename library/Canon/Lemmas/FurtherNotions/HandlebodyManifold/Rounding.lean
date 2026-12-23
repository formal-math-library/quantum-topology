/-
Models for the corners where a 2-handle is glued to a 4-manifold with boundary.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HandleUnion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Rounding the corners of a 2-handle

The models for the corners where a handle `D² × D²` is glued to a 4-manifold with boundary.  The
half-space of dimension three without the open unit ball is pressed down to the half-space; the
half-sphere becomes the unit disc of the boundary plane, and the only corner is at the unit circle.
On the handle the discs `a × D²` are reparametrised, so that for `‖a‖ = 1` they fit to the unit disc
of the plane.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Rounding.press`,
  `FurtherNotions.RelativeHandlebody.Rounding.unpress`: the half-space without the open unit ball and
  the half-space.
* `FurtherNotions.RelativeHandlebody.Rounding.roundOff`,
  `FurtherNotions.RelativeHandlebody.Rounding.unround`: the handle.

## Main results

* `FurtherNotions.RelativeHandlebody.Rounding.exists_ambient_unpress`,
  `FurtherNotions.RelativeHandlebody.Rounding.exists_ambient_unround`: off the corners the inverse maps
  are restrictions of local diffeomorphisms.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Rounding

/-- A smooth map whose differential at a point is injective has a smooth local inverse. -/
theorem exists_smoothLocalInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : V → V} {p : V} (hF : ContDiffAt ℝ ∞ F p)
    (hi : Injective (fderiv ℝ F p)) :
    ∃ L : V → V, ContDiffAt ℝ ∞ L (F p) ∧ Injective (fderiv ℝ L (F p)) ∧
      (∀ᶠ x in 𝓝 p, L (F x) = x) ∧ ∀ᶠ z in 𝓝 (F p), F (L z) = z := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let A : V ≃L[ℝ] V :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F p).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasFDerivAt F (A : V →L[ℝ] V) p := (hF.differentiableAt (by simp)).hasFDerivAt
  have hs := hF.hasStrictFDerivAt' hd (by simp)
  set L := hF.localInverse hd (by simp) with hL
  have hLc : ContDiffAt ℝ ∞ L (F p) := hF.to_localInverse hd (by simp)
  have hl : ∀ᶠ x in 𝓝 p, L (F x) = x := hs.eventually_left_inverse
  have hr : ∀ᶠ z in 𝓝 (F p), F (L z) = z := hs.eventually_right_inverse
  refine ⟨L, hLc, ?_, hl, hr⟩
  have h1 : fderiv ℝ (F ∘ L) (F p) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_id (x := F p)]
    exact Filter.EventuallyEq.fderiv_eq hr
  rw [fderiv_comp _ (by rw [hl.self_of_nhds]; exact hF.differentiableAt (by simp))
    (hLc.differentiableAt (by simp))] at h1
  refine LeftInverse.injective (g := fderiv ℝ F (L (F p))) fun v => ?_
  exact congrArg (fun T : V →L[ℝ] V => T v) h1

/-! ### The profile -/

/-- A smooth function that is negative below `1`, increases from `0` to `1` on `[1, 2]`, and is `1`
from `2` on. -/
def rise (N : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * N - 3)) * (N - 1) + Real.smoothTransition (2 * N - 3)

/-- The profile is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise := by
  have h : ContDiff ℝ ∞ fun N : ℝ => Real.smoothTransition (2 * N - 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub h).mul (by fun_prop)).add h

/-- Up to `3 / 2` the profile is a line. -/
theorem rise_of_le {N : ℝ} (hN : N ≤ 3 / 2) : rise N = N - 1 := by
  rw [rise, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From `2` on the profile is constant. -/
theorem rise_of_ge {N : ℝ} (hN : 2 ≤ N) : rise N = 1 := by
  rw [rise, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile is positive beyond `1`. -/
theorem rise_pos_iff {N : ℝ} : 0 < rise N ↔ 1 < N := by
  constructor
  · intro h
    by_contra hN
    rw [rise_of_le (by linarith)] at h
    linarith
  · intro hN
    have h0 := Real.smoothTransition.nonneg (2 * N - 3)
    have h1 := Real.smoothTransition.le_one (2 * N - 3)
    rcases h0.eq_or_lt with h | h
    · rw [rise, ← h]
      linarith
    · rw [rise]
      nlinarith

/-- The profile is monotone. -/
theorem monotone_rise : Monotone rise := by
  intro N N' h
  have hs : Real.smoothTransition (2 * N - 3) ≤ Real.smoothTransition (2 * N' - 3) :=
    Real.smoothTransition.monotone (by linarith)
  rcases le_total 2 N' with h' | h'
  · rw [rise_of_ge h']
    rcases le_total 2 N with h2 | h2
    · exact (rise_of_ge h2).le
    · have h1 := Real.smoothTransition.le_one (2 * N - 3)
      rw [rise]
      nlinarith
  · have h1 := Real.smoothTransition.le_one (2 * N - 3)
    have h2 := Real.smoothTransition.le_one (2 * N' - 3)
    rw [rise, rise]
    nlinarith

/-- The profile has no negative slope. -/
theorem deriv_rise_nonneg (N : ℝ) : 0 ≤ deriv rise N :=
  monotone_rise.deriv_nonneg

/-- The slope of the profile at its zero. -/
theorem deriv_rise_one : deriv rise 1 = 1 := by
  have h : rise =ᶠ[𝓝 1] fun N => N - 1 := by
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num)] with N hN
    exact rise_of_le (le_of_lt hN)
  rw [h.deriv_eq]
  simp

/-! ### The half-space without the unit ball -/

/-- The map that presses the half-space without the open unit ball down to the half-space. -/
def press (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  y + (y 0 * (rise (‖y‖ ^ 2) - 1)) • EuclideanSpace.single 0 1

/-- The height after pressing. -/
theorem press_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : press y 0 = y 0 * rise (‖y‖ ^ 2) := by
  simp [press]
  ring

/-- The coordinates in the boundary plane are kept. -/
theorem press_apply_of_ne {i : Fin 3} (hi : i ≠ 0) (y : EuclideanSpace ℝ (Fin 3)) :
    press y i = y i := by
  simp [press, hi]

/-- Far out nothing moves. -/
theorem press_of_le {y : EuclideanSpace ℝ (Fin 3)} (hy : 2 ≤ ‖y‖ ^ 2) : press y = y := by
  simp [press, rise_of_ge hy]

/-- Pressing is smooth. -/
theorem contDiff_press : ContDiff ℝ ∞ press :=
  contDiff_id.add ((((EuclideanSpace.proj (0 : Fin 3)).contDiff).mul
    ((contDiff_rise.comp (contDiff_norm_sq ℝ)).sub contDiff_const)).smul contDiff_const)

/-- Off the unit ball, and on its half-sphere without the edge, the map is a local
diffeomorphism. -/
theorem injective_fderiv_press {y : EuclideanSpace ℝ (Fin 3)} (h1 : 1 ≤ ‖y‖ ^ 2)
    (h2 : 1 < ‖y‖ ^ 2 ∨ y 0 ≠ 0) : Injective (fderiv ℝ press y) := by
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hr : HasDerivAt rise (deriv rise (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
    (contDiff_rise.differentiable (by simp) _).hasDerivAt
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => rise (‖y‖ ^ 2))
      (deriv rise (‖y‖ ^ 2) • (2 • innerSL ℝ y)) y :=
    (HasDerivAt.comp_hasFDerivAt y hr (hasStrictFDerivAt_norm_sq y).hasFDerivAt :)
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    P y • deriv rise (‖y‖ ^ 2) • (2 • innerSL ℝ y) + (rise (‖y‖ ^ 2) - 1) • P with hL
  have h3 : HasFDerivAt (fun y => P y * (rise (‖y‖ ^ 2) - 1)) L y :=
    P.hasFDerivAt.mul (hq.sub_const 1)
  have h4 : HasFDerivAt press (ContinuousLinearMap.id ℝ _ + L.smulRight
      (EuclideanSpace.single 0 1)) y := (hasFDerivAt_id y).add (h3.smul_const _)
  have h5 : 1 + L (EuclideanSpace.single 0 1) = rise (‖y‖ ^ 2) +
      2 * (y 0 ^ 2 * deriv rise (‖y‖ ^ 2)) := by
    simp [hL, P, EuclideanSpace.inner_single_right]
    ring
  have h6 : 1 + L (EuclideanSpace.single 0 1) ≠ 0 := by
    rw [h5]
    have h7 := mul_nonneg (sq_nonneg (y 0)) (deriv_rise_nonneg (‖y‖ ^ 2))
    rcases h1.eq_or_lt with h | h
    · have h8 := pow_pos (abs_pos.2 (h2.resolve_left h.not_lt)) 2
      rw [sq_abs] at h8
      rw [← h, deriv_rise_one, rise_of_le (by norm_num)]
      linarith
    · linarith [rise_pos_iff.2 h]
  rw [h4.fderiv, injective_iff_map_eq_zero]
  intro z hz
  have h8 : z + L z • EuclideanSpace.single 0 1 = 0 := hz
  have h9 := congrArg L h8
  rw [map_add, map_smul, map_zero, smul_eq_mul] at h9
  have h10 : L z = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right h6
    linarith
  rwa [h10, zero_smul, add_zero] at h8

/-- The square of the norm, split into the height and the plane. -/
theorem norm_sq_eq_add (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]

/-- The half-space without the open unit ball. -/
def outer : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 0 ≤ y 0 ∧ 1 ≤ ‖y‖ ^ 2}

/-- Outside the open unit ball pressing is injective. -/
theorem injOn_press : InjOn press outer := by
  have key : ∀ y ∈ outer, ∀ z ∈ outer, press y = press z → ¬ y 0 < z 0 := by
    intro y hy z hz h hlt
    have h1 : y 1 = z 1 := by
      rw [← press_apply_of_ne (by decide) y, h, press_apply_of_ne (by decide)]
    have h2 : y 2 = z 2 := by
      rw [← press_apply_of_ne (by decide) y, h, press_apply_of_ne (by decide)]
    have h0 : y 0 * rise (‖y‖ ^ 2) = z 0 * rise (‖z‖ ^ 2) := by
      rw [← press_apply_zero, h, press_apply_zero]
    have h3 : ‖y‖ ^ 2 < ‖z‖ ^ 2 := by
      rw [norm_sq_eq_add, norm_sq_eq_add, h1, h2]
      nlinarith [hy.1]
    have h4 := rise_pos_iff.2 (hy.2.trans_lt h3)
    have h5 := mul_le_mul_of_nonneg_left (monotone_rise h3.le) hy.1
    have h6 := mul_lt_mul_of_pos_right hlt h4
    linarith
  intro y hy z hz h
  have h0 : y 0 = z 0 := le_antisymm (not_lt.1 (key z hz y hy h.symm)) (not_lt.1 (key y hy z hz h))
  ext i
  by_cases hi : i = 0
  · rw [hi, h0]
  · rw [← press_apply_of_ne hi y, h, press_apply_of_ne hi]

/-- Every point of the half-space is reached. -/
theorem exists_press_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 ≤ x 0) :
    ∃ y ∈ outer, press y = x := by
  set c : ℝ := x 1 ^ 2 + x 2 ^ 2 with hc
  set l : ℝ := √(1 - c) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hcont : Continuous fun w : ℝ => w * rise (w ^ 2 + c) :=
    continuous_id.mul (contDiff_rise.continuous.comp (by fun_prop))
  have h1 : l * rise (l ^ 2 + c) = 0 := by
    rcases le_total c 1 with h | h
    · rw [hl, Real.sq_sqrt (by linarith), sub_add_cancel, rise_of_le (by norm_num)]
      ring
    · rw [hl, Real.sqrt_eq_zero_of_nonpos (by linarith), zero_mul]
  have hc0 : 0 ≤ c := by positivity
  have hl1 : l ≤ x 0 + 2 := by
    have : l ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    linarith
  have h2 : (x 0 + 2) * rise ((x 0 + 2) ^ 2 + c) = x 0 + 2 := by
    rw [rise_of_ge (by nlinarith), mul_one]
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc hl1 hcont.continuousOn
    (show x 0 ∈ Icc _ _ from ⟨by rw [h1]; exact hx, by rw [h2]; linarith⟩)
  have hn : ‖(!₂[w, x 1, x 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = w ^ 2 + c := norm_sq_eq_add _
  refine ⟨!₂[w, x 1, x 2], ⟨hl0.trans hw.1, ?_⟩, ?_⟩
  · rw [hn]
    have h3 : l ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hl0 hw.1 2
    rcases le_total c 1 with h | h
    · rw [hl, Real.sq_sqrt (by linarith)] at h3
      linarith
    · nlinarith [sq_nonneg w]
  · ext i
    by_cases hi : i = 0
    · rw [hi, press_apply_zero, hn]
      exact hwx
    · rw [press_apply_of_ne hi]
      fin_cases i
      · exact absurd rfl hi
      · rfl
      · rfl

/-- The inverse of `press`. -/
def unpress (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  ⟨(exists_press_eq x.2).choose, (exists_press_eq x.2).choose_spec.1.1⟩

/-- Pressing undoes its inverse. -/
theorem press_unpress (x : EuclideanHalfSpace 3) : press (unpress x).1 = x.1 :=
  (exists_press_eq x.2).choose_spec.2

/-- The inverse goes to the points outside the open unit ball. -/
theorem one_le_norm_unpress (x : EuclideanHalfSpace 3) : 1 ≤ ‖(unpress x).1‖ ^ 2 :=
  (exists_press_eq x.2).choose_spec.1.2

/-- The value of the inverse is determined by its two properties. -/
theorem unpress_eq {x y : EuclideanHalfSpace 3} (h : press y.1 = x.1) (hy : 1 ≤ ‖y.1‖ ^ 2) :
    unpress x = y :=
  Subtype.ext (injOn_press ⟨(unpress x).2, one_le_norm_unpress x⟩ ⟨y.2, hy⟩
    ((press_unpress x).trans h.symm))

/-- The profile is nonnegative from `1` on. -/
theorem rise_nonneg_iff {N : ℝ} : 0 ≤ rise N ↔ 1 ≤ N := by
  constructor
  · intro h
    by_contra hN
    rw [rise_of_le (by linarith)] at h
    linarith
  · intro h
    have := monotone_rise h
    rwa [rise_of_le (by norm_num), sub_self] at this

/-- Off the unit circle in the boundary the map `unpress` is the restriction of a local
diffeomorphism of `ℝ³`. -/
theorem exists_ambient_unpress {x : EuclideanHalfSpace 3} (hx : x.1 0 ≠ 0 ∨ ‖x.1‖ ≠ 1) :
    ∃ L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ ∞ L x.1 ∧
      Injective (fderiv ℝ L x.1) ∧ ∀ᶠ z in 𝓝 x, (unpress z).1 = L z.1 := by
  set y := (unpress x).1 with hy
  have hyx : press y = x.1 := press_unpress x
  have hy1 : 1 ≤ ‖y‖ ^ 2 := one_le_norm_unpress x
  have hy0 : 0 ≤ y 0 := (unpress x).2
  have h2 : 1 < ‖y‖ ^ 2 ∨ y 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h3 : press y = y := by
      ext i
      by_cases hi : i = 0
      · rw [hi, press_apply_zero, h.2, zero_mul]
      · exact press_apply_of_ne hi y
    rw [← hyx, h3, h.2] at hx
    have h4 : ‖y‖ ^ 2 = 1 ^ 2 := by rw [one_pow]; exact le_antisymm h.1 hy1
    exact hx.elim (fun h => h rfl)
      fun h => h ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h4)
  obtain ⟨L, hLc, hLi, hl, hr⟩ := exists_smoothLocalInverse contDiff_press.contDiffAt
    (injective_fderiv_press hy1 h2)
  have hLy : L x.1 = y := by
    rw [← hyx]
    exact hl.self_of_nhds
  rw [hyx] at hLc hLi hr
  refine ⟨L, hLc, hLi, ?_⟩
  have hcont : ContinuousAt L x.1 := hLc.continuousAt
  have hout : ∀ᶠ z : EuclideanHalfSpace 3 in 𝓝 x, press (L z.1) = z.1 ∧ L z.1 ∈ outer := by
    have hv := continuous_subtype_val.continuousAt (x := x)
    rcases h2 with h | h
    · have h3 : ∀ᶠ z in 𝓝 x.1, 1 < ‖L z‖ ^ 2 :=
        (hcont.norm.pow 2).eventually (lt_mem_nhds (show 1 < ‖L x.1‖ ^ 2 by rwa [hLy]))
      filter_upwards [hv.eventually hr, hv.eventually h3] with z h4 h5
      refine ⟨h4, ?_, h5.le⟩
      have h6 := press_apply_zero (L z.1)
      rw [h4] at h6
      have h7 := rise_pos_iff.2 h5
      have h8 : 0 ≤ z.1 0 := z.2
      by_contra h9
      nlinarith [not_le.1 h9]
    · have h3 : ∀ᶠ z in 𝓝 x.1, 0 < L z 0 := by
        refine ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousAt.comp
          hcont).eventually (lt_mem_nhds ?_)
        simp only [comp_apply, hLy]
        exact hy0.lt_of_ne' h
      filter_upwards [hv.eventually hr, hv.eventually h3] with z h4 h5
      refine ⟨h4, h5.le, rise_nonneg_iff.1 ?_⟩
      have h6 := press_apply_zero (L z.1)
      rw [h4] at h6
      have h8 : 0 ≤ z.1 0 := z.2
      by_contra h9
      nlinarith [not_le.1 h9]
  filter_upwards [hout] with z hz
  exact congrArg Subtype.val (unpress_eq (y := ⟨L z.1, hz.2.1⟩) hz.1 hz.2.2)

/-- Pressing is a closed map. -/
theorem isClosed_image_press {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) :
    IsClosed (press '' C) := by
  have h1 : press '' C = press '' (C ∩ closedBall 0 2) ∪ (C ∩ {y | 2 ≤ ‖y‖ ^ 2}) := by
    have h2 : C = C ∩ closedBall 0 2 ∪ C ∩ {y | 2 ≤ ‖y‖ ^ 2} := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      intro y _
      rcases le_total ‖y‖ 2 with h | h
      · exact Or.inl (mem_closedBall_zero_iff.2 h)
      · exact Or.inr (show 2 ≤ ‖y‖ ^ 2 by nlinarith)
    conv_lhs => rw [h2, image_union]
    refine congrArg _ ?_
    refine (image_congr fun y hy => press_of_le hy.2).trans (image_id _)
  rw [h1]
  refine IsClosed.union ?_ (hC.inter (isClosed_le continuous_const (by fun_prop)))
  exact (((isCompact_closedBall 0 2).inter_left hC).image contDiff_press.continuous).isClosed

/-- The inverse of pressing is continuous. -/
theorem continuous_unpress : Continuous unpress := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have h0 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj 0).continuous
  have h1 : unpress ⁻¹' C = Subtype.val ⁻¹' (press '' (Subtype.val '' C ∩ {y | 1 ≤ ‖y‖ ^ 2})) := by
    ext x
    constructor
    · intro hx
      exact ⟨_, ⟨mem_image_of_mem _ hx, one_le_norm_unpress x⟩, press_unpress x⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, h1⟩, hyx⟩
      rwa [mem_preimage, unpress_eq hyx h1]
  rw [h1]
  refine (isClosed_image_press ?_).preimage continuous_subtype_val
  exact (h0.isClosedEmbedding_subtypeVal.isClosedMap C hC).inter
    (isClosed_le continuous_const (by fun_prop))

/-- Far out the inverse does not move anything either. -/
theorem unpress_of_le {x : EuclideanHalfSpace 3} (hx : 2 ≤ ‖x.1‖ ^ 2) : unpress x = x :=
  unpress_eq (press_of_le hx) (by linarith)

/-! ### The handle -/

/-- The factor by which `roundOff` moves the second coordinate. -/
def discFactor (l ρ : ℝ) : ℝ :=
  1 - l + l * (2 / (1 + ρ))

/-- The factor is positive. -/
theorem discFactor_pos {l ρ : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hρ : 0 ≤ ρ) : 0 < discFactor l ρ := by
  have h2 : 0 < 2 / (1 + ρ) := by positivity
  rw [discFactor]
  rcases h0.eq_or_lt with rfl | h
  · simp
  · have := mul_pos h h2
    linarith

/-- The map of the bidisc with `(a, v) ↦ (a, 2 v / (1 + ‖v‖²))` for `‖a‖ = 1` and
`(0, v) ↦ (0, v)`. -/
def roundOff (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1, discFactor (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) • q.2)

/-- The map of the handle is smooth. -/
theorem contDiff_roundOff : ContDiff ℝ ∞ roundOff := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℂ => 2 / (1 + ‖q.2‖ ^ 2) :=
    contDiff_const.div (contDiff_const.add h2) fun q => by positivity
  exact contDiff_fst.prodMk (((contDiff_const.sub h1).add (h1.mul h3)).smul contDiff_snd)

/-- On each radius of the disc the map is strictly increasing. -/
theorem strictMonoOn_radial {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    StrictMonoOn (fun r => discFactor l (r ^ 2) * r) (Icc 0 1) := by
  intro r hr r' hr' h
  have h2 : 2 / (1 + r ^ 2) * r < 2 / (1 + r' ^ 2) * r' := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3 : r * r' < 1 := by nlinarith [hr.1, hr.2, hr'.2]
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h3)]
  simp only [discFactor]
  rcases h0.eq_or_lt with rfl | h
  · simpa
  · nlinarith [mul_lt_mul_of_pos_left h2 h]

/-- The points of the bidisc, by the norms of their coordinates. -/
theorem mem_bidisc {q : ℂ × ℂ} : q ∈ bidisc ↔ ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 := by
  rw [bidisc, mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]

/-- The norm of the second coordinate after the map. -/
theorem norm_roundOff {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1) :
    ‖(roundOff q).2‖ = discFactor (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) * ‖q.2‖ := by
  have h := discFactor_pos (sq_nonneg ‖q.1‖) (pow_le_one₀ (norm_nonneg _) hq) (sq_nonneg ‖q.2‖)
  rw [roundOff, norm_smul, Real.norm_of_nonneg h.le]

/-- The map of the handle is injective. -/
theorem injOn_roundOff : InjOn roundOff bidisc := by
  rintro ⟨a, v⟩ hv ⟨a', w⟩ hw h
  obtain rfl : a = a' := congrArg Prod.fst h
  rw [mem_bidisc] at hv hw
  have h1 : ‖v‖ = ‖w‖ := by
    have h2 : discFactor (‖a‖ ^ 2) (‖v‖ ^ 2) * ‖v‖ = discFactor (‖a‖ ^ 2) (‖w‖ ^ 2) * ‖w‖ := by
      rw [← norm_roundOff (q := (a, v)) hv.1, ← norm_roundOff (q := (a, w)) hv.1, h]
    exact (strictMonoOn_radial (sq_nonneg ‖a‖) (pow_le_one₀ (norm_nonneg _) hv.1)).injOn
      ⟨norm_nonneg _, hv.2⟩ ⟨norm_nonneg _, hw.2⟩ h2
  have h2 : discFactor (‖a‖ ^ 2) (‖v‖ ^ 2) • v = discFactor (‖a‖ ^ 2) (‖w‖ ^ 2) • w :=
    congrArg Prod.snd h
  rw [h1] at h2
  exact Prod.ext rfl (smul_right_injective ℂ (discFactor_pos (sq_nonneg ‖a‖)
    (pow_le_one₀ (norm_nonneg _) hv.1) (sq_nonneg ‖w‖)).ne' h2)

/-- The map of the handle is surjective. -/
theorem surjOn_roundOff : SurjOn roundOff bidisc bidisc := by
  rintro ⟨a, b⟩ hb
  rw [mem_bidisc] at hb
  have hl := pow_le_one₀ (n := 2) (norm_nonneg _) hb.1
  have hcont : Continuous fun r : ℝ => discFactor (‖a‖ ^ 2) (r ^ 2) * r := by
    have h : Continuous fun r : ℝ => 2 / (1 + r ^ 2) :=
      continuous_const.div (by fun_prop) fun r => by positivity
    exact (continuous_const.add (continuous_const.mul h)).mul continuous_id
  obtain ⟨r, hr, hrb⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show ‖b‖ ∈ Icc _ _ from ⟨by simp, hb.2.trans_eq (by rw [discFactor]; ring)⟩)
  have hpos := discFactor_pos (sq_nonneg ‖a‖) hl (sq_nonneg r)
  have hv : ‖(discFactor (‖a‖ ^ 2) (r ^ 2))⁻¹ • b‖ = r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← hrb, inv_mul_cancel_left₀ hpos.ne']
  refine ⟨(a, (discFactor (‖a‖ ^ 2) (r ^ 2))⁻¹ • b), mem_bidisc.2 ⟨hb.1, hv.trans_le hr.2⟩, ?_⟩
  rw [roundOff, hv, smul_inv_smul₀ hpos.ne']

/-- Off the torus `‖a‖ = ‖v‖ = 1` the map is a local diffeomorphism. -/
theorem injective_fderiv_roundOff {q : ℂ × ℂ} (hq : q ∈ bidisc) (hq1 : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    Injective (fderiv ℝ roundOff q) := by
  obtain ⟨a, v⟩ := q
  rw [mem_bidisc] at hq
  set l := ‖a‖ ^ 2 with hl
  set ρ := ‖v‖ ^ 2 with hρ
  have hl0 : 0 ≤ l := sq_nonneg _
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hl1 : l ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.1
  have hρ1 : ρ ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.2
  have hd : HasFDerivAt roundOff (fderiv ℝ roundOff (a, v)) (a, v) :=
    (contDiff_roundOff.differentiable (by simp) _).hasFDerivAt
  -- the derivative in the second coordinate
  have h1 : HasDerivAt (discFactor l) (-(2 * l / (1 + ρ) ^ 2)) ρ := by
    have h2 := (((hasDerivAt_id ρ).const_add 1).inv (by positivity)).const_mul 2
    have h3 := (h2.const_mul l).const_add (1 - l)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · simp
      ring
    · simp [discFactor, div_eq_mul_inv]
  have h2 : HasFDerivAt (fun v : ℂ => discFactor l (‖v‖ ^ 2))
      (-(2 * l / (1 + ρ) ^ 2) • (2 • innerSL ℝ v)) v :=
    (HasDerivAt.comp_hasFDerivAt v h1 (hasStrictFDerivAt_norm_sq v).hasFDerivAt :)
  have h3 := h2.smul (hasFDerivAt_id v)
  have h4 : HasFDerivAt (fun v : ℂ => roundOff (a, v)) _ v :=
    (hasFDerivAt_const a v).prodMk h3
  have h5 := h4.unique (hd.comp v ((hasFDerivAt_const a v).prodMk (hasFDerivAt_id v)))
  have h6 := (hasFDerivAt_fst (𝕜 := ℝ) (p := roundOff (a, v))).comp (a, v) hd
  have h7 := h6.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := ((a, v) : ℂ × ℂ)))
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, z⟩ hxz
  have hx : x = 0 := by
    have h8 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (x, z)) h7
    simp only [ContinuousLinearMap.comp_apply, hxz] at h8
    simpa using h8.symm
  subst hx
  have h8 : discFactor l ρ • z + (-(2 * l / (1 + ρ) ^ 2) * (2 * inner ℝ v z)) • v = 0 := by
    have h9 := congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => (L z).2) h5
    have h10 : (fderiv ℝ roundOff (a, v) (0, z)).2 = 0 := by rw [hxz]; rfl
    have h11 : (-(2 * l / (1 + ρ) ^ 2) • (2 • innerSL ℝ v)) z =
        -(2 * l / (1 + ρ) ^ 2) * (2 * inner ℝ v z) := by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
    rw [← h11]
    exact h9.trans h10
  have hm := discFactor_pos hl0 hl1 hρ0
  have h9 : (discFactor l ρ - 4 * l * ρ / (1 + ρ) ^ 2) * inner ℝ v z = 0 := by
    have h10 := congrArg (fun w : ℂ => inner ℝ v w) h8
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, ← hρ] at h10
    rw [← h10]
    ring
  have h10 : 0 < discFactor l ρ - 4 * l * ρ / (1 + ρ) ^ 2 := by
    have h11 : discFactor l ρ - 4 * l * ρ / (1 + ρ) ^ 2 =
        1 - l + 2 * l * (1 - ρ) / (1 + ρ) ^ 2 := by
      rw [discFactor]
      field_simp
      ring
    rw [h11]
    have h12 : 0 ≤ 2 * l * (1 - ρ) / (1 + ρ) ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    rcases hl1.lt_or_eq with h | h
    · linarith
    · have h13 : ρ < 1 := by
        refine hρ1.lt_of_ne fun e => hq1 ⟨?_, ?_⟩
        · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h)
        · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact e)
      rw [h]
      have : 0 < 2 * 1 * (1 - ρ) / (1 + ρ) ^ 2 :=
        div_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
      linarith
  rw [(mul_eq_zero.1 h9).resolve_left h10.ne', mul_zero, mul_zero, zero_smul, add_zero,
    smul_eq_zero] at h8
  rw [h8.resolve_left hm.ne']
  rfl

/-- The map carries the bidisc into itself. -/
theorem mapsTo_roundOff : MapsTo roundOff bidisc bidisc := by
  intro q hq
  have h := mem_bidisc.1 hq
  refine mem_bidisc.2 ⟨h.1, ?_⟩
  rw [norm_roundOff h.1]
  refine ((strictMonoOn_radial (sq_nonneg ‖q.1‖) (pow_le_one₀ (norm_nonneg _) h.1)).monotoneOn
    ⟨norm_nonneg _, h.2⟩ ⟨zero_le_one, le_rfl⟩ h.2).trans_eq ?_
  rw [discFactor]
  ring

/-- The bidisc is compact. -/
theorem isCompact_bidisc : IsCompact bidisc :=
  (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)

/-- The inverse of `roundOff` on the bidisc. -/
def unround : ℂ × ℂ → ℂ × ℂ :=
  invFunOn roundOff bidisc

/-- The inverse goes to the bidisc. -/
theorem unround_mem {q : ℂ × ℂ} (hq : q ∈ bidisc) : unround q ∈ bidisc :=
  invFunOn_mem (surjOn_roundOff hq)

/-- The map after its inverse. -/
theorem roundOff_unround {q : ℂ × ℂ} (hq : q ∈ bidisc) : roundOff (unround q) = q :=
  invFunOn_eq (surjOn_roundOff hq)

/-- The inverse after the map. -/
theorem unround_roundOff {q : ℂ × ℂ} (hq : q ∈ bidisc) : unround (roundOff q) = q :=
  injOn_roundOff.leftInvOn_invFunOn hq

/-- The inverse keeps the first coordinate. -/
theorem fst_unround {q : ℂ × ℂ} (hq : q ∈ bidisc) : (unround q).1 = q.1 := by
  have h : (roundOff (unround q)).1 = q.1 := by rw [roundOff_unround hq]
  exact h

/-- The inverse is continuous. -/
theorem continuousOn_unround : ContinuousOn unround bidisc := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨roundOff '' (C ∩ bidisc), ?_, ?_⟩
  · exact ((isCompact_bidisc.inter_left hC).image contDiff_roundOff.continuous).isClosed
  · ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨unround q, ⟨h1, unround_mem h2⟩, roundOff_unround h2⟩, h2⟩
    · rintro ⟨⟨p, ⟨h1, h2⟩, rfl⟩, h3⟩
      exact ⟨by rwa [mem_preimage, unround_roundOff h2], h3⟩

/-- Off the torus `‖a‖ = ‖b‖ = 1` the map `unround` is the restriction of a local
diffeomorphism. -/
theorem exists_ambient_unround {q : ℂ × ℂ} (hq : q ∈ bidisc) (hq1 : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    ∃ L : ℂ × ℂ → ℂ × ℂ, ContDiffAt ℝ ∞ L q ∧ Injective (fderiv ℝ L q) ∧
      ∀ᶠ z in 𝓝[bidisc] q, unround z = L z := by
  have h1 : ¬(‖(unround q).1‖ = 1 ∧ ‖(unround q).2‖ = 1) := by
    rintro ⟨h1, h2⟩
    refine hq1 ?_
    have h3 := norm_roundOff h1.le
    rw [roundOff_unround hq, h1, h2, discFactor] at h3
    exact ⟨by rw [← fst_unround hq, h1], by rw [h3]; norm_num⟩
  obtain ⟨L, hL, hLi, hl, -⟩ := exists_smoothLocalInverse contDiff_roundOff.contDiffAt
    (injective_fderiv_roundOff (unround_mem hq) h1)
  rw [roundOff_unround hq] at hL hLi
  refine ⟨L, hL, hLi, ?_⟩
  filter_upwards [(continuousOn_unround q hq).eventually hl, self_mem_nhdsWithin] with z h2 h3
  rw [← h2, roundOff_unround h3]

end FurtherNotions.RelativeHandlebody.Rounding

end
