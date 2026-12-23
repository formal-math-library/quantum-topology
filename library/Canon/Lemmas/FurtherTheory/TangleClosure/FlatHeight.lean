/-
Changes of the height that are flat at the whole heights.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Flattening the height

A flattening is an increasing smooth bijection of the line that commutes with the whole
translations and begins at `0` like the double exponential `exp (-exp (1 / x))`.  The point of the
double exponential `E` is that `E y = k E x` has the solution `y = x / (1 + x log (1 - G x log k))`
with `G x = exp (-1 / x)`, which is smooth in `x` and `k > 0` up to `x = 0` and agrees there with
`x` to infinite order.

## Main definitions

* `FurtherTheory.TangleClosure.flatExp`: the double exponential.
* `FurtherTheory.TangleClosure.flatScale`: the solution `y`.
* `FurtherTheory.TangleClosure.IsFlattening`: flattenings.

## Main results

* `FurtherTheory.TangleClosure.flatExp_flatScale`: the solution.
* `FurtherTheory.TangleClosure.exists_isFlattening`: there are flattenings that change the height
  only close to the whole heights.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

/-- The double exponential `exp (-exp (1 / x))`, zero for `x ≤ 0`. -/
def flatExp (x : ℝ) : ℝ := expNegInvGlue (expNegInvGlue x)

/-- The double exponential is smooth. -/
theorem contDiff_flatExp : ContDiff ℝ ∞ flatExp :=
  expNegInvGlue.contDiff.comp expNegInvGlue.contDiff

/-- The double exponential vanishes up to zero. -/
theorem flatExp_of_nonpos {x : ℝ} (h : x ≤ 0) : flatExp x = 0 := by
  rw [flatExp, expNegInvGlue.zero_of_nonpos h, expNegInvGlue.zero]

/-- The double exponential is positive beyond zero. -/
theorem flatExp_pos {x : ℝ} (h : 0 < x) : 0 < flatExp x :=
  expNegInvGlue.pos_of_pos (expNegInvGlue.pos_of_pos h)

/-- The single exponential at a positive number. -/
theorem expNegInvGlue_of_pos {x : ℝ} (h : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  rw [expNegInvGlue, if_neg (not_le.2 h)]

/-- The single exponential lies below the identity. -/
theorem expNegInvGlue_lt {x : ℝ} (h : 0 < x) : expNegInvGlue x < x := by
  rw [expNegInvGlue_of_pos h, Real.exp_neg]
  refine inv_lt_of_inv_lt₀ h ?_
  linarith [Real.add_one_le_exp x⁻¹]

/-- The double exponential lies below the identity. -/
theorem flatExp_lt {x : ℝ} (h : 0 < x) : flatExp x < x :=
  (expNegInvGlue_lt (expNegInvGlue.pos_of_pos h)).trans (expNegInvGlue_lt h)

/-- The single exponential has a positive derivative beyond zero. -/
theorem exists_hasDerivAt_expNegInvGlue {x : ℝ} (h : 0 < x) :
    ∃ d > 0, HasDerivAt expNegInvGlue d x := by
  refine ⟨Real.exp (-x⁻¹) * (x ^ 2)⁻¹, by positivity, ?_⟩
  have hd : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    simpa using ((hasDerivAt_inv h.ne').neg).exp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with y hy using expNegInvGlue_of_pos hy

/-- The double exponential has a positive derivative beyond zero. -/
theorem exists_hasDerivAt_flatExp {x : ℝ} (h : 0 < x) : ∃ d > 0, HasDerivAt flatExp d x := by
  obtain ⟨d, hd, h1⟩ := exists_hasDerivAt_expNegInvGlue h
  obtain ⟨d', hd', h2⟩ := exists_hasDerivAt_expNegInvGlue (expNegInvGlue.pos_of_pos h)
  exact ⟨d' * d, mul_pos hd' hd, h2.comp x h1⟩

/-- The number at which the double exponential is `k` times its value at `x`. -/
def flatScale (k x : ℝ) : ℝ := x / (1 + x * Real.log (1 - expNegInvGlue x * Real.log k))

/-- Up to zero the number is `x` itself. -/
theorem flatScale_of_nonpos {k x : ℝ} (h : x ≤ 0) : flatScale k x = x := by
  rw [flatScale, expNegInvGlue.zero_of_nonpos h]
  simp

/-- **The double exponential at that number.** -/
theorem flatExp_flatScale {k x : ℝ} (hk : 0 < k) (hx : 0 < x)
    (h1 : 0 < 1 - expNegInvGlue x * Real.log k)
    (h2 : 0 < 1 + x * Real.log (1 - expNegInvGlue x * Real.log k)) :
    flatExp (flatScale k x) = k * flatExp x := by
  have hG := expNegInvGlue.pos_of_pos hx
  have hy : 0 < flatScale k x := div_pos hx h2
  have h3 : expNegInvGlue (flatScale k x) =
      expNegInvGlue x / (1 - expNegInvGlue x * Real.log k) := by
    rw [expNegInvGlue_of_pos hy]
    have : -(flatScale k x)⁻¹ = -x⁻¹ - Real.log (1 - expNegInvGlue x * Real.log k) := by
      rw [flatScale]
      field_simp
      ring
    rw [this, Real.exp_sub, Real.exp_log h1, ← expNegInvGlue_of_pos hx]
  have h4 : 0 < expNegInvGlue (flatScale k x) := expNegInvGlue.pos_of_pos hy
  rw [flatExp, expNegInvGlue_of_pos h4, h3, flatExp, expNegInvGlue_of_pos hG]
  have : -(expNegInvGlue x / (1 - expNegInvGlue x * Real.log k))⁻¹ =
      Real.log k + -(expNegInvGlue x)⁻¹ := by
    field_simp
    ring
  rw [this, Real.exp_add, Real.exp_log hk]

/-- The numbers that are not whole are dense. -/
theorem dense_ne_int : Dense {y : ℝ | ∀ k : ℤ, y ≠ k} := by
  refine ((Set.countable_range (fun k : ℤ => (k : ℝ))).dense_compl ℝ).mono ?_
  exact fun y (hy : y ∉ _) k hk => hy ⟨k, hk.symm⟩

/-- An increasing smooth bijection of the line that commutes with the whole translations and the
reflection, is the double exponential just above `0` and the identity at the distance `δ` from the
whole numbers. -/
structure IsFlattening (δ : ℝ) (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  add_int : ∀ (y : ℝ) (k : ℤ), θ (y + k) = θ y + k
  neg : ∀ y, θ (-y) = -θ y
  deriv_pos : ∀ y : ℝ, (∀ k : ℤ, y ≠ k) → 0 < deriv θ y
  eq_flat : ∃ ε > 0, ∀ x ∈ Icc 0 ε, θ x = flatExp x
  eq_self : ∀ y : ℝ, (∀ k : ℤ, δ ≤ |y - k|) → θ y = y

namespace IsFlattening

variable {δ : ℝ} {θ : ℝ → ℝ} (h : IsFlattening δ θ)
include h

/-- A flattening fixes the whole numbers. -/
theorem apply_int (k : ℤ) : θ k = k := by
  have h0 : θ 0 = 0 := by
    have := h.neg 0
    rw [neg_zero] at this
    linarith
  have := h.add_int 0 k
  rwa [zero_add, h0, zero_add] at this

/-- A flattening is increasing. -/
theorem strictMono : StrictMono θ := by
  have hd : Differentiable ℝ θ := h.contDiff.differentiable (by simp)
  have hnn : ∀ y, 0 ≤ deriv θ y := fun y => by
    have hcl : IsClosed {y | 0 ≤ deriv θ y} :=
      isClosed_le continuous_const (h.contDiff.continuous_deriv (by simp))
    exact hcl.closure_subset_iff.2 (fun y hy => (h.deriv_pos y hy).le) (dense_ne_int y)
  have hmono : Monotone θ := monotone_of_deriv_nonneg hd hnn
  intro a b hab
  refine lt_of_le_of_ne (hmono hab.le) fun he => ?_
  obtain ⟨y, hyk, hy⟩ := dense_ne_int.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  refine (h.deriv_pos y hyk).ne' ?_
  have hev : θ =ᶠ[𝓝 y] fun _ => θ a := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
    exact le_antisymm ((hmono hx.2.le).trans he.ge) (hmono hx.1.le)
  rw [hev.deriv_eq, deriv_const]

/-- A flattening is onto. -/
theorem surjective : Function.Surjective θ := by
  refine fun y => ?_
  have h1 : θ ⌊y⌋ ≤ y := (h.apply_int _).trans_le (Int.floor_le y)
  have h2 : y ≤ θ ((⌊y⌋ + 1 : ℤ) : ℝ) := by
    rw [h.apply_int]
    push_cast
    exact (Int.lt_floor_add_one y).le
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := ((⌊y⌋ : ℤ) : ℝ)) (b := ((⌊y⌋ + 1 : ℤ) : ℝ))
    (by push_cast; linarith) h.contDiff.continuous.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

/-- **The inverse of a flattening.** -/
theorem exists_inverse : ∃ η : ℝ → ℝ, (∀ y, η (θ y) = y) ∧ (∀ y, θ (η y) = y) ∧
    ∀ y : ℝ, (∀ k : ℤ, y ≠ k) → ContDiffAt ℝ ∞ η y := by
  obtain ⟨η, hη⟩ := h.surjective.hasRightInverse
  have hl : ∀ y, η (θ y) = y := fun y => h.strictMono.injective (hη _)
  have hmono : StrictMono η := fun a b hab => by
    rw [← h.strictMono.lt_iff_lt, hη, hη]
    exact hab
  have hc : Continuous η := hmono.monotone.continuous_of_surjective fun y => ⟨_, hl y⟩
  refine ⟨η, hl, hη, fun y hy => ?_⟩
  have hne : ∀ k : ℤ, η y ≠ k := fun k hk => hy k (by rw [← hη y, hk, h.apply_int])
  have hd : HasFDerivAt θ ((ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (deriv θ (η y)) (h.deriv_pos _ hne).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) (η y) :=
    (h.contDiff.differentiable (by simp) _).hasDerivAt.hasFDerivAt_equiv _
  have h1 := h.contDiff.contDiffAt.to_localInverse hd (by simp)
  rw [hη] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually
    (h.contDiff.contDiffAt.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse] with x hx
  rw [hη] at hx
  exact hx.symm

end IsFlattening

/-- The double exponential, blended into the identity before `δ`. -/
def flatRamp (δ x : ℝ) : ℝ := flatExp x + Real.smoothTransition (2 * x / δ - 1) * (x - flatExp x)

section Ramp

variable {δ x : ℝ}

/-- The blended function is smooth. -/
theorem contDiff_flatRamp (δ : ℝ) : ContDiff ℝ ∞ (flatRamp δ) :=
  contDiff_flatExp.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_flatExp))

/-- It is the double exponential up to half of `δ`. -/
theorem flatRamp_of_le (hδ : 0 < δ) (hx : x ≤ δ / 2) : flatRamp δ x = flatExp x := by
  rw [flatRamp, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
  rw [sub_nonpos, div_le_one hδ]
  linarith

/-- It is the identity from `δ` on. -/
theorem flatRamp_of_ge (hδ : 0 < δ) (hx : δ ≤ x) : flatRamp δ x = x := by
  rw [flatRamp, Real.smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

/-- It has a positive derivative beyond zero. -/
theorem deriv_flatRamp_pos (hδ : 0 < δ) (hx : 0 < x) : 0 < deriv (flatRamp δ) x := by
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_flatExp hx
  set b := Real.smoothTransition (2 * x / δ - 1) with hb
  have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
  have hin : HasDerivAt (fun y : ℝ => 2 * y / δ - 1) (2 / δ) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).div_const δ).sub_const 1
  have hs : HasDerivAt (fun y : ℝ => Real.smoothTransition (2 * y / δ - 1))
      (deriv Real.smoothTransition (2 * x / δ - 1) * (2 / δ)) x :=
    HasDerivAt.comp x ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt hin
  have hD := hd'.add (hs.mul ((hasDerivAt_id x).sub hd'))
  rw [show flatRamp δ = flatExp + (fun y : ℝ => Real.smoothTransition (2 * y / δ - 1)) *
    (id - flatExp) from rfl, hD.deriv]
  have h1 : 0 ≤ deriv Real.smoothTransition (2 * x / δ - 1) * (2 / δ) * (x - flatExp x) :=
    mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity))
      (by linarith [flatExp_lt hx])
  have h2 : 0 < d + b * (1 - d) := by
    rcases hb1.lt_or_eq with h | h
    · nlinarith [mul_pos (sub_pos.2 h) hd]
    · rw [h]; linarith
  show 0 < d + (deriv Real.smoothTransition (2 * x / δ - 1) * (2 / δ) * (id x - flatExp x) +
    b * (1 - d))
  simp only [id]
  linarith

end Ramp

/-- The blended function at both ends of each unit interval. -/
def flatHeight (δ y : ℝ) : ℝ :=
  ⌊y⌋ + flatRamp δ (Int.fract y) + (1 - Int.fract y) - flatRamp δ (1 - Int.fract y)

/-- Near a whole number the function is a difference of blended functions. -/
theorem flatHeight_eq {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (k : ℤ) {y : ℝ}
    (hy : |y - k| ≤ 1 / 2) : flatHeight δ y = k + flatRamp δ (y - k) - flatRamp δ (k - y) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have h0 : ∀ x ≤ (0 : ℝ), flatRamp δ x = 0 := fun x hx => by
    rw [flatRamp_of_le hδ (by linarith), flatExp_of_nonpos hx]
  rcases lt_or_ge y k with h | h
  · have hf : ⌊y⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : Int.fract y = y - k + 1 := by
      rw [Int.fract, hf]
      push_cast
      ring
    rw [flatHeight, hf, hfr, flatRamp_of_ge hδ (by linarith), h0 _ (by linarith : y - k ≤ 0)]
    push_cast
    ring_nf
  · have hf : ⌊y⌋ = k := Int.floor_eq_iff.2 ⟨h, by linarith⟩
    have hfr : Int.fract y = y - k := by rw [Int.fract, hf]
    rw [flatHeight, hf, hfr, flatRamp_of_ge hδ (by linarith : δ ≤ 1 - (y - k)),
      h0 _ (by linarith : k - y ≤ 0)]
    ring

/-- **There are flattenings that change the height only close to the whole heights.** -/
theorem exists_isFlattening {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) : ∃ θ, IsFlattening δ θ := by
  have hadd : ∀ y (k : ℤ), flatHeight δ (y + k) = flatHeight δ y + k := fun y k => by
    rw [flatHeight, flatHeight, Int.fract_add_intCast, Int.floor_add_intCast]
    push_cast
    ring
  have hround : ∀ y : ℝ, |y - round y| ≤ 1 / 2 := abs_sub_round
  have hfl : ∀ y : ℝ, 0 < Int.fract y → ∀ᶠ x in 𝓝 y, flatHeight δ x =
      ⌊y⌋ + flatRamp δ (x - ⌊y⌋) + (1 - (x - ⌊y⌋)) - flatRamp δ (1 - (x - ⌊y⌋)) := fun y hy => by
    filter_upwards [Ioo_mem_nhds (show (⌊y⌋ : ℝ) < y by linarith [Int.self_sub_floor y])
      (Int.lt_floor_add_one y)] with x hx
    have hx' : ⌊x⌋ = ⌊y⌋ := Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩
    rw [flatHeight, Int.fract, hx']
  refine ⟨flatHeight δ, contDiff_iff_contDiffAt.2 fun y => ?_, hadd, fun y => ?_, fun y hy => ?_,
    ⟨δ / 2, by linarith, fun x hx => ?_⟩, fun y hy => ?_⟩
  · rcases (Int.fract_nonneg y).eq_or_lt with hf | hf
    · have hy : y = ⌊y⌋ := by linarith [Int.self_sub_floor y]
      have hc := contDiff_flatRamp δ
      have hsm : ContDiff ℝ ∞ fun x : ℝ => ⌊y⌋ + flatRamp δ (x - ⌊y⌋) - flatRamp δ (⌊y⌋ - x) :=
        (contDiff_const.add (hc.comp (contDiff_id.sub contDiff_const))).sub
          (hc.comp (contDiff_const.sub contDiff_id))
      refine hsm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show y - 1 / 2 < y by linarith)
        (show y < y + 1 / 2 by linarith)] with x hx
      exact flatHeight_eq hδ hδ' _ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · have hc := contDiff_flatRamp δ
      have hsm : ContDiff ℝ ∞ fun x : ℝ =>
          ⌊y⌋ + flatRamp δ (x - ⌊y⌋) + (1 - (x - ⌊y⌋)) - flatRamp δ (1 - (x - ⌊y⌋)) :=
        ((contDiff_const.add (hc.comp (contDiff_id.sub contDiff_const))).add
          (contDiff_const.sub (contDiff_id.sub contDiff_const))).sub
          (hc.comp (contDiff_const.sub (contDiff_id.sub contDiff_const)))
      exact hsm.contDiffAt.congr_of_eventuallyEq (hfl y hf)
  · have h1 := flatHeight_eq hδ hδ' _ (hround y)
    have h2 := flatHeight_eq hδ hδ' (-round y) (y := -y) (by
      push_cast
      rw [← abs_neg]
      simpa [neg_add_eq_sub, abs_sub_comm] using hround y)
    rw [h1, h2]
    push_cast
    ring_nf
  · have hf : 0 < Int.fract y := (Int.fract_nonneg y).lt_of_ne fun h => hy ⌊y⌋ (by
      linarith [Int.self_sub_floor y])
    have hf1 := Int.fract_lt_one y
    have hd : ∀ x, HasDerivAt (flatRamp δ) (deriv (flatRamp δ) x) x := fun x =>
      ((contDiff_flatRamp δ).differentiable (by simp) x).hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => x - ⌊y⌋) 1 y := (hasDerivAt_id y).sub_const _
    have h2 : HasDerivAt (fun x : ℝ => 1 - (x - ⌊y⌋)) (-1) y := h1.const_sub 1
    have h3 := ((((hd (y - ⌊y⌋)).comp y h1).const_add (⌊y⌋ : ℝ)).add h2).sub
      ((hd (1 - (y - ⌊y⌋))).comp y h2)
    have h4 := (h3.congr_of_eventuallyEq (hfl y hf)).deriv
    rw [h4, Int.self_sub_floor]
    have hone : ∀ x, δ < x → deriv (flatRamp δ) x = 1 := fun x hx => by
      have : flatRamp δ =ᶠ[𝓝 x] id := by
        filter_upwards [Ioi_mem_nhds hx] with z hz using flatRamp_of_ge hδ (le_of_lt hz)
      rw [this.deriv_eq, deriv_id]
    rcases lt_or_ge δ (Int.fract y) with h | h
    · have := deriv_flatRamp_pos hδ (show 0 < 1 - Int.fract y by linarith)
      rw [hone _ h]
      linarith
    · have := deriv_flatRamp_pos hδ hf
      rw [hone _ (show δ < 1 - Int.fract y by linarith)]
      linarith
  · have := flatHeight_eq hδ hδ' 0 (y := x) (by
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hx.1]
      linarith [hx.2])
    rw [this, Int.cast_zero, sub_zero, zero_sub, zero_add, flatRamp_of_le hδ hx.2,
      flatRamp_of_le hδ (by linarith [hx.1]), flatExp_of_nonpos (by linarith [hx.1] : -x ≤ 0),
      sub_zero]
  · have h1 := hy ⌊y⌋
    have h2 := hy (⌊y⌋ + 1)
    have hf1 := Int.fract_lt_one y
    rw [Int.self_sub_floor, Int.abs_fract] at h1
    push_cast at h2
    rw [← sub_sub, Int.self_sub_floor, abs_sub_comm, abs_of_nonneg (by linarith)] at h2
    rw [flatHeight, flatRamp_of_ge hδ h1, flatRamp_of_ge hδ h2]
    linarith [Int.floor_add_fract y]

end TangleClosure

end FurtherTheory

end
