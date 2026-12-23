/-
Winding numbers of flows on drawn codes.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.WindingNumber
import Canon.Lemmas.Links2.Winding.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Winding numbers of flows on drawn codes

A flow on a code drawn in the plane is a cycle of arcs of the complex plane.  Its winding number as
a flow is the integer nearest to a sum of integrals of `dw / (w - q)` divided by `2πi`.  This is the
winding number of the cycle: the sum of the official winding numbers of its arcs, with the weights
of the flow.

## Main definitions and results

* `Published.Links.WindingNumber.arc`: the arcs of a drawing, as paths that miss a point.
* `Published.Links.WindingNumber.windingNumber_eq`: the winding number of a flow.
-/

open Asymptotics Filter Set Topology
open scoped unitInterval

noncomputable section

namespace Published.Links.WindingNumber

variable {P : Diagram.RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The arc that starts at the dart `d`, on the unit interval, as an arc that misses the point
`q`. -/
def arc {q : ℂ} {d : P.Dart} (h : o.out d = true ∧ q ∉ A.arcSet d) : C(I, {w : ℂ // w ≠ q}) where
  toFun t := ⟨A.curve (A.comp d) (A.par d + t * A.step d), fun e => h.2 <| e ▸
    Diagram.RawPD.ComplexDrawing.curve_mem_arcSet ⟨mul_nonneg t.2.1 (A.step_pos d h.1).le,
      mul_le_of_le_one_left (A.step_pos d h.1).le t.2.2⟩⟩
  continuous_toFun := by
    have := A.continuous_curve (A.comp d)
    fun_prop

variable {A}

/-- The winding number of an arc of the drawing is the imaginary part of the integral of
`dw / (w - q)`, divided by `2π`. -/
theorem windingNumber_arc {q : ℂ} {d : P.Dart} (h : o.out d = true ∧ q ∉ A.arcSet d) :
    Published2.Winding.windingNumber q (arc A h) = (A.arcIntegral d q).im / (2 * Real.pi) := by
  have hs := (A.step_pos d h.1).le
  have hγ := A.continuous_curve (A.comp d)
  have hγ' := A.continuous_velocity (A.comp d)
  have hmem : ∀ t : I, ∀ s ∈ uIcc (A.par d) (A.par d + t * A.step d),
      A.curve (A.comp d) s ≠ q := fun t s hst e => by
    refine h.2 (e ▸ mem_image_of_mem _ ?_)
    rw [uIcc_of_le (by linarith)]
    rw [uIcc_of_le (by linarith [mul_nonneg t.2.1 hs])] at hst
    exact ⟨hst.1, by linarith [hst.2, mul_le_of_le_one_left hs t.2.2]⟩
  have hne : A.curve (A.comp d) (A.par d) - q ≠ 0 := sub_ne_zero.2 (hmem 0 _ left_mem_uIcc)
  let ℓ : I → ℂ := fun t => Complex.log (A.curve (A.comp d) (A.par d) - q) +
    ∫ s in A.par d..A.par d + t * A.step d, A.velocity (A.comp d) s / (A.curve (A.comp d) s - q)
  have hℓ : Continuous ℓ := continuous_const.add <| continuous_iff_continuousAt.2 fun t =>
    (LogIntegral.hasDerivAt_integral hγ hγ' (hmem t)).continuousAt.comp
      (f := fun t : I => A.par d + t * A.step d) (by fun_prop)
  have he : ∀ t, Complex.exp (ℓ t) = arc A h t - q := fun t => by
    rw [Complex.exp_add, Complex.exp_log hne, mul_comm]
    exact LogIntegral.exp_integral_mul (A.hasDerivAt (A.comp d)) hγ' (hmem t)
  rw [Published2.Winding.windingNumber_eq_of_exp hℓ he]
  simp [ℓ, Diagram.RawPD.ComplexDrawing.arcIntegral]

/-- The integral of `dw / (w - q)` along an arc through `q` does not exist, and counts as zero. -/
theorem arcIntegral_eq_zero {q : ℂ} {d : P.Dart} (ho : o.out d = true) (hq : q ∈ A.arcSet d) :
    A.arcIntegral d q = 0 := by
  obtain ⟨c, hc, rfl⟩ := hq
  have hs := A.step_pos d ho
  refine intervalIntegral.integral_undef <|
    not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := c) ?_ (by linarith) hc
  have hγ := A.hasDerivAt (A.comp d) c
  have hv := A.velocity_ne_zero (A.comp d) c
  have h1 := (hγ.isBigO_sub.mono nhdsWithin_le_nhds).inv_rev
    ((hγ.eventually_ne hv (c := A.curve (A.comp d) c)).mono fun x hx h =>
      absurd (sub_eq_zero.1 h) hx)
  have h2 : (fun _ => (1 : ℝ)) =O[𝓝[≠] c] A.velocity (A.comp d) :=
    (isBigO_const_left_iff_pos_le_norm one_ne_zero).2 ⟨_, half_pos (norm_pos_iff.2 hv),
      (((A.continuous_velocity (A.comp d)).norm.tendsto c).eventually
        (le_mem_nhds (half_lt_self (norm_pos_iff.2 hv)))).filter_mono nhdsWithin_le_nhds⟩
  simpa [div_eq_mul_inv] using h2.mul h1

open scoped Classical in
/-- The sum of the winding numbers of the arcs with the weights `z` is the winding sum of the
drawing, divided by `2πi`, up to its imaginary part. -/
theorem sum_windingNumber_arc (z : P.Dart → ℤ) (q : ℂ) :
    ∑ d, (if h : o.out d = true ∧ q ∉ A.arcSet d then
      z d * Published2.Winding.windingNumber q (arc A h) else 0) =
      (A.windingSum z q / (2 * Real.pi * Complex.I)).re := by
  have hre (w : ℂ) : (w / (2 * Real.pi * Complex.I)).re = w.im / (2 * Real.pi) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, div_mul_eq_div_div_swap, Complex.div_I,
      Complex.div_ofReal_re]
    simp
  rw [hre, Diagram.RawPD.ComplexDrawing.windingSum, Complex.im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases ho : o.out d = true
  · by_cases hd : q ∈ A.arcSet d
    · simp [hd, arcIntegral_eq_zero ho hd]
    · rw [dif_pos ⟨ho, hd⟩, if_pos ho, windingNumber_arc, ← Complex.ofReal_intCast,
        Complex.im_ofReal_mul, mul_div_assoc]
  · simp [ho]

open scoped Classical in
/-- **Winding numbers of drawn codes.**  For all weights `z` on the darts of a drawn code and all
points `q`, the number `Diagram.RawPD.ComplexDrawing.windingNumber` is the integer nearest to the
sum of the official winding numbers of the arcs that miss `q`, with these weights. -/
theorem windingNumber_eq_round (z : P.Dart → ℤ) (q : ℂ) :
    A.windingNumber z q = round (∑ d, if h : o.out d = true ∧ q ∉ A.arcSet d then
      z d * Published2.Winding.windingNumber q (arc A h) else 0) := by
  rw [sum_windingNumber_arc, Diagram.RawPD.ComplexDrawing.windingNumber]

open scoped Classical in
/-- **The winding number of a flow on a drawn code.**  If the weights `z` form a flow, so that the
arcs with these weights form a cycle, then `Diagram.RawPD.ComplexDrawing.windingNumber` is equal to
the sum of the official winding numbers of the arcs with these weights, at every point `q` off the
arcs that carry the flow. -/
theorem windingNumber_eq {z : P.Dart → ℤ} (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {q : ℂ}
    (hq : ∀ d, o.out d = true → z d ≠ 0 → q ∉ A.arcSet d) :
    (A.windingNumber z q : ℝ) = ∑ d, if h : o.out d = true ∧ q ∉ A.arcSet d then
      z d * Published2.Winding.windingNumber q (arc A h) else 0 := by
  rw [sum_windingNumber_arc, Diagram.RawPD.ComplexDrawing.windingSum_eq_windingNumber hz hc hq,
    mul_div_cancel_right₀ _ (by simp [Real.pi_ne_zero]), Complex.intCast_re]

end Published.Links.WindingNumber
