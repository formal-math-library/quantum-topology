/-
The curves of constant position in a double cover branched along a surface in `ℝ × S³`.
-/
import Canon.InstantonFloer.Cobordism
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Curves in the double cover

Away from the surface the line of a fixed point of the three-sphere lifts to a smooth curve in the
double cover `w² = ζ(t, x)`.

## Main results

* `SingularInstanton.exists_mem_doubleCover`: points of the double cover.
* `SingularInstanton.exists_curve_doubleCover`: the lift.
* `SingularInstanton.contDiffAt_succ_of_hasDerivAt`: curves whose velocity is smooth.
-/

open scoped Quaternion ContDiff Topology
open Filter

noncomputable section

namespace SingularInstanton

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {t₀ : ℝ} {x : ℍ[ℝ]}

/-- A curve whose velocity is `k` times differentiable is so once more. -/
theorem contDiffAt_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {k : ℕ} (h : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (f' t) t)
    (h' : ContDiffAt ℝ k f' t₀) : ContDiffAt ℝ (k + 1) f t₀ :=
  contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, h, fun _ ht => ht.hasFDerivAt⟩,
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.contDiffAt.comp t₀ h'⟩

/-- Over a point off the surface there is a point of the double cover. -/
theorem exists_mem_doubleCover (hζ : IsSurfaceFunctionOn S U ζ) (hx : ‖x‖ = 1) (hU : (t₀, x) ∈ U)
    (hS : (t₀, x) ∉ S) : ∃ w, (t₀, x, w) ∈ doubleCover U ζ ∧ w ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ t₀ x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  exact ⟨w, ⟨hx, hU, hw⟩, fun h0 => hS ((hζ.2.2.1 t₀ x hx hU).1 (by simp [← hw, h0]))⟩

/-- **The lift of a line.**  Away from the surface the line through a point of the three-sphere
lifts to a smooth curve in the double cover, whose velocity is the lift of `∂/∂t`. -/
theorem exists_curve_doubleCover (hζ : IsSurfaceFunctionOn S U ζ) (hx : ‖x‖ = 1) (hU : (t₀, x) ∈ U)
    (hS : (t₀, x) ∉ S) : ∃ w : ℝ → ℂ, ContDiffAt ℝ ∞ w t₀ ∧ ∀ᶠ t in 𝓝 t₀,
      (t, x, w t) ∈ doubleCover U ζ ∧
        HasDerivAt w (surfaceDeriv ζ (t, x) (Pi.single 0 1) / (2 * w t)) t := by
  obtain ⟨w₀, ⟨-, -, hw₀ : w₀ ^ 2 = ζ t₀ x⟩, hw0⟩ := exists_mem_doubleCover hζ hx hU hS
  have hζ0 : ζ t₀ x ≠ 0 := hw₀ ▸ pow_ne_zero 2 hw0
  have hUt : ∀ᶠ t in 𝓝 t₀, (t, x) ∈ U :=
    (hζ.1.preimage (continuous_id.prodMk continuous_const)).mem_nhds hU
  have hs : ContDiffAt ℝ ∞ (fun t => ζ t x) t₀ := by
    have hc : ContinuousAt (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) (t₀, x) :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (by simp [hx])).smul continuousAt_snd)
    have h1 := hζ.2.1.contDiffAt (((continuousAt_snd (p := (t₀, x))).eventually_ne
      (norm_ne_zero_iff.1 (by simp [hx]))).and (hc.eventually_mem (hζ.1.mem_nhds (by simpa [hx]))))
    simpa [Function.comp_def, hx] using
      h1.comp t₀ (f := fun t => (t, x)) (contDiff_id.prodMk contDiff_const).contDiffAt
  let w : ℝ → ℂ := fun t => w₀ * Complex.exp (Complex.log (ζ t x / ζ t₀ x) / 2)
  have hw : ContDiffAt ℝ ∞ w t₀ := contDiffAt_const.mul (((Complex.contDiffAt_log
    (by simp [div_self hζ0])).restrict_scalars ℝ).comp t₀ (hs.div_const _) |>.div_const _).cexp
  have hwt : ∀ᶠ t in 𝓝 t₀, w t ^ 2 = ζ t x := by
    filter_upwards [hs.continuousAt.eventually_ne hζ0] with t ht
    simp only [w]
    rw [mul_pow, hw₀, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (div_ne_zero ht hζ0), mul_div_cancel₀ _ hζ0]
  refine ⟨w, hw, ?_⟩
  filter_upwards [hUt, hwt.eventually_nhds, (hw.of_le (m := 1) (by simp)).eventually (by simp)]
    with t h1 h2 h3
  refine ⟨⟨hx, h1, h2.self_of_nhds⟩, ?_⟩
  have h4 : w t ≠ 0 := mul_ne_zero hw0 (Complex.exp_ne_zero _)
  have h5 : HasDerivAt w (deriv w t) t := (h3.differentiableAt (by simp)).hasDerivAt
  have h6 : HasDerivAt (fun t => ζ t x) (2 * w t * deriv w t) t := by
    simpa using (h5.pow 2).congr_of_eventuallyEq (h2.mono fun _ h => h.symm)
  convert! h5 using 1
  rw [div_eq_iff (mul_ne_zero two_ne_zero h4)]
  simp [surfaceDeriv, h6.deriv, mul_comm]

end SingularInstanton

end
