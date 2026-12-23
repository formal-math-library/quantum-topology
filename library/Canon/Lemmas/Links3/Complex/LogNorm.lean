/-
The two-form `dd^c log ‖v‖²` of a holomorphic vector function.
-/
import Canon.Lemmas.Links3.Complex.NormSq
import Canon.Lemmas.Links3.Complex.Pluriharmonic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The logarithm of the norm of a holomorphic vector function

## Main results

* `Published3.ComplexForm.ddc_log_norm_sq_smul`: the two-form `dd^c log ‖v‖²` does not change when
  `v` is multiplied by a holomorphic function without zeros.
* `Published3.ComplexForm.ddc_log_norm_sq_comp`: the two-form in terms of the derivative of `v`.
* `Published3.ComplexForm.ddc_log_norm_sq_line`: the two-form of the vector function `(1, z)`.
-/

open Manifold Filter
open scoped Manifold ContDiff Topology InnerProductSpace ComplexConjugate
open Complex (I)

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A holomorphic map is twice continuously differentiable over the real numbers. -/
theorem contMDiffAt_real_two {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace E' Y] {f : X → Y} {x : X}
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f x :=
  (contMDiffAt_real h).of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞)

attribute [local instance] InnerProductSpace.complexToReal in
/-- The logarithm of the square of the norm of a smooth vector function without zeros is smooth. -/
theorem contMDiffAt_log_norm_sq {v : X → V} {x : X} {n : ℕ∞ω}
    (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) n v x) (h0 : v x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (fun y => Real.log (‖v y‖ ^ 2)) x := by
  have h : ContDiffAt ℝ n (fun z : V => Real.log (‖z‖ ^ 2)) (v x) :=
    (contDiff_norm_sq ℝ).contDiffAt.log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  exact h.contMDiffAt.comp x hv

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- The operator `dd^c` commutes with multiplication by a real number. -/
theorem ddc_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ) (φ : X → W) :
    ddc E (c • φ) = c • ddc E φ := by
  have h : dc (ofFunction (c • φ)) = c • dc (ofFunction (E := E) φ) := by
    have h₁ : scaleArguments I (ofFunction (E := E) (c • φ)) =
        c • scaleArguments I (ofFunction (E := E) φ) := rfl
    rw [dc, h₁, Manifold.extDeriv_smul]
    rfl
  exact (congrArg (Manifold.extDeriv 𝓘(ℝ, E)) h).trans (Manifold.extDeriv_smul c _)

/-- **The two-form `dd^c log ‖v‖²` depends only on the lines**: it does not change when the vectors
are multiplied by a holomorphic function without zeros. -/
theorem ddc_log_norm_sq_smul {f : X → ℂ} {v : X → V} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) (hf0 : f x ≠ 0)
    (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 2 v x) (hv0 : v x ≠ 0) :
    ddc E (fun y => Real.log (‖f y • v y‖ ^ 2)) x = ddc E (fun y => Real.log (‖v y‖ ^ 2)) x := by
  have h₁ : (fun y => Real.log (‖f y • v y‖ ^ 2)) =ᶠ[𝓝 x]
      (fun y => Real.log (‖f y‖ ^ 2)) + fun y => Real.log (‖v y‖ ^ 2) := by
    filter_upwards [hf.continuousAt.eventually_ne hf0, hv.continuousAt.eventually_ne hv0]
      with y hy hy'
    rw [norm_smul, mul_pow]
    exact Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hy'))
  rw [ddc_congr h₁, ddc_add (contMDiffAt_log_norm_sq (contMDiffAt_real_two hf) hf0)
    (contMDiffAt_log_norm_sq hv hv0), ddc_log_norm_comp hf hf0]
  exact zero_add _

/-- **The two-form `dd^c log ‖v‖²` in terms of the derivative** `D` of the vector function. -/
theorem ddc_log_norm_sq_comp {v : X → V} {x : X} (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (h0 : v x ≠ 0) {D : E →L[ℂ] V} (hD : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, V) v x D) (a b : E) :
    ddc E (fun y => Real.log (‖v y‖ ^ 2)) x ![a, b] =
      4 * (⟪D a, D b⟫_ℂ).im / ‖v x‖ ^ 2 - 4 * (⟪D a, v x⟫_ℂ * ⟪v x, D b⟫_ℂ).im / ‖v x‖ ^ 4 := by
  refine Eq.trans ?_ (ddc_log_norm_sq h0 (D a) (D b))
  refine (DFunLike.congr_fun (ddc_comp hv (φ := fun w : V => Real.log (‖w‖ ^ 2))
    (contMDiffAt_log_norm_sq (v := id) contMDiffAt_id h0)) ![a, b]).trans
      (congrArg (ddc V (fun w : V => Real.log (‖w‖ ^ 2)) (v x)) (funext fun i => ?_))
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) v x : E →L[ℝ] V) (![a, b] i) = _
  rw [(hasMFDerivAt_restrictScalars hD).mfderiv]
  fin_cases i <;> rfl

theorem line_ne_zero (z : ℂ) : !₂[(1 : ℂ), z] ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun v => v 0) h)

theorem contDiff_line : ContDiff ℂ ω fun z : ℂ => !₂[(1 : ℂ), z] := by
  refine (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 2 => ℂ).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

/-- **The projective line**: the two-form of the vector function `(1, z)`. -/
theorem ddc_log_norm_sq_line (z a b : ℂ) :
    ddc ℂ (fun z : ℂ => Real.log (‖!₂[(1 : ℂ), z]‖ ^ 2)) z ![a, b] =
      4 * (b * conj a).im / (1 + ‖z‖ ^ 2) ^ 2 := by
  let L : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) 1
  have hL : (fun z : ℂ => !₂[(1 : ℂ), z]) = fun z => L z + !₂[(1 : ℂ), 0] := by
    funext z
    ext i
    fin_cases i <;> simp [L]
  have hd : HasFDerivAt (fun z : ℂ => !₂[(1 : ℂ), z]) L z := by
    rw [hL]
    exact L.hasFDerivAt.add_const _
  refine (ddc_log_norm_sq_comp contDiff_line.contDiffAt.contMDiffAt (line_ne_zero z) hd.hasMFDerivAt
    a b).trans ?_
  have hn : ‖!₂[(1 : ℂ), z]‖ ^ 2 = 1 + ‖z‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have hn4 : ‖!₂[(1 : ℂ), z]‖ ^ 4 = (1 + ‖z‖ ^ 2) ^ 2 := by rw [← hn]; ring
  have h₁ : ⟪L a, L b⟫_ℂ = b * conj a := by simp [L, PiLp.inner_apply]
  have h₂ : ⟪L a, !₂[(1 : ℂ), z]⟫_ℂ = z * conj a := by simp [L, PiLp.inner_apply]
  have h₃ : ⟪!₂[(1 : ℂ), z], L b⟫_ℂ = b * conj z := by simp [L, PiLp.inner_apply]
  have h₄ : z * conj a * (b * conj z) = (‖z‖ ^ 2 : ℝ) * (b * conj a) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    ring
  rw [hn, hn4, h₁, h₂, h₃, h₄, Complex.im_ofReal_mul]
  have : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The two-form of a power of the norm of the vector function `(1, z)` at the point zero. -/
theorem ddc_log_norm_pow_line (n : ℕ) :
    ddc ℂ (fun z : ℂ => Real.log (‖!₂[(1 : ℂ), z]‖ ^ n)) 0 ![(1 : ℂ), I] = 2 * n := by
  have h : (fun z : ℂ => Real.log (‖!₂[(1 : ℂ), z]‖ ^ n)) =
      (n / 2 : ℝ) • fun z : ℂ => Real.log (‖!₂[(1 : ℂ), z]‖ ^ 2) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, Real.log_pow]
    push_cast
    ring
  rw [h, ddc_smul]
  refine (congrArg ((n / 2 : ℝ) * ·) (ddc_log_norm_sq_line 0 1 I)).trans ?_
  simp
  ring

end Published3.ComplexForm

end
