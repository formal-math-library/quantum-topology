/-
The cohomology of the flat connection `diag (i θ / 2, -i θ / 2) dt` on the circle.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleRotationTorsion
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The cohomology of a flat connection with holonomy on the circle

The covariant derivative complex of the `SU(2)`-connection `A = diag (i θ / 2, -i θ / 2) dt` on
the circle `ℝ / ℤ` (`Gauge.circleRotationConnection θ`) is read on the line: a function on the
circle is a function of period one of the angle `t`, and `d_A s = (s' + X s - s X) dt` with
`X = diag (i θ / 2, -i θ / 2)`.  In the parallel frame `Gauge.turnedFrame θ t` the equation
`s' + X s - s X = w` is solved by integrating the coordinates of `w`.

When `cos θ ≠ 1`, the closed functions are the constant multiples of `E₀ = suTwoFrame 0`, and
every form of degree one is the sum of a multiple of `E₀ dt` and of a covariant derivative;
the form `b E₀ dt` is a covariant derivative only for `b = 0`.  So the cohomology has rank one
in the degrees zero and one, with the bases of the classes of `a E₀` and of `b E₀ dt`.

* `Gauge.eq_sum_smul_turnedFrame_of_hasDerivAt`: the parallel functions on the line.
* `Gauge.exists_periodic_hasDerivAt`: the periodic solutions of `ζ' + X ζ - ζ X = w - b E₀`.
* `Gauge.exists_eq_smul_of_mem_ker_circleRotationConnection`: the closed functions.
* `Gauge.exists_covariantExtDeriv_eq_sub_circleForm`: the forms of degree one.
* `Gauge.exists_basis_circleRotationConnection`: the bases of the cohomology.
* `Gauge.exists_basis_isReidemeisterTorsion_circleRotationConnection`: the torsion in these
  bases.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

section Line

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector of the line with the coordinate `t` is `t` times the unit vector. -/
theorem toLp_const_eq_smul (t : ℝ) :
    (WithLp.toLp 2 fun _ : Fin 1 => t : EuclideanSpace ℝ (Fin 1)) =
      t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  ext i
  fin_cases i
  simp

/-- A function on the circle, pulled back to the line of vectors, is the function of the
coordinate. -/
theorem comp_proj_eq_comp_angle {α : Type*} (f : FlatTorus 1 → α) :
    f ∘ FlatTorus.proj = fun x : EuclideanSpace ℝ (Fin 1) => f (FlatTorus.angle (x 0)) := by
  funext x
  rw [Function.comp_apply, FlatTorus.angle_apply_zero]

/-- If the function `t ↦ f (angle t)` of the angle has the derivative `f'` at `t`, the function
`f` on the circle is differentiable at the point of angle `t`, with the derivative
`v ↦ v • f'`. -/
theorem mdifferentiableAt_of_hasDerivAt_comp_angle {f : FlatTorus 1 → V} {f' : V} {t : ℝ}
    (h : HasDerivAt (fun t => f (FlatTorus.angle t)) f' t) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, V) f (FlatTorus.angle t) ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡 1) 𝓘(ℝ, V) f (FlatTorus.angle t) v = v 0 • f' := by
  set z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => t with hz
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasDerivAt (fun t => f (FlatTorus.angle t)) f' (z 0) := h
  have hd : HasFDerivAt (f ∘ FlatTorus.proj)
      (((1 : ℝ →L[ℝ] ℝ).smulRight f').comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) z := by
    rw [comp_proj_eq_comp_angle]
    exact h2.hasFDerivAt.comp z h1
  obtain ⟨hmd, hmf⟩ := mdifferentiableAt_flatTorus_of_comp hd.differentiableAt
  refine ⟨hmd, fun v => (hmf v).trans ?_⟩
  rw [hd.fderiv]
  rfl

/-- If a function `f` on the circle is differentiable at the point of angle `t`, the function
`t ↦ f (angle t)` of the angle has a derivative at `t`: the derivative of `f` on the unit
vector. -/
theorem hasDerivAt_comp_angle {f : FlatTorus 1 → V} {t : ℝ}
    (h : MDifferentiableAt (𝓡 1) 𝓘(ℝ, V) f (FlatTorus.angle t)) :
    HasDerivAt (fun t => f (FlatTorus.angle t))
      (mfderiv (𝓡 1) 𝓘(ℝ, V) f (FlatTorus.angle t)
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) t := by
  set z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => t with hz
  have h1 : DifferentiableAt ℝ (f ∘ FlatTorus.proj) z := (FlatTorus.mdifferentiableAt_proj_iff f z).1 h
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, V) f (FlatTorus.proj z) = fderiv ℝ (f ∘ FlatTorus.proj) z :=
    FlatTorus.mfderiv_proj_eq_fderiv f z
  have h3 : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 fun _ : Fin 1 => t : EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) t := by
    have h4 := (hasDerivAt_id t).smul_const (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    rw [one_smul] at h4
    exact h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => toLp_const_eq_smul s)
  have h5 := h1.hasFDerivAt.comp_hasDerivAt t h3
  rw [← h2] at h5
  exact h5

/-- A function on the circle is smooth exactly when it is a smooth function of the angle. -/
theorem contMDiff_iff_contDiff_comp_angle (f : FlatTorus 1 → V) :
    ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ f ↔ ContDiff ℝ ∞ fun t => f (FlatTorus.angle t) := by
  rw [FlatTorus.contMDiff_iff_contDiff_comp_proj, comp_proj_eq_comp_angle]
  constructor
  · intro h
    have h1 : ContDiff ℝ ∞ fun t : ℝ =>
        t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
      contDiff_id.smul contDiff_const
    have e : (fun t => f (FlatTorus.angle t)) =
        (fun x : EuclideanSpace ℝ (Fin 1) => f (FlatTorus.angle (x 0))) ∘ fun t : ℝ =>
          t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
      funext t
      simp
    rw [e]
    exact h.comp h1
  · intro h
    exact h.comp (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

/-- A function of period one on the line is a function of the point of the circle. -/
theorem exists_eq_comp_angle {α : Type*} {g : ℝ → α} (hg : Function.Periodic g 1) :
    ∃ f : FlatTorus 1 → α, ∀ t, f (FlatTorus.angle t) = g t := by
  refine ⟨fun q => g (FlatTorus.lift q 0), fun t => ?_⟩
  obtain ⟨n, hn⟩ := FlatTorus.angle_eq_angle_iff.1
    (FlatTorus.angle_eq_proj_lift (FlatTorus.angle t))
  have h : FlatTorus.lift (FlatTorus.angle t) 0 = t - n * 1 := by linarith
  show g (FlatTorus.lift (FlatTorus.angle t) 0) = g t
  rw [h]
  exact hg.sub_int_mul_eq n

end Line

/-! ### The parallel frame on the line -/

/-- At the parameter zero the frame `turnedFrame θ t` is the frame `suTwoFrame`. -/
theorem turnedFrame_param_zero (θ : ℝ) (j : Fin 3) : turnedFrame θ 0 j = suTwoFrame j := by
  unfold turnedFrame
  rw [mul_zero, neg_zero, axisRotation_zero, rotatedFrame_one]

/-- The frame `turnedFrame θ t` is a smooth function of the parameter `t`. -/
theorem contDiff_turnedFrame (θ : ℝ) (j : Fin 3) : ContDiff ℝ ∞ fun t => turnedFrame θ t j := by
  have hm : ContDiff ℝ ∞ fun t : ℝ => θ * t := contDiff_const.mul contDiff_id
  have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (θ * t) := Real.contDiff_cos.comp hm
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (θ * t) := Real.contDiff_sin.comp hm
  have h0 : ContDiff ℝ ∞ fun t => turnedFrame θ t 0 := by
    rw [funext (turnedFrame_zero θ)]
    exact contDiff_const
  have h1 : ContDiff ℝ ∞ fun t => turnedFrame θ t 1 := by
    rw [funext (turnedFrame_one θ)]
    exact (hc.smul contDiff_const).add (hs.neg.smul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t => turnedFrame θ t 2 := by
    rw [funext (turnedFrame_two θ)]
    exact (hs.smul contDiff_const).add (hc.smul contDiff_const)
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- The coordinate of a function `f` along a vector of the frame `turnedFrame θ t` has the
derivative given by the covariant derivative `f' + X f - f X` of `f`, for
`X = diag (i θ / 2, -i θ / 2)`: the frame is parallel. -/
theorem hasDerivAt_negReTrace_turnedFrame_mul (θ : ℝ) (j : Fin 3)
    {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {f' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => negReTrace (turnedFrame θ t j * f t))
      (negReTrace (turnedFrame θ t j *
        (f' + (rotationGenerator θ * f t - f t * rotationGenerator θ)))) t := by
  have h1 := (hasDerivAt_turnedFrame θ j t).mul hf
  have h2 := (negReTrace : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have e : negReTrace ((turnedFrame θ t j * rotationGenerator θ -
        rotationGenerator θ * turnedFrame θ t j) * f t + turnedFrame θ t j * f') =
      negReTrace (turnedFrame θ t j *
        (f' + (rotationGenerator θ * f t - f t * rotationGenerator θ))) := by
    have e2 : (turnedFrame θ t j * rotationGenerator θ -
          rotationGenerator θ * turnedFrame θ t j) * f t + turnedFrame θ t j * f' =
        turnedFrame θ t j * (f' + (rotationGenerator θ * f t - f t * rotationGenerator θ)) +
          (turnedFrame θ t j * f t * rotationGenerator θ -
            rotationGenerator θ * (turnedFrame θ t j * f t)) := by
      simp only [mul_sub, sub_mul, mul_add, Matrix.mul_assoc]
      abel
    rw [e2, map_add, negReTrace_apply (_ - _), Matrix.trace_sub,
      Matrix.trace_mul_comm (turnedFrame θ t j * f t) (rotationGenerator θ), sub_self]
    simp
  rw [← e]
  exact h2

/-- **Parallel functions on the line.**  A function `f` on the line with values in the Lie
algebra of `SU(2)` and `f' = f X - X f`, for `X = diag (i θ / 2, -i θ / 2)`, is the combination
of the frame `turnedFrame θ t` whose constant coefficients are the coordinates of `f 0` in the
frame `suTwoFrame`. -/
theorem eq_sum_smul_turnedFrame_of_hasDerivAt (θ : ℝ) {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ t, f t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    (hd : ∀ t, HasDerivAt f (f t * rotationGenerator θ - rotationGenerator θ * f t) t) (t : ℝ) :
    f t = ∑ j, traceForm 2 (suTwoFrame j) (f 0) • turnedFrame θ t j := by
  have hconst : ∀ j, negReTrace (turnedFrame θ t j * f t) = negReTrace (turnedFrame θ 0 j * f 0) := by
    intro j
    have hz : ∀ s, HasDerivAt (fun t => negReTrace (turnedFrame θ t j * f t)) 0 s := by
      intro s
      have h := hasDerivAt_negReTrace_turnedFrame_mul θ j (hd s)
      have e : f s * rotationGenerator θ - rotationGenerator θ * f s +
          (rotationGenerator θ * f s - f s * rotationGenerator θ) = 0 := by abel
      rw [e, mul_zero, map_zero] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  conv_lhs => rw [eq_sum_traceForm_smul_turnedFrame θ t (hf t)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [traceForm_eq_negReTrace_mul, hconst j, turnedFrame_param_zero, traceForm_eq_negReTrace_mul]

/-- A function on the line with values in the Lie algebra of `SU(2)` and `f' = f X - X f`, for
`X = diag (i θ / 2, -i θ / 2)`, that vanishes at zero vanishes everywhere. -/
theorem eq_zero_of_hasDerivAt (θ : ℝ) {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ t, f t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    (hd : ∀ t, HasDerivAt f (f t * rotationGenerator θ - rotationGenerator θ * f t) t)
    (h0 : f 0 = 0) (t : ℝ) : f t = 0 := by
  rw [eq_sum_smul_turnedFrame_of_hasDerivAt θ hf hd t, h0]
  simp

/-- **Solving the equation in the parallel frame.**  For a smooth function `w` on the line with
values in the Lie algebra of `SU(2)` and initial coordinates `γ`, the function
`ζ t = ∑ j, (γ j + ∫₀ᵗ w_j) • turnedFrame θ t j`, where `w_j` is the coordinate of `w` along
the vector `j` of the frame, is smooth, has its values in the Lie algebra and satisfies
`ζ' + X ζ - ζ X = w` for `X = diag (i θ / 2, -i θ / 2)`. -/
theorem exists_hasDerivAt_add (θ : ℝ) {w : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hw : ContDiff ℝ ∞ w)
    (hwg : ∀ t, w t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    (γ : Fin 3 → ℝ) :
    ∃ ζ : ℝ → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ ζ ∧
      (∀ t, ζ t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
      (∀ t, HasDerivAt ζ (w t + (ζ t * rotationGenerator θ - rotationGenerator θ * ζ t)) t) ∧
      ζ 0 = ∑ j, γ j • suTwoFrame j ∧
      ζ 1 = ∑ j, (γ j + ∫ τ in (0 : ℝ)..1, traceForm 2 (turnedFrame θ τ j) (w τ)) •
        turnedFrame θ 1 j := by
  set u : Fin 3 → ℝ → ℝ := fun j t => negReTrace (turnedFrame θ t j * w t) with hu
  have hus : ∀ j, ContDiff ℝ ∞ (u j) := fun j =>
    (negReTrace : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ).contDiff.comp
      ((contDiff_turnedFrame θ j).mul hw)
  set c : Fin 3 → ℝ → ℝ := fun j t => γ j + ∫ τ in (0 : ℝ)..t, u j τ with hc
  have hcd : ∀ j t, HasDerivAt (c j) (u j t) t := fun j t =>
    ((hus j).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (γ j)
  have hcs : ∀ j, ContDiff ℝ ∞ (c j) := fun j => by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hcd j t).differentiableAt, ?_⟩
    rw [funext fun t => (hcd j t).deriv]
    exact hus j
  refine ⟨fun t => ∑ j, c j t • turnedFrame θ t j, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun j _ => (hcs j).smul (contDiff_turnedFrame θ j)
  · exact fun t => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (turnedFrame_mem_span θ t j)
  · intro t
    have h1 : HasDerivAt (fun t => ∑ j, c j t • turnedFrame θ t j)
        (∑ j, (c j t • (turnedFrame θ t j * rotationGenerator θ -
          rotationGenerator θ * turnedFrame θ t j) + u j t • turnedFrame θ t j)) t :=
      HasDerivAt.fun_sum fun j _ => (hcd j t).smul (hasDerivAt_turnedFrame θ j t)
    have e : ∑ j, (c j t • (turnedFrame θ t j * rotationGenerator θ -
          rotationGenerator θ * turnedFrame θ t j) + u j t • turnedFrame θ t j) =
        w t + ((∑ j, c j t • turnedFrame θ t j) * rotationGenerator θ -
          rotationGenerator θ * ∑ j, c j t • turnedFrame θ t j) := by
      have e1 : ∑ j, u j t • turnedFrame θ t j = w t :=
        (eq_sum_traceForm_smul_turnedFrame θ t (hwg t)).symm
      rw [Finset.sum_add_distrib, e1, add_comm]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_sub, smul_mul_assoc, mul_smul_comm,
        Finset.sum_sub_distrib]
    rw [← e]
    exact h1
  · simp only [hc, intervalIntegral.integral_same, add_zero, turnedFrame_param_zero]
  · rfl

/-- **Periodic solutions.**  Let `w` be a smooth function of period one on the line with values
in the Lie algebra of `SU(2)`, and let `cos θ ≠ 1`.  Then there are a number `b` and a smooth
function `ζ` of period one with values in the Lie algebra such that
`ζ' + X ζ - ζ X = w - b E₀`, for `X = diag (i θ / 2, -i θ / 2)` and `E₀ = suTwoFrame 0`: the
number `b` is the mean of the coordinate of `w` along `E₀`, and the initial value of `ζ` is
found by inverting `1 - R`, where `R` is the rotation of angle `θ` of the plane. -/
theorem exists_periodic_hasDerivAt {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    {w : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hw : ContDiff ℝ ∞ w)
    (hwg : ∀ t, w t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    (hper : Function.Periodic w 1) :
    ∃ (b : ℝ) (ζ : ℝ → Matrix (Fin 2) (Fin 2) ℂ), ContDiff ℝ ∞ ζ ∧
      (∀ t, ζ t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
      Function.Periodic ζ 1 ∧
      ∀ t, HasDerivAt ζ (w t - b • suTwoFrame 0 +
        (ζ t * rotationGenerator θ - rotationGenerator θ * ζ t)) t := by
  have hE : suTwoFrame 0 ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    Submodule.subset_span (suTwoFrame_mem_lieAlgebra 0)
  set b : ℝ := ∫ τ in (0 : ℝ)..1, traceForm 2 (suTwoFrame 0) (w τ) with hb
  set wb : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => w t - b • suTwoFrame 0 with hwb
  have hwbs : ContDiff ℝ ∞ wb := hw.sub contDiff_const
  have hwbg : ∀ t, wb t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    fun t => Submodule.sub_mem _ (hwg t) (Submodule.smul_mem _ _ hE)
  set V : Fin 3 → ℝ := fun j => ∫ τ in (0 : ℝ)..1, traceForm 2 (turnedFrame θ τ j) (wb τ)
    with hV
  have hV0 : V 0 = 0 := by
    have hcont : Continuous fun τ => traceForm 2 (suTwoFrame 0) (w τ) :=
      (negReTrace : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ).continuous.comp
        (continuous_const.mul hw.continuous)
    have e : ∀ τ, traceForm 2 (turnedFrame θ τ 0) (wb τ) =
        traceForm 2 (suTwoFrame 0) (w τ) - b := by
      intro τ
      rw [turnedFrame_zero, hwb]
      simp only [map_sub, map_smul, smul_eq_mul]
      rw [traceForm_eq_ite_of_neg_trace_eq suTwoFrame_orthonormal 0 0, if_pos rfl, mul_one]
    show ∫ τ in (0 : ℝ)..1, traceForm 2 (turnedFrame θ τ 0) (wb τ) = 0
    simp_rw [e]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [hb]
  have hD0 : 2 - 2 * Real.cos θ ≠ 0 := fun h => hθ (by linarith)
  set p : ℝ := ((1 - Real.cos θ) * V 1 + Real.sin θ * V 2) / (2 - 2 * Real.cos θ) with hp
  set q : ℝ := ((1 - Real.cos θ) * V 2 - Real.sin θ * V 1) / (2 - 2 * Real.cos θ) with hq
  obtain ⟨ζ, hζs, hζg, hζd, hζ0, hζ1⟩ :=
    exists_hasDerivAt_add θ hwbs hwbg ![0, p - V 1, q - V 2]
  have hs := Real.sin_sq_add_cos_sq θ
  have e1 : p * Real.cos θ + q * Real.sin θ = p - V 1 := by
    rw [hp, hq]
    field_simp
    linear_combination (-(V 1)) * hs
  have e2 : -(p * Real.sin θ) + q * Real.cos θ = q - V 2 := by
    rw [hp, hq]
    field_simp
    linear_combination (-(V 2)) * hs
  have hV' : ∀ j, ∫ τ in (0 : ℝ)..1, traceForm 2 (turnedFrame θ τ j) (wb τ) = V j :=
    fun _ => rfl
  have h10 : ζ 1 = ζ 0 := by
    rw [hζ1, hζ0, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hV', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [turnedFrame_zero, turnedFrame_one, turnedFrame_two, mul_one, hV0, sub_add_cancel,
      sub_add_cancel, ← e1, ← e2]
    clear_value p q V
    module
  have hperζ : Function.Periodic ζ 1 := by
    intro t
    have hΔ : ζ (t + 1) - ζ t = 0 := by
      refine eq_zero_of_hasDerivAt θ (f := fun t => ζ (t + 1) - ζ t)
        (fun t => Submodule.sub_mem _ (hζg _) (hζg _)) (fun t => ?_) ?_ t
      · have h1 := (hζd (t + 1)).comp_add_const t 1
        have h2 : HasDerivAt (fun t => ζ (t + 1) - ζ t)
            (wb (t + 1) + (ζ (t + 1) * rotationGenerator θ - rotationGenerator θ * ζ (t + 1)) -
              (wb t + (ζ t * rotationGenerator θ - rotationGenerator θ * ζ t))) t :=
          h1.sub (hζd t)
        have hwbper : wb (t + 1) = wb t := by
          simp only [hwb, hper t]
        have e : wb (t + 1) +
              (ζ (t + 1) * rotationGenerator θ - rotationGenerator θ * ζ (t + 1)) -
              (wb t + (ζ t * rotationGenerator θ - rotationGenerator θ * ζ t)) =
            (ζ (t + 1) - ζ t) * rotationGenerator θ -
              rotationGenerator θ * (ζ (t + 1) - ζ t) := by
          rw [hwbper]
          simp only [sub_mul, mul_sub]
          abel
        rw [e] at h2
        exact h2
      · show ζ (0 + 1) - ζ 0 = 0
        rw [zero_add, h10, sub_self]
    exact sub_eq_zero.1 hΔ
  exact ⟨b, ζ, hζs, hζg, hperζ, hζd⟩

/-! ### The covariant derivative complex on the line -/

/-- **The covariant derivative of a function.**  For the connection
`A = diag (i θ / 2, -i θ / 2) dt` and a function `s` on the circle that is a differentiable
function of the angle, `d_A s = (s' + X s - s X) dt` with `X = diag (i θ / 2, -i θ / 2)`. -/
theorem covariantExtDeriv_circleRotationConnection_apply (θ : ℝ)
    {s : FlatTorus 1 → Matrix (Fin 2) (Fin 2) ℂ} {s' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h : HasDerivAt (fun t => s (FlatTorus.angle t)) s' t) (v : EuclideanSpace ℝ (Fin 1)) :
    (circleRotationConnection θ).covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0) (s y))
        (FlatTorus.angle t) ![v] =
      v 0 • (s' + (rotationGenerator θ * s (FlatTorus.angle t) -
        s (FlatTorus.angle t) * rotationGenerator θ)) := by
  obtain ⟨hmd, hmf⟩ := mdifferentiableAt_of_hasDerivAt_comp_angle h
  refine (Connection.covariantExtDeriv_constOfIsEmpty_apply _ s _ hmd v).trans ?_
  have hA := circleRotationConnection_apply θ (FlatTorus.angle t) v
  rw [hA, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
  exact congrArg (· + (v 0 • (rotationGenerator θ * s (FlatTorus.angle t)) -
    v 0 • (s (FlatTorus.angle t) * rotationGenerator θ))) (hmf v)

/-- **The closed functions.**  When `cos θ ≠ 1`, the closed forms of degree zero of the
covariant derivative complex of the connection `diag (i θ / 2, -i θ / 2) dt` on the circle are
the constant multiples of `E₀ = suTwoFrame 0`: a parallel section is a constant combination of
the parallel frame on the line, and it has period one only along the axis of the holonomy. -/
theorem exists_eq_smul_of_mem_ker_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    (η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0)) :
    ∃ c : ℝ, ∀ x, η.1.1 x 0 = c • suTwoFrame 0 := by
  set s : FlatTorus 1 → Matrix (Fin 2) (Fin 2) ℂ := fun x => η.1.1 x ![] with hs
  have hη : η.1.1 = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 1) x) (Fin 0) (s x) := Manifold.eq_constOfIsEmpty η.1.1
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ s :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff s).mp (hη ▸ η.1.2.1)
  have hsg : ∀ x, s x ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    fun x => η.1.2.2 x ![]
  have hcl : (circleRotationConnection θ).covariantExtDeriv (fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0) (s x)) = 0 := by
    have h := LinearMap.mem_ker.mp η.2
    change (circleRotationConnection θ).covariantExtDeriv η.1.1 = 0 at h
    rw [← hη]
    exact h
  set f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => s (FlatTorus.angle t) with hf
  have hfs : ContDiff ℝ ∞ f := (contMDiff_iff_contDiff_comp_angle s).1 hsm
  have hfd : ∀ t, HasDerivAt f (f t * rotationGenerator θ - rotationGenerator θ * f t) t := by
    intro t
    have h1 : HasDerivAt f (deriv f t) t := (hfs.differentiable (by simp) t).hasDerivAt
    have h2 := covariantExtDeriv_circleRotationConnection_apply θ h1
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    rw [hcl] at h2
    have h3 : deriv f t + (rotationGenerator θ * f t - f t * rotationGenerator θ) = 0 := by
      simpa using h2.symm
    have h4 : deriv f t = f t * rotationGenerator θ - rotationGenerator θ * f t := by
      rw [← sub_eq_zero, ← h3]
      abel
    rw [h4] at h1
    exact h1
  set a : Fin 3 → ℝ := fun j => traceForm 2 (suTwoFrame j) (f 0) with ha
  have hexp : ∀ t, f t = ∑ j, a j • turnedFrame θ t j :=
    eq_sum_smul_turnedFrame_of_hasDerivAt θ (fun t => hsg _) hfd
  have h10 : f 1 = f 0 := by
    have h := FlatTorus.angle_add_intCast 0 1
    rw [zero_add, Int.cast_one] at h
    exact congrArg s h
  have hE : ∀ i j, traceForm 2 (suTwoFrame i) (suTwoFrame j) = if i = j then 1 else 0 :=
    traceForm_eq_ite_of_neg_trace_eq suTwoFrame_orthonormal
  have hf0 := hexp 0
  have hf1 := hexp 1
  rw [Fin.sum_univ_three, turnedFrame_param_zero, turnedFrame_param_zero,
    turnedFrame_param_zero] at hf0
  rw [Fin.sum_univ_three, turnedFrame_zero, turnedFrame_one, turnedFrame_two, mul_one] at hf1
  have h01 := hf1.symm.trans (h10.trans hf0)
  have c1 : a 1 * Real.cos θ + a 2 * Real.sin θ = a 1 := by
    have h := congrArg (traceForm 2 (suTwoFrame 1)) h01
    simpa [hE] using h
  have c2 : -(a 1 * Real.sin θ) + a 2 * Real.cos θ = a 2 := by
    have h := congrArg (traceForm 2 (suTwoFrame 2)) h01
    simpa [hE] using h
  have hs2 := Real.sin_sq_add_cos_sq θ
  have hD0 : 2 - 2 * Real.cos θ ≠ 0 := fun h => hθ (by linarith)
  have ha1 : a 1 = 0 := by
    have h : a 1 * (2 - 2 * Real.cos θ) = 0 := by
      linear_combination (Real.cos θ - 1) * c1 - Real.sin θ * c2 - a 1 * hs2
    exact (mul_eq_zero.1 h).resolve_right hD0
  have ha2 : a 2 = 0 := by
    have h : a 2 * (2 - 2 * Real.cos θ) = 0 := by
      linear_combination Real.sin θ * c1 + (Real.cos θ - 1) * c2 - a 2 * hs2
    exact (mul_eq_zero.1 h).resolve_right hD0
  refine ⟨a 0, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := FlatTorus.angle_surjective x
  have h := hexp t
  rw [Fin.sum_univ_three, ha1, ha2, zero_smul, zero_smul, add_zero, add_zero,
    turnedFrame_zero] at h
  have h0 : (0 : Fin 0 → TangentSpace (𝓡 1) (FlatTorus.angle t)) = ![] := Subsingleton.elim _ _
  rw [h0]
  exact h

/-- A form of degree one on the line is determined by its value on the unit vector. -/
theorem apply_vec_eq_smul_apply_single {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] V) (v : EuclideanSpace ℝ (Fin 1)) :
    φ ![v] = v 0 • φ ![EuclideanSpace.single 0 1] := by
  have h := φ.map_smul_univ (fun _ => v 0) ![EuclideanSpace.single 0 1]
  have e : (fun i : Fin 1 => v 0 •
      (![EuclideanSpace.single 0 1] : Fin 1 → EuclideanSpace ℝ (Fin 1)) i) = ![v] := by
    funext i
    fin_cases i
    ext k
    fin_cases k
    simp
  rw [e] at h
  rw [h]
  simp

/-- **The form `b E₀ dt` is not exact.**  If the form `b E₀ dt` on the circle is the covariant
derivative of a smooth function with values in the Lie algebra, for the connection
`diag (i θ / 2, -i θ / 2) dt`, then `b = 0`: the coordinate of the function along `E₀` has the
derivative `b` and period one. -/
theorem eq_zero_of_covariantExtDeriv_eq_circleForm (θ : ℝ) {b : ℝ}
    {ζ : (x : FlatTorus 1) → TangentSpace (𝓡 1) x [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hζ : ζ ∈ lieAlgebraForms (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0)
    (h : (circleRotationConnection θ).covariantExtDeriv ζ = circleForm (b • suTwoFrame 0)) :
    b = 0 := by
  set s : FlatTorus 1 → Matrix (Fin 2) (Fin 2) ℂ := fun x => ζ x ![] with hs
  have hζe : ζ = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 1) x) (Fin 0) (s x) := Manifold.eq_constOfIsEmpty ζ
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ s :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff s).mp (hζe ▸ hζ.1)
  have hcl : (circleRotationConnection θ).covariantExtDeriv (fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0) (s x)) =
      circleForm (b • suTwoFrame 0) := by
    rw [← hζe]
    exact h
  set f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => s (FlatTorus.angle t) with hf
  have hfs : ContDiff ℝ ∞ f := (contMDiff_iff_contDiff_comp_angle s).1 hsm
  have hE : traceForm 2 (suTwoFrame 0) (suTwoFrame 0) = 1 := by
    rw [traceForm_eq_ite_of_neg_trace_eq suTwoFrame_orthonormal 0 0, if_pos rfl]
  -- the coordinate along `E₀` has the derivative `b`
  have hu : ∀ t, HasDerivAt (fun t => negReTrace (turnedFrame θ t 0 * f t)) b t := by
    intro t
    have h1 : HasDerivAt f (deriv f t) t := (hfs.differentiable (by simp) t).hasDerivAt
    have h2 := covariantExtDeriv_circleRotationConnection_apply θ h1
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    rw [hcl] at h2
    have h3 : deriv f t + (rotationGenerator θ * f t - f t * rotationGenerator θ) =
        b • suTwoFrame 0 := by
      have h4 := (circleForm_apply (b • suTwoFrame 0) (FlatTorus.angle t)
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).symm.trans h2
      simpa using h4.symm
    have h5 := hasDerivAt_negReTrace_turnedFrame_mul θ 0 h1
    rw [h3, turnedFrame_zero, mul_smul_comm, map_smul, ← traceForm_eq_negReTrace_mul, hE,
      smul_eq_mul, mul_one] at h5
    exact h5
  have hconst : ∀ t, HasDerivAt (fun t => negReTrace (turnedFrame θ t 0 * f t) - b * t) 0 t := by
    intro t
    have h1 := (hu t).sub ((hasDerivAt_id t).const_mul b)
    rw [mul_one, sub_self] at h1
    exact h1
  have h01 := is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt)
    (fun t => (hconst t).deriv) 1 0
  have h10 : f 1 = f 0 := by
    have h := FlatTorus.angle_add_intCast 0 1
    rw [zero_add, Int.cast_one] at h
    exact congrArg s h
  simp only [turnedFrame_zero, h10, mul_one, mul_zero, sub_zero] at h01
  linarith

/-- **Every form of degree one is cohomologous to a multiple of `E₀ dt`.**  When `cos θ ≠ 1`,
every smooth form `η` of degree one on the circle with values in the Lie algebra of `SU(2)` is
the sum of a form `b E₀ dt` and of the covariant derivative of a smooth function with values
in the Lie algebra, for the connection `diag (i θ / 2, -i θ / 2) dt`. -/
theorem exists_covariantExtDeriv_eq_sub_circleForm {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    {η : (x : FlatTorus 1) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η ∈ lieAlgebraForms (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1) :
    ∃ b : ℝ, ∃ ζ ∈ lieAlgebraForms (𝓡 1) (FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
      (circleRotationConnection θ).covariantExtDeriv ζ = η - circleForm (b • suTwoFrame 0) := by
  -- the coefficient of the form, a function of period one on the line
  set w : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    η (FlatTorus.angle t) ![(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))] with hw
  have hws : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ (FlatTorus.pullback η) := (FlatTorus.isSmoothForm_iff η).mp hη.1
    have h2 : ContDiff ℝ ∞ fun t : ℝ =>
        (WithLp.toLp 2 fun _ : Fin 1 => t : EuclideanSpace ℝ (Fin 1)) := by
      rw [funext toLp_const_eq_smul]
      exact contDiff_id.smul contDiff_const
    exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1))
      (Matrix (Fin 2) (Fin 2) ℂ)
      ![(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))]).contDiff.comp (h1.comp h2)
  have hwg : ∀ t, w t ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    fun t => hη.2 _ _
  have hwper : Function.Periodic w 1 := by
    intro t
    have h := FlatTorus.angle_add_intCast t 1
    rw [Int.cast_one] at h
    exact congrArg (fun q : FlatTorus 1 =>
      η q ![(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))]) h
  have hwv : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)), η (FlatTorus.angle t) ![v] = v 0 • w t :=
    fun t v => apply_vec_eq_smul_apply_single (η (FlatTorus.angle t)) v
  obtain ⟨b, ζ', hζs, hζg, hζper, hζd⟩ := exists_periodic_hasDerivAt hθ hws hwg hwper
  obtain ⟨ζf, hζf⟩ := exists_eq_comp_angle hζper
  have hcomp : (fun t => ζf (FlatTorus.angle t)) = ζ' := funext hζf
  refine ⟨b, fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
    (ζf x), ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff ζf).mpr
      ((contMDiff_iff_contDiff_comp_angle ζf).2 (hcomp ▸ hζs)), fun x v => ?_⟩, ?_⟩
  · obtain ⟨t, rfl⟩ := FlatTorus.angle_surjective x
    show ζf (FlatTorus.angle t) ∈ _
    rw [hζf]
    exact hζg t
  · funext x
    obtain ⟨t, rfl⟩ := FlatTorus.angle_surjective x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    have hd : HasDerivAt (fun t => ζf (FlatTorus.angle t)) (w t - b • suTwoFrame 0 +
        (ζ' t * rotationGenerator θ - rotationGenerator θ * ζ' t)) t := by
      rw [hcomp]
      exact hζd t
    rw [hv]
    refine (covariantExtDeriv_circleRotationConnection_apply θ hd (v 0)).trans ?_
    have h2 : (η - circleForm (b • suTwoFrame 0)) (FlatTorus.angle t) ![v 0] =
        (show EuclideanSpace ℝ (Fin 1) from v 0) 0 • w t -
          (show EuclideanSpace ℝ (Fin 1) from v 0) 0 • (b • suTwoFrame 0) :=
      congrArg₂ (fun p q : Matrix (Fin 2) (Fin 2) ℂ => p - q) (hwv t (v 0))
        (circleForm_apply (b • suTwoFrame 0) (FlatTorus.angle t) (v 0))
    rw [h2, hζf, ← smul_sub]
    congr 1
    abel

/-! ### The bases of the cohomology -/

/-- The constant function `a E₀` is closed for the connection `diag (i θ / 2, -i θ / 2) dt`:
the vector `E₀ = suTwoFrame 0` commutes with the connection. -/
theorem covariantExtDeriv_circleRotationConnection_const (θ a : ℝ) :
    (circleRotationConnection θ).covariantExtDeriv (fun x : FlatTorus 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
        (a • suTwoFrame 0)) = 0 := by
  funext x
  obtain ⟨t, rfl⟩ := FlatTorus.angle_surjective x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have e : (0 : Matrix (Fin 2) (Fin 2) ℂ) + (rotationGenerator θ * a • suTwoFrame 0 -
      a • suTwoFrame 0 * rotationGenerator θ) = 0 := by
    rw [zero_add, mul_smul_comm, smul_mul_assoc, suTwoFrame_zero_mul_rotationGenerator, sub_self]
  rw [hv]
  refine (covariantExtDeriv_circleRotationConnection_apply θ
    (s := fun _ => a • suTwoFrame 0) (hasDerivAt_const t (a • suTwoFrame 0)) (v 0)).trans ?_
  exact (congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ =>
    (show EuclideanSpace ℝ (Fin 1) from v 0) 0 • Y) e).trans (smul_zero _)

/-- The constant function `a E₀` as a closed form of degree zero of the covariant derivative
complex of the connection `diag (i θ / 2, -i θ / 2) dt`. -/
noncomputable def circleRotationClosedZero (θ a : ℝ) :
    LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0) :=
  ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
      (a • suTwoFrame 0), Manifold.isSmoothForm_constOfIsEmpty_const _, fun _ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (suTwoFrame_mem_lieAlgebra 0))⟩,
    LinearMap.mem_ker.2 (covariantExtDeriv_circleRotationConnection_const θ a)⟩

/-- The value of the closed form `circleRotationClosedZero θ a` is `a E₀`. -/
theorem circleRotationClosedZero_apply (θ a : ℝ) (x : FlatTorus 1) :
    (circleRotationClosedZero θ a).1.1 x 0 = a • suTwoFrame 0 :=
  rfl

/-- The form `b E₀ dt` as a closed form of degree one of the covariant derivative complex of
the connection `diag (i θ / 2, -i θ / 2) dt`. -/
noncomputable def circleRotationClosedOne (θ b : ℝ) :
    LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1) :=
  ⟨⟨circleForm (b • suTwoFrame 0), isSmoothForm_circleForm _, fun x v => by
      have hv : v = ![v 0] := by
        funext i
        fin_cases i
        rfl
      rw [hv]
      exact (circleForm_apply (b • suTwoFrame 0) x (v 0)).symm ▸
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span (suTwoFrame_mem_lieAlgebra 0)))⟩,
    LinearMap.mem_ker.2 (covariantExtDeriv_circleForm _ _)⟩

/-- A multiple of the form `X dt` is the form of the multiple of `X`. -/
theorem smul_circleForm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (c : ℝ) (X : 𝔸) :
    c • circleForm X = circleForm (c • X) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  exact (congrArg (fun Y : 𝔸 => c • Y) (circleForm_apply X x (v 0))).trans
    ((smul_comm c _ X).trans (circleForm_apply (c • X) x (v 0)).symm)

/-- The class of the constant function `c a E₀`, as a linear map of `c`. -/
noncomputable def circleRotationClassZero (θ a : ℝ) :
    ℝ →ₗ[ℝ] (circleRotationConnection θ).twistedCohomology 0 :=
  (Submodule.mkQ _).comp (LinearMap.toSpanSingleton ℝ _ (circleRotationClosedZero θ a))

/-- The class of the form `c b E₀ dt`, as a linear map of `c`. -/
noncomputable def circleRotationClassOne (θ b : ℝ) :
    ℝ →ₗ[ℝ] (circleRotationConnection θ).twistedCohomology 1 :=
  (Submodule.mkQ _).comp (LinearMap.toSpanSingleton ℝ _ (circleRotationClosedOne θ b))

/-- When `a ≠ 0` the classes of the constant functions `c a E₀` are distinct. -/
theorem circleRotationClassZero_injective (θ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (circleRotationClassZero θ a) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  have h1 : c • circleRotationClosedZero θ a ∈
      ((circleRotationConnection θ).coboundaries 0).comap
        ((lieAlgebraForms (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0).subtype ∘ₗ
          (LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0)).subtype) :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hc)
  have h0 : (c • circleRotationClosedZero θ a).1.1 = 0 := (Submodule.mem_bot ℝ).mp h1
  have h2 : c • (a • suTwoFrame 0) = 0 :=
    congrArg (fun η : (x : FlatTorus 1) → TangentSpace (𝓡 1) x [⋀^Fin 0]→L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ => η (FlatTorus.angle 0) ![]) h0
  have hE0 : suTwoFrame 0 ≠ 0 := linearIndependent_suTwoFrame.ne_zero 0
  rw [smul_smul] at h2
  exact (Submodule.mem_bot ℝ).mpr
    ((mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hE0)).resolve_right ha)

/-- When `cos θ ≠ 1` and `a ≠ 0` every class of degree zero is the class of a constant function
`c a E₀`. -/
theorem circleRotationClassZero_surjective {θ : ℝ} (hθ : Real.cos θ ≠ 1) {a : ℝ} (ha : a ≠ 0) :
    Function.Surjective (circleRotationClassZero θ a) := by
  intro y
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨c, hc⟩ := exists_eq_smul_of_mem_ker_circleRotationConnection hθ η
  refine ⟨c / a, ?_⟩
  change (Submodule.Quotient.mk _ : (circleRotationConnection θ).twistedCohomology 0) = _
  congr 1
  refine Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv, hc x]
  show (c / a) • (a • suTwoFrame 0) = c • suTwoFrame 0
  rw [smul_smul, div_mul_cancel₀ c ha]

/-- When `b ≠ 0` the classes of the forms `c b E₀ dt` are distinct. -/
theorem circleRotationClassOne_injective (θ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Function.Injective (circleRotationClassOne θ b) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  have h1 : c • circleRotationClosedOne θ b ∈
      ((circleRotationConnection θ).coboundaries 1).comap
        ((lieAlgebraForms (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1).subtype ∘ₗ
          (LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1)).subtype) :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hc)
  obtain ⟨ζ, hζ⟩ := h1
  have hζ' : (circleRotationConnection θ).covariantExtDeriv ζ.1 =
      circleForm ((c * b) • suTwoFrame 0) := by
    rw [← smul_smul, ← smul_circleForm]
    exact hζ
  have h2 := eq_zero_of_covariantExtDeriv_eq_circleForm θ ζ.2 hζ'
  exact (Submodule.mem_bot ℝ).mpr ((mul_eq_zero.1 h2).resolve_right hb)

/-- When `cos θ ≠ 1` and `b ≠ 0` every class of degree one is the class of a form
`c b E₀ dt`. -/
theorem circleRotationClassOne_surjective {θ : ℝ} (hθ : Real.cos θ ≠ 1) {b : ℝ} (hb : b ≠ 0) :
    Function.Surjective (circleRotationClassOne θ b) := by
  intro y
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b', ζ, hζmem, hζ⟩ := exists_covariantExtDeriv_eq_sub_circleForm hθ η.1.2
  refine ⟨b' / b, ?_⟩
  symm
  refine (Submodule.Quotient.eq _).mpr ⟨⟨ζ, hζmem⟩, ?_⟩
  change (circleRotationConnection θ).covariantExtDeriv ζ =
    η.1.1 - (b' / b) • circleForm (b • suTwoFrame 0)
  rw [smul_circleForm, smul_smul, div_mul_cancel₀ b' hb]
  exact hζ

/-- **The cohomology of degree zero.**  When `cos θ ≠ 1` and `a ≠ 0`, the class of the constant
function `a E₀` is a basis of the cohomology of degree zero of the connection
`diag (i θ / 2, -i θ / 2) dt` on the circle. -/
theorem exists_basis_twistedCohomology_zero_circleRotationConnection {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) {a : ℝ} (ha : a ≠ 0) :
    ∃ h : Module.Basis (Fin 1) ℝ ((circleRotationConnection θ).twistedCohomology 0),
      h 0 = Submodule.Quotient.mk (circleRotationClosedZero θ a) := by
  refine ⟨(Module.Basis.singleton (Fin 1) ℝ).map
    (LinearEquiv.ofBijective (circleRotationClassZero θ a)
      ⟨circleRotationClassZero_injective θ ha, circleRotationClassZero_surjective hθ ha⟩), ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (Submodule.Quotient.mk ((1 : ℝ) • circleRotationClosedZero θ a) :
    (circleRotationConnection θ).twistedCohomology 0) = _
  rw [one_smul]

/-- **The cohomology of degree one.**  When `cos θ ≠ 1` and `b ≠ 0`, the class of the form
`b E₀ dt` is a basis of the cohomology of degree one of the connection
`diag (i θ / 2, -i θ / 2) dt` on the circle. -/
theorem exists_basis_twistedCohomology_one_circleRotationConnection {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) {b : ℝ} (hb : b ≠ 0) :
    ∃ h : Module.Basis (Fin 1) ℝ ((circleRotationConnection θ).twistedCohomology 1),
      h 0 = Submodule.Quotient.mk (circleRotationClosedOne θ b) := by
  refine ⟨(Module.Basis.singleton (Fin 1) ℝ).map
    (LinearEquiv.ofBijective (circleRotationClassOne θ b)
      ⟨circleRotationClassOne_injective θ hb, circleRotationClassOne_surjective hθ hb⟩), ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (Submodule.Quotient.mk ((1 : ℝ) • circleRotationClosedOne θ b) :
    (circleRotationConnection θ).twistedCohomology 1) = _
  rw [one_smul]

/-- **The bases of the cohomology.**  When `cos θ ≠ 1`, the cohomology of the connection
`diag (i θ / 2, -i θ / 2) dt` on the circle has rank one in the degrees zero and one and
vanishes above: for `a ≠ 0` and `b ≠ 0` the class of the constant function `a E₀` and the class
of the form `b E₀ dt` are bases, where `E₀ = suTwoFrame 0` spans the axis of the holonomy. -/
theorem exists_basis_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
        ((circleRotationConnection θ).twistedCohomology q),
      (∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 0) =
            h 0 (0 : Fin 1) ∧
          ∀ x, η.1.1 x 0 = a • suTwoFrame 0) ∧
      ∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1),
        (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 1) =
            h 1 (0 : Fin 1) ∧
          η.1.1 = circleForm (b • suTwoFrame 0) := by
  have H0 := exists_basis_twistedCohomology_zero_circleRotationConnection hθ ha
  have H1 := exists_basis_twistedCohomology_one_circleRotationConnection hθ hb
  cases H0 with | intro h0 hh0 =>
  cases H1 with | intro h1 hh1 =>
  have H := exists_basis_circleBetti (circleRotationConnection θ) h0 h1
    (subsingleton_twistedCohomology_circle (circleRotationConnection θ))
  cases H with | intro h e =>
  exact ⟨h, ⟨circleRotationClosedZero θ a, ((e.1 0).trans hh0).symm, fun _ => rfl⟩,
    ⟨circleRotationClosedOne θ b, ((e.2 0).trans hh1).symm, rfl⟩⟩

/-- **The torsion of a flat connection with holonomy, with its bases.**  When `cos θ ≠ 1`, the
cohomology of the `SU(2)`-connection `diag (i θ / 2, -i θ / 2) dt` on the circle has the bases
of the class of the constant function `a E₀` and of the class of the form `b E₀ dt`, for
`a ≠ 0` and `b ≠ 0`, and in these bases `(2 - 2 cos θ) |b| / |a|` is a torsion of the connection
for the inner product `-Re tr (X Y)`. -/
theorem exists_basis_isReidemeisterTorsion_circleRotationConnection {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
        ((circleRotationConnection θ).twistedCohomology q),
      (∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 0) =
            h 0 (0 : Fin 1) ∧
          ∀ x, η.1.1 x 0 = a • suTwoFrame 0) ∧
      (∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1),
        (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 1) =
            h 1 (0 : Fin 1) ∧
          η.1.1 = circleForm (b • suTwoFrame 0)) ∧
      IsReidemeisterTorsion (circleRotationConnection θ) (traceForm 2) h
        ((2 - 2 * Real.cos θ) * |b| / |a|) := by
  have H := exists_basis_circleRotationConnection hθ ha hb
  cases H with | intro h hh =>
  exact ⟨h, hh.1, hh.2, isReidemeisterTorsion_circleRotationConnection hθ ha hb hh.1 hh.2⟩

end Gauge
