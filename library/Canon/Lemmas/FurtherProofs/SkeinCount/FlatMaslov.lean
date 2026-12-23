/-
The Maslov classes of ℝ³ and S¹ × ℝ² in ℂ³.
-/
import Canon.Lemmas.BareCurves.MaslovZero
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatTube
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatVolume
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Linear
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Phase

/-!
# The phases of `ℝ³` and `S¹ × ℝ²` in `ℂ³`

The phase of `ℝ³` is constant.  On `S¹ × ℝ²` it turns round the circle.

## Main results

* `SkeinCount.FlatPair.isMaslovZero_space`: `ℝ³` has Maslov class zero.
* `SkeinCount.FlatPair.not_isMaslovZero_tube`: the Lagrangian `S¹ × ℝ²` does not.
-/

open BareCurves Manifold Set SkeinsOnBranes.Flat
open SkeinCount.ToricDisc (horizontal horizontal_apply mem_thickening_punctured punctured)
open scoped ContDiff

namespace SkeinCount.FlatPair

/-- The inclusion of `ℝ³` is a Lagrangian embedding. -/
theorem isLagrangianEmbedding_space : symplectic.IsLagrangianEmbedding (𝓡 3) space := by
  refine ⟨⟨isLagrangian.1.isEmbedding.comp .subtypeVal,
    isLagrangian.1.contMDiff.comp contMDiff_subtype_val, fun m => ?_⟩, isLagrangian.2.1,
    fun m v w => ?_⟩
  · rw [mfderiv_space]
    exact real_injective
  · rw [mfderiv_space]
    exact form_real v w

/-- **The Lagrangian `ℝ³` in `ℂ³` has Maslov class zero.** -/
theorem isMaslovZero_space : IsMaslovZero symplectic complexStructure space :=
  exists_isRealVolumeForm_space.choose_spec.isMaslovZero isTamed isLagrangianEmbedding_space

/-- **The Lagrangian `S¹ × ℝ²` in `ℂ³` does not have Maslov class zero.** -/
theorem not_isMaslovZero_tube : ¬ IsMaslovZero symplectic complexStructure tube := by
  rintro ⟨-, -, Ω, hΩ, θ, hθ, h⟩
  -- the coefficient of the volume form has a logarithm
  have hdet (x : Fin 3 → ℂ) (w : Fin 3 → Fin 3 → ℂ) :
      Ω x w = Ω x (Pi.basisFun ℂ (Fin 3)) * Matrix.det (Matrix.of w) :=
    StatementNotions.HolomorphicVolumeForm.eq_mul_det (Φ := Ω x) (hΩ.2.1 x) w
  obtain ⟨L, hL, hLg⟩ := StatementNotions.HolomorphicVolumeForm.exists_log
    (f := fun x : Fin 3 → ℂ => Ω x (Pi.basisFun ℂ (Fin 3)))
    (hΩ.1 (fun k _ => Pi.basisFun ℂ (Fin 3) k) fun k =>
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ => Pi.basisFun ℂ (Fin 3) k)).2
        contDiff_const).continuous fun x hx =>
      hΩ.2.2 x (ContinuousAlternatingMap.ext fun w => (hdet x w).trans
        ((congrArg (· * _) hx).trans (zero_mul _)))
  -- the phase along a circle
  have hc (t : ℝ) : horizontal !₂[Real.cos t, Real.sin t, 0] = Complex.exp (t * Complex.I) := by
    rw [horizontal_apply, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  let c (t : ℝ) : thickening punctured := ⟨!₂[Real.cos t, Real.sin t, 0],
    mem_thickening_punctured.2 (hc t ▸ Complex.exp_ne_zero _)⟩
  have hcc : Continuous c := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)) _
  let φ (t : ℝ) : ℝ := -θ (c t) + (L (tube (c t))).im + t + Real.pi / 2
  have hφc : Continuous φ := by
    have h1 := isLagrangianEmbedding_tube.1.contMDiff.continuous
    fun_prop
  have hφ (t) : Real.sin (φ t) = 0 := by
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![!₂[-Real.sin t, Real.cos t, 0], !₂[Real.cos t, Real.sin t, 0], !₂[0, 0, 1]]
    let q : Fin 3 → ℂ := ![Complex.I, 1, 0]
    have hq (k) : horizontal (v k) = q k * horizontal (c t).1 := by
      rw [horizontal_apply, horizontal_apply]
      fin_cases k <;> apply Complex.ext <;> simp [v, q, c]
    have hv : Matrix.det (Matrix.of fun k => (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tube (c t) (v k) :
        Fin 3 → ℂ)) = Complex.exp (t * Complex.I) * Complex.I := by
      simp only [fun k => mfderiv_tube (c t) (hq k)]
      rw [Matrix.det_fin_three, show horizontal (c t).1 = _ from hc t,
        Complex.norm_exp_ofReal_mul_I]
      simp [v, q]
    have h1 : Ω (tube (c t)) (fun k => mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tube (c t) (v k)) =
        Complex.exp (L (tube (c t))) * (Complex.exp (t * Complex.I) * Complex.I) :=
      (hdet _ _).trans (congrArg₂ (· * ·) (hLg _).symm hv)
    have h2 := h (c t) v
    rw [h1, ← Complex.exp_pi_div_two_mul_I, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_im, mul_eq_zero_iff_left (Real.exp_ne_zero _)] at h2
    rw [← h2]
    congr 1
    simp [φ]
    ring
  have hp : c (2 * Real.pi) = c 0 := Subtype.ext (by simp [c])
  have h1 := StatementNotions.HolomorphicVolumeForm.sub_eq_sub_of_exp_eq
    (L := fun t => (2 * φ t : ℝ) * Complex.I) (M := fun _ => 0) (by fun_prop) continuous_const
      (fun t => ?_) (2 * Real.pi) 0
  · have h2 : 2 * φ (2 * Real.pi) = 2 * φ 0 := by simpa using h1
    simp only [φ, hp] at h2
    linarith [Real.pi_pos]
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (hφ t)
    rw [← hn, Complex.exp_zero, ← Complex.exp_int_mul_two_pi_mul_I n]
    push_cast
    ring_nf

end SkeinCount.FlatPair
