/-
The integrals of a phase atlas are phase functions.
-/
import Canon.Lemmas.SeibergWitten.Generic.Coefficients
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseAtlas
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseFunction

/-!
# The integrals of a phase atlas

The integrals of the three expressions of a phase atlas against smooth families of functions are
phase functions: the derivatives of the form go to the test functions, and the factors are cosines
and sines of smoothing operators.

## Main result

* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_isPhaseFunction`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The scalar product with a spinor multiplied by a number of modulus one. -/
theorem inner_spinorSMul_exp (n : Fin 3 → ℝ) (t : ℝ) (ψ φ : ℍ[ℝ]) :
    ⟪ψ, spinorSMul n (Complex.exp (t * Complex.I)) φ⟫ =
      Real.cos t * ⟪ψ, φ⟫ + Real.sin t * ⟪ψ * imQ n, φ⟫ := by
  simp [Quaternion.inner_def, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Finite sums of phase functions. -/
theorem exists_isPhaseFunction_sum {ι : Type*} (t : Finset ι)
    {c : ι → L → MonopoleFloer.Field Y → ℝ} (h : ∀ i, ∃ G, IsPhaseFunction e (c i) G) :
    ∃ G, IsPhaseFunction e (fun s x => ∑ i ∈ t, c i s x) G := by
  classical
  choose G hG using h
  induction t using Finset.induction_on with
  | empty => exact ⟨_, by simpa using IsPhaseFunction.const (contDiff_const (c := (0 : ℝ)))⟩
  | insert i t hi ih =>
    obtain ⟨G', hG'⟩ := ih
    exact ⟨_, by simpa only [Finset.sum_insert hi] using (hG i).add hG'⟩

variable [CompactSpace Y]

/-- Integrals with the cosine and the sine of half the value of a smoothing operator. -/
theorem exists_isPhaseFunction_cos_add_sin (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    {A : (Y → Fin 3 → ℝ) → Y → ℝ} (hA : IsSmoothing e A) {U U' : L → Y → ℍ[ℝ]} {β β' : L → Y → ℝ}
    (hU : IsSmoothFunctionFamily U) (hU' : IsSmoothFunctionFamily U')
    (hβ : IsSmoothFunctionFamily β) (hβ' : IsSmoothFunctionFamily β') :
    ∃ G, IsPhaseFunction e (fun s x => ∫ y, (Real.cos (A x.1 y / 2) * (⟪U s y, x.2 y⟫ + β s y) +
      Real.sin (A x.1 y / 2) * (⟪U' s y, x.2 y⟫ + β' s y)) ∂frameVolume e) G := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_transpose_pi he
  refine ⟨_, ((IsPhaseFunction.affine hA hB hAB (isBoundedSmooth_cos (1 / 2) 0) hU hβ).add
    (.affine hA hB hAB (isBoundedSmooth_cos (1 / 2) (-(Real.pi / 2))) hU' hβ')).congr
      fun s x hx => ⟨?_, rfl⟩⟩
  have hc := (hA.contMDiff he hx.1).continuous
  have hi : ∀ {U : L → Y → ℍ[ℝ]} {β : L → Y → ℝ}, IsSmoothFunctionFamily U →
      IsSmoothFunctionFamily β → ∀ b : ℝ, Integrable (fun y => Real.cos (1 / 2 * A x.1 y + b) *
        (⟪U s y, x.2 y⟫ + β s y)) (frameVolume e) := fun hU hβ b =>
    integrable_frameVolume he ((Real.continuous_cos.comp ((continuous_const.mul hc).add
      continuous_const)).mul (((hU.contMDiff s).continuous.inner hx.2.continuous).add
        (hβ.contMDiff s).continuous))
  rw [← integral_add (hi hU hβ 0) (hi hU' hβ' _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, one_div_mul_eq_div]

namespace PhaseAtlas

variable (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- The integrals of the form are phase functions. -/
theorem exists_isPhaseFunction_form [T2Space Y] [FiniteDimensional ℝ L] (k : Fin P.card)
    {η : L → Y → Fin 3 → ℝ} (hη : IsSmoothFunctionFamily η) :
    ∃ G, IsPhaseFunction e (fun s => P.form k (η s)) G := by
  obtain ⟨B, hB, hAB⟩ := (P.isSmoothing_phase k).exists_transpose_pi he
  have hc : ∀ i, IsSmoothFunctionFamily fun s y => P.weight k y * η s y i := fun i =>
    (isSmoothFunctionFamily_const (P.contMDiff_weight k)).smul
      (hη.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i))
  let D : L → Y → ℝ := fun s y => ∑ i, (frameDeriv e i (fun y => P.weight k y * η s y i) y +
    frameDivergence he i y * (P.weight k y * η s y i))
  have hD : IsSmoothFunctionFamily D := .sum fun i => ((hc i).frameDeriv he i).add
    ((isSmoothFunctionFamily_const (contMDiff_frameDivergence he i)).smul (hc i))
  have hν : IsSmoothFunctionFamily fun s y i => P.weight k y * η s y i + B i (D s) y :=
    contMDiff_pi_space.2 fun i => (hc i).add ((hB i).isSmoothFunctionFamily he hD)
  refine ⟨_, (IsPhaseFunction.form hν).congr fun s x hx => ⟨?_, rfl⟩⟩
  obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_neg he
    (c := fun y i => P.weight k y * η s y i) (fun i => ((hc i).contMDiff s).of_le (by simp))
    ((P.isSmoothing_phase k).contMDiff he hx.1) (HasCompactSupport.of_compactSpace _)
  have hi : ∀ {c : Fin 3 → Y → ℝ}, (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c i)) →
      Integrable (fun y => ∑ i, x.1 y i * c i y) (frameVolume e) := fun h =>
    integrable_frameVolume he (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hx.1.continuous).mul (h i).continuous)
  calc P.form k (η s) x = ∫ y, (∑ i, x.1 y i * (P.weight k y * η s y i) -
        ∑ i, frameDeriv e i (P.phase k x.1) y * (P.weight k y * η s y i)) ∂frameVolume e := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [integral_sub (hi fun i => (hc i).contMDiff s) h1, h2, sub_neg_eq_add,
          hAB x.1 _ hx.1 (hD.contMDiff s), ← integral_add (hi fun i => (hc i).contMDiff s)
            (hi fun i => (hB i).contMDiff he (hD.contMDiff s))]
        simp only [mul_add, Finset.sum_add_distrib]

/-- The integrals of the spinor are phase functions. -/
theorem exists_isPhaseFunction_spinor {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (k : Fin P.card) {U : L → Y → ℍ[ℝ]}
    (hU : IsSmoothFunctionFamily U) :
    ∃ G, IsPhaseFunction e (fun s => P.spinor he u k (U s)) G := by
  have hζ : IsSmoothFunctionFamily fun (_ : L) => P.weight k :=
    isSmoothFunctionFamily_const (P.contMDiff_weight k)
  have h0 : IsSmoothFunctionFamily fun (_ : L) (_ : Y) => (0 : ℝ) := contMDiff_const
  have hN : IsSmoothFunctionFamily fun s y => U s y * imQ (direction he u y) := contMDiff_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hU ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)
  obtain ⟨G, hG⟩ := exists_isPhaseFunction_cos_add_sin he (P.isSmoothing_phase k) (hζ.smul hU)
    (hζ.smul hN) h0 h0
  refine ⟨G, hG.congr fun s x _ => ⟨integral_congr_ae (ae_of_all _ fun y => ?_), rfl⟩⟩
  simp only [factor, inner_spinorSMul_exp, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The integrals of the quotients of the factors are phase functions. -/
theorem exists_isPhaseFunction_transition (k l : Fin P.card) {b : L → Y → ℂ}
    (hb : IsSmoothFunctionFamily b) :
    ∃ G, IsPhaseFunction e (fun s => P.transition k l (b s)) G := by
  have hζ : IsSmoothFunctionFamily fun (_ : L) y => P.weight k y * P.weight l y :=
    isSmoothFunctionFamily_const ((P.contMDiff_weight k).mul (P.contMDiff_weight l))
  have h0 : IsSmoothFunctionFamily fun (_ : L) (_ : Y) => (0 : ℍ[ℝ]) := contMDiff_const
  obtain ⟨G, hG⟩ := exists_isPhaseFunction_cos_add_sin he
    ((P.isSmoothing_phase k).add ((P.isSmoothing_phase l).const_mul (-1))) h0 h0
    (hζ.smul (hb.clm_comp Complex.reCLM)) (hζ.smul (hb.clm_comp (-Complex.imCLM)))
  refine ⟨G, hG.congr fun s x _ => ⟨integral_congr_ae (ae_of_all _ fun y => ?_), rfl⟩⟩
  have h1 : P.factor k x.1 y * (P.factor l x.1 y)⁻¹ =
      Complex.exp (((P.phase k x.1 y + -1 * P.phase l x.1 y) / 2 : ℝ) * Complex.I) := by
    rw [factor, factor, ← Complex.exp_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [h1, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    inner_zero_left, zero_add, smul_eq_mul, neg_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

/-- **The sums of the integrals are phase functions.** -/
theorem exists_isPhaseFunction [T2Space Y] [FiniteDimensional ℝ L]
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {V : L → Y → P.Test} (hV : IsSmoothFunctionFamily V) {w : L → ℂ}
    (hw : ContDiff ℝ ∞ w) : ∃ G, IsPhaseFunction e (fun s => P.total he u (V s) (w s)) G := by
  have hn := contMDiff_direction he u hu.1 hu.2
  refine exists_isPhaseFunction_sum Finset.univ fun k => ?_
  have hψ : IsSmoothFunctionFamily fun s y => (V s y).2.1 k := hV.clm_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.card => ℍ[ℝ]) k ∘L
      ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
  have hU : IsSmoothFunctionFamily fun s y =>
      spinorSMul (direction he u y) (w s) ((V s y).2.1 k) := by
    simp only [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]
    exact (((Complex.reCLM.contDiff.comp hw).contMDiff.comp contMDiff_fst).smul hψ).sub
      (((Complex.imCLM.contDiff.comp hw).contMDiff.comp contMDiff_fst).smul (contMDiff_bilin
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)))
  obtain ⟨G₁, h₁⟩ := P.exists_isPhaseFunction_form he k (hV.clm_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.card => Fin 3 → ℝ) k ∘L
      ContinuousLinearMap.fst ℝ _ _))
  obtain ⟨G₂, h₂⟩ := P.exists_isPhaseFunction_spinor he hn k hU
  obtain ⟨G₃, h₃⟩ := exists_isPhaseFunction_sum Finset.univ fun l =>
    P.exists_isPhaseFunction_transition he k l (hV.clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.card => ℂ) l ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.card => Fin P.card → ℂ) k ∘L
          ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))
  exact ⟨_, (h₁.add h₂).add h₃⟩

end PhaseAtlas

end FurtherProofs.MonopoleKnot
