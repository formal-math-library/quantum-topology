/-
An irreducible monopole that is degenerate.
-/
import Canon.Lemmas.FurtherNotions.MonopoleHessian
import Canon.Lemmas.FurtherNotions.MonopoleHessian.TwistedTorus
import Canon.Lemmas.SeibergWitten.Generic.Orbits

/-!
# A degenerate irreducible monopole

The three-torus carries the frames `FurtherNotions.TwistedTorus.twistFrame t`, which turn along the
first circle.  For the spin-c structure of the first field of the frame, the constant spinor `2`
solves the Dirac equation of a constant gauge field, and it solves the second Seiberg-Witten
equation for a suitable perturbation.  This monopole is irreducible.  For `t = √21 + √20` the
linearised operator has a kernel: it contains functions of the first coordinate that turn twice
along the first circle.  So the monopole is degenerate, and the third condition in the definition
of a non-degenerate monopole does not follow from the other two.

## Main results

* `FurtherNotions.TwistedTorus.not_injective_linearization`: the linearised operator has a kernel.
* `FurtherNotions.TwistedTorus.exists_isIrreducible_not_isInvertible`: there is an irreducible monopole
  whose Hessian is not invertible.
-/

open Set Module Quaternion Manifold Manifold.FlatTorus MeasureTheory SeibergWitten
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.TwistedTorus

variable {t : ℝ} (ht : t ≠ 0)

/-- The Dirac operator of the twisted frame, for the spin-c structure of its first field. -/
theorem dirac_twistFrame (q : FlatTorus 3) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac (isLocalFrameOn_twistFrame ht) (twistFrame t 0) q a ψ dψ =
      ∑ i, imQ (Pi.single i 1) * (dψ i - (a i / 2) • (ψ * imQ (Pi.single 0 1))) -
        ((t + t⁻¹) / 4) • ψ := by
  have h0 : ∀ i, frameDeriv (twistFrame t) i (fun _ : FlatTorus 3 =>
      imQ (Pi.single 0 1 : Fin 3 → ℝ)) q = 0 := fun i => by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  have h1 : ∀ i, spinCoeff (isLocalFrameOn_twistFrame ht) i q = imQ fun k =>
      frameLeviCivitaCoeff (isLocalFrameOn_twistFrame ht) i (k + 1) (k + 2) q := fun _ => rfl
  simp only [dirac, spinorDeriv, direction_frame_eq, h0, h1, clifford, Fin.sum_univ_three]
  ext <;> simp [frameLeviCivitaCoeff, structureFunction_twistFrame ht, twistBracket,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The values of the functions in the kernel of the linearised operator: a spinor, a one-form and
the function zero, which depend linearly on a complex number. -/
def kernelMap (t : ℝ) : ℂ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  Complex.reCLM.smulRight (imQ ![0, 16, 0], ![0, 0, -2 * (t + 3 * t⁻¹)], 0) +
    Complex.imCLM.smulRight (imQ ![0, 0, -(3 * t + t⁻¹)], ![0, -(11 + t ^ 2), 0], 0)

/-- The linearised operator vanishes on these functions, composed with a character of degree two
of the first circle. -/
theorem linearizationSymbol_kernelMap (h : t ^ 2 + t⁻¹ ^ 2 = 82) (w : ℂ) (q : FlatTorus 3) :
    linearizationSymbol (isLocalFrameOn_twistFrame ht) (twistFrame t 0) q (2 : ℝ)
      (Pi.single 0 ((t + t⁻¹) / 2))
      (kernelMap t w, fun i => if i = 0 then kernelMap t (2 * Complex.I * w) else 0) = 0 := by
  have h' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · rw [linearizationSymbol, linearizationSpinor, dirac_twistFrame ht, direction_frame_eq]
    ext <;> simp [kernelMap, spinorSMul, clifford, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
    · ring
    · linear_combination (w.im / 2) * h + 2 * w.im * h'
  · simp only [linearizationSymbol, linearizationForm, quadraticPolar_eq, direction_frame_eq,
      structureFunction_twistFrame ht]
    fin_cases k <;> simp [kernelMap, twistBracket, spinorInner, spinorSMul, clifford,
      Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linear_combination -t * w.im * h'
    · linear_combination -6 * w.re * h'
  · simp [linearizationSymbol, linearizationFunction, direction_frame_eq, frameDivergence,
      structureFunction_twistFrame ht, kernelMap, twistBracket, spinorInner, spinorSMul,
      Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The configuration with the constant spinor `2` and a constant gauge field in the direction of
the first field of the frame. -/
def constantConfiguration : Configuration (isLocalFrameOn_twistFrame ht) :=
  FrameHodge.smoothJet (isLocalFrameOn_twistFrame ht)
    (F := fun _ => (((2 : ℝ) : ℍ[ℝ]), Pi.single 0 ((t + t⁻¹) / 2))) contMDiff_const

/-- The values of the constant configuration and its derivatives. -/
theorem constantConfiguration_ae : ∀ᵐ q ∂frameVolume (twistFrame t),
    (constantConfiguration ht).1 q = ((((2 : ℝ) : ℍ[ℝ]), Pi.single 0 ((t + t⁻¹) / 2)), 0) := by
  filter_upwards [FrameHodge.coeFn_smoothJet (isLocalFrameOn_twistFrame ht)
    (V := ℍ[ℝ] × (Fin 3 → ℝ)) contMDiff_const] with q hq
  refine hq.trans (Prod.ext rfl (funext fun i => ?_))
  unfold frameDeriv
  rw [mfderiv_const]
  rfl

/-- The constant configuration is a monopole for some perturbation. -/
theorem exists_isMonopole_constantConfiguration :
    ∃ η, IsMonopole (isLocalFrameOn_twistFrame ht) (twistFrame t 0) η
      (constantConfiguration ht) := by
  refine ⟨frameTwoForm (isLocalFrameOn_twistFrame ht) fun q k =>
    (1 / 2) * (quadratic (Pi.single 0 1) ((2 : ℝ) : ℍ[ℝ]) (Pi.single k 1)).im -
      curvature (isLocalFrameOn_twistFrame ht) (twistFrame t 0) q
        (Pi.single 0 ((t + t⁻¹) / 2)) 0 (k + 1) (k + 2), ?_⟩
  filter_upwards [constantConfiguration_ae ht] with q hq
  rw [hq]
  refine Prod.ext ?_ (funext fun k => ?_)
  · rw [seibergWittenAt, dirac_twistFrame ht]
    ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  · simp only [seibergWittenAt, frameTwoForm_apply_succ, direction_frame_eq, Prod.snd_zero,
      Pi.zero_apply]
    exact sub_eq_zero.2 (add_sub_cancel _ _).symm

include ht in
/-- The first field of the twisted frame is smooth and has no zeros. -/
theorem contMDiff_and_ne_zero_twistFrame :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, twistFrame t 0 q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧
        ∀ q, twistFrame t 0 q ≠ 0 :=
  ⟨contMDiffOn_univ.1 ((isLocalFrameOn_twistFrame ht).contMDiffOn 0),
    fun q => ((isLocalFrameOn_twistFrame ht).linearIndependent (mem_univ q)).ne_zero 0⟩

/-- The constant configuration is irreducible. -/
theorem isIrreducible_constantConfiguration :
    IsIrreducible (isLocalFrameOn_twistFrame ht) (twistFrame t 0) (constantConfiguration ht) := by
  refine ⟨inferInstance, contMDiff_and_ne_zero_twistFrame ht, ?_⟩
  rintro γ ⟨⟨-, hγ⟩, -, dγ, -, h⟩
  filter_upwards [constantConfiguration_ae ht, hγ, h] with q hq h1 h2
  have h3 := h2.1
  rw [hq] at h3
  exact inv_eq_one.1 (eq_one_of_spinorSMul_eq_self (by rw [norm_inv, h1, inv_one])
    (fun h => two_ne_zero (α := ℝ) (by simpa using congrArg (fun q : ℍ[ℝ] => q.re) h)) h3.symm)

/-- **The linearised operator of the constant configuration has a kernel** for a suitable frame. -/
theorem not_injective_linearization (h : t ^ 2 + t⁻¹ ^ 2 = 82) :
    ¬ Function.Injective (linearization (isLocalFrameOn_twistFrame ht) (twistFrame t 0)
      (fun q => ((constantConfiguration ht).1 q).1.1)
      fun q => ((constantConfiguration ht).1 q).1.2) := by
  have hF := contMDiff_torusPhase_comp (kernelMap t) (Pi.single 0 2)
  have hJ := FrameHodge.coeFn_smoothJet (isLocalFrameOn_twistFrame ht) hF
  refine fun hinj => ?_
  have h0 : FrameHodge.smoothJet (isLocalFrameOn_twistFrame ht) hF = 0 := by
    refine hinj (Eq.trans (Filter.Germ.coe_eq.2 ?_) (map_zero _).symm)
    filter_upwards [hJ, constantConfiguration_ae ht] with q h1 h2
    rw [Submodule.subtype_apply, h1, h2]
    simp only [frameDeriv_twistFrame, Int.cast_ofNat]
    exact linearizationSymbol_kernelMap ht h _ q
  have := isOpenPosMeasure_frameVolume (isLocalFrameOn_twistFrame ht)
  have h1 : (fun q : FlatTorus 3 => kernelMap t (torusPhase (Pi.single 0 2) q)) = fun _ => 0 := by
    refine (hF.continuous.ae_eq_iff_eq (frameVolume (twistFrame t)) continuous_const).1 ?_
    filter_upwards [hJ, Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
      2 (frameVolume (twistFrame t))] with q h1 h2
    rw [h0] at h1
    exact congrArg Prod.fst (h1.symm.trans h2)
  have h2 := congrArg (fun v => v.1.imJ) (congrFun h1 (proj 0))
  simp [torusPhase_proj, kernelMap, imQ_imJ] at h2

/-- **An irreducible monopole can be degenerate.** -/
theorem exists_isIrreducible_not_isInvertible :
    ∃ (t : ℝ) (ht : t ≠ 0)
      (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun q => (⟨q, twistFrame t 0 q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧
          ∀ q, twistFrame t 0 q ≠ 0)
      (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration (isLocalFrameOn_twistFrame ht)),
      IsMonopole (isLocalFrameOn_twistFrame ht) (twistFrame t 0) η c ∧
        IsIrreducible (isLocalFrameOn_twistFrame ht) (twistFrame t 0) c ∧
        ¬ (MonopoleHessian.hessian finrank_euclideanSpace_fin (isLocalFrameOn_twistFrame ht) hu
          c).IsInvertible := by
  have h : (√21 + √20) * (√21 - √20) = 1 := by
    rw [← sq_sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have ht : √21 + √20 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h82 : (√21 + √20) ^ 2 + (√21 + √20)⁻¹ ^ 2 = 82 := by
    rw [inv_eq_of_mul_eq_one_right h, add_sq, sub_sq, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨η, hη⟩ := exists_isMonopole_constantConfiguration ht
  refine ⟨_, ht, contMDiff_and_ne_zero_twistFrame ht, η, constantConfiguration ht, hη,
    isIrreducible_constantConfiguration ht, fun hinv => not_injective_linearization ht h82 ?_⟩
  exact ((MonopoleHessian.isNondegenerate_iff_isInvertible_hessian finrank_euclideanSpace_fin _ _
    _ η).2 ⟨hη, isIrreducible_constantConfiguration ht, hinv⟩).2.2.1

end FurtherNotions.TwistedTorus

end
