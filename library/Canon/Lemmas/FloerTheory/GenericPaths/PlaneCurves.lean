/-
Curves on the plane and on its two complex charts.
-/
import Canon.FloerAnalysis.Energy
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Components

/-!
# Curves read on `ℝ × ℝ` and on `ℂ`

The compactness theory reads curves on `ℝ × ℝ` and measures them with a field of forms on an
ambient space; spheres are pairs of maps of `ℂ` glued by `ζ ↦ 1/ζ`, measured with a metric.  The
two energies are comparable on a compact manifold, and curves of the complex structure are the
complex differentiable maps, so a curve of finite energy of the complex structure through a point
through which no sphere passes is constant.

## Main results

* `FloerTheory.GenericPaths.isHolomorphicOn_plane`: a map of `ℂ` read on `ℝ × ℝ`.
* `FloerTheory.GenericPaths.mdifferentiable_complex_of_isHolomorphicOn`: the converse for `i`.
* `FloerTheory.GenericPaths.exists_energyOn_le_energy`: the energies compared.
* `FloerTheory.GenericPaths.eq_of_finite_energy`: curves through a point without spheres.
-/

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis HeegaardFloer Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The first basis vector of `ℝ × ℝ` is `1`. -/
theorem equivRealProd_symm_fst : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) :=
  Complex.equivRealProdCLM.symm_apply_eq.2 (by simp)

/-- The second basis vector of `ℝ × ℝ` is `i`. -/
theorem equivRealProd_symm_snd : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I :=
  Complex.equivRealProdCLM.symm_apply_eq.2 (by simp)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a map of `ℂ` read on `ℝ × ℝ`. -/
theorem mfderiv_comp_equivRealProd {f : ℂ → X} {z : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (Complex.equivRealProdCLM.symm z)) (a : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (f ∘ Complex.equivRealProdCLM.symm) z a =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (Complex.equivRealProdCLM.symm z)
        (Complex.equivRealProdCLM.symm a) := by
  rw [(hf.hasMFDerivAt.comp z
    Complex.equivRealProdCLM.symm.hasFDerivAt.hasMFDerivAt).mfderiv]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A smooth map of `ℂ` that solves the Cauchy-Riemann equation is, read on `ℝ × ℝ`, a curve
without boundary. -/
theorem isHolomorphicOn_plane
    {F : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hF : ∀ x v, F x (F x v) = -v) {f : ℂ → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f)
    (hfeq : ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I =
      F (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ))) :
    IsHolomorphicOn ∅ F univ univ (f ∘ Complex.equivRealProdCLM.symm) where
  isOpen := isOpen_univ
  contMDiffOn :=
    (hf.comp Complex.equivRealProdCLM.symm.contDiff.contMDiff).contMDiffOn
  equation z _ := by
    have hd := (hf _).mdifferentiableAt (by simp) (x := Complex.equivRealProdCLM.symm z)
    rw [mfderiv_comp_equivRealProd hd, mfderiv_comp_equivRealProd hd,
      equivRealProd_symm_fst, equivRealProd_symm_snd]
    erw [hfeq, hF]
    exact add_neg_cancel _
  edge z _ hz := absurd (by simp) hz

/-- The energy measured by a field of forms is at most a multiple of the metric energy. -/
theorem exists_energyOn_le_energy [FiniteDimensional ℝ E] [CompactSpace X]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
    (hΩ : Continuous Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → X, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f →
      energyOn Ω e univ (f ∘ Complex.equivRealProdCLM.symm) univ ≤
        ENNReal.ofReal C * energy G univ f := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  obtain ⟨B, hB⟩ := (isCompact_range (f := fun x => ‖Ω x‖)
    ((continuous_norm (E := W →L[ℝ] W →L[ℝ] ℝ)).comp hΩ)).bddAbove
  refine ⟨|B| * C, mul_nonneg (abs_nonneg _) hC0, fun f hf => ?_⟩
  set q : ℂ → ℝ := fun z =>
    G.inner (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)) +
      G.inner (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I)
  have hpt : ∀ z : ℝ × ℝ, energyDensity Ω e univ (f ∘ Complex.equivRealProdCLM.symm) z ≤
      |B| * C * (2⁻¹ * q (Complex.equivRealProdCLM.symm z)) := by
    intro z
    set w := Complex.equivRealProdCLM.symm z
    have hfd := (hf w).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) e (f w) := he.mdifferentiableAt (by simp)
    have hder : ∀ a : ℝ × ℝ,
        fderiv ℝ (e ∘ f ∘ Complex.equivRealProdCLM.symm) z a =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (f w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (Complex.equivRealProdCLM.symm a)) := fun a => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp z hed (hfd.comp z
        Complex.equivRealProdCLM.symm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)]
      exact congrArg _ (mfderiv_comp_equivRealProd hfd a)
    have h1 := hC (f w) (mem_univ _) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ))
    have h2 := hC (f w) (mem_univ _) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I)
    set a : W := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ))
    set b : W := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I)
    simp only [energyDensity, fderivWithin_univ, hder]
    rw [equivRealProd_symm_fst, equivRealProd_symm_snd]
    calc Ω (f w) a b ≤ ‖Ω (f w)‖ * ‖a‖ * ‖b‖ :=
          (Real.le_norm_self _).trans ((Ω (f w)).le_opNorm₂ a b)
      _ ≤ |B| * ‖a‖ * ‖b‖ := by
          gcongr
          exact (hB (mem_range_self (f w))).trans (le_abs_self B)
      _ ≤ |B| * (2⁻¹ * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]) (abs_nonneg B)
      _ ≤ |B| * (2⁻¹ * (C * q w)) := by
          gcongr
          rw [mul_add]
          exact add_le_add h1 h2
      _ = |B| * C * (2⁻¹ * q w) := by ring
  calc energyOn Ω e univ (f ∘ Complex.equivRealProdCLM.symm) univ
      ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|B| * C) *
          (2⁻¹ * ENNReal.ofReal (q (Complex.equivRealProdCLM.symm z))) := by
        rw [energyOn, univ_inter, setLIntegral_univ]
        refine lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (hpt z)).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hC0),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (|B| * C) * energy G univ f := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by simp), energy, setLIntegral_univ]
        congr 2
        exact (Complex.volume_preserving_equiv_real_prod.symm _).lintegral_comp_emb
          Complex.measurableEquivRealProd.symm.measurableEmbedding fun w => ENNReal.ofReal (q w)

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]

/-- A curve of the complex structure on the plane is, read on `ℂ`, complex differentiable. -/
theorem mdifferentiable_complex_of_isHolomorphicOn {f : ℝ × ℝ → Y}
    (hf : IsHolomorphicOn ∅ (complexStructure (d := d) Y) univ univ f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (f ∘ Complex.equivRealProdCLM) := by
  intro z
  set g := f ∘ Complex.equivRealProdCLM
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f (Complex.equivRealProdCLM z) :=
    ((contMDiffOn_univ.1 (by simpa using hf.contMDiffOn)) _).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g z :=
    hfd.comp z Complex.equivRealProdCLM.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hder : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g z a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f (Complex.equivRealProdCLM z)
        (Complex.equivRealProdCLM a) := fun a => by
    rw [(hfd.hasMFDerivAt.comp z
      Complex.equivRealProdCLM.hasFDerivAt.hasMFDerivAt).mfderiv]
    rfl
  have heq := hf.equation (Complex.equivRealProdCLM z) (by simp)
  have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g z Complex.I =
      Complex.I • (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g z (1 : ℂ)) := by
    rw [hder, hder, show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp,
      show Complex.equivRealProdCLM 1 = ((1 : ℝ), (0 : ℝ)) by simp]
    have key : ∀ A B : Fin d → ℂ, A + Complex.I • B = 0 → B = Complex.I • A := fun A B h => by
      rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
        neg_neg]
    exact key _ _ heq
  have hgd' : DifferentiableAt ℝ (chartAt (Fin d → ℂ) (g z) ∘ g) z := by
    simpa [mdifferentiableAt_iff_differentiableAt, extChartAt, Function.comp_def]
      using (mdifferentiableAt_iff_target.1 hgd).2
  have hfder : fderiv ℝ (chartAt (Fin d → ℂ) (g z) ∘ g) z =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g z := by
    simp [hgd.mfderiv, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rw [mdifferentiableAt_iff_target]
  refine ⟨hgd.continuousAt, mdifferentiableAt_iff_differentiableAt.2 ?_⟩
  have hC : DifferentiableAt ℂ (chartAt (Fin d → ℂ) (g z) ∘ g) z :=
    differentiableAt_complex_iff_differentiableAt_real.2 ⟨hgd', by rw [hfder]; exact hI⟩
  simpa [extChartAt, Function.comp_def] using hC

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y] {e : Y → W}
  {Ω : Y → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ y : Y, TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y}

/-- **Curves through a point without spheres.**  Where every sphere of the complex structure
through `x₀` is constant, so is every curve of finite energy on the plane that takes or tends at
infinity to the value `x₀`. -/
theorem eq_of_finite_energy [T2Space Y] (h : IsCurveSetting ∅ e Ω J)
    (hJ : J none = complexStructure (d := d) Y) {x₀ : Y}
    (hconst : ∀ u v : ℂ → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 = x₀ → ∀ z, u z = x₀)
    {f : ℝ × ℝ → Y} (hf : IsHolomorphicOn ∅ (J none) univ univ f)
    (hE : energyOn Ω e univ f univ ≠ ⊤)
    (h0 : f 0 = x₀ ∨ Tendsto f (cocompact (ℝ × ℝ)) (𝓝 x₀)) (z : ℝ × ℝ) : f z = x₀ := by
  obtain ⟨w, hw, hwf⟩ := h.exists_about_infty (Or.inl rfl) hf hE
  rw [hJ] at hf hw
  have hfc := mdifferentiable_complex_of_isHolomorphicOn hf
  have hwc := mdifferentiable_complex_of_isHolomorphicOn hw
  have hne : ∀ {ζ : ℂ}, ζ ≠ 0 → Complex.equivRealProdCLM ζ ≠ 0 := fun hζ h0 =>
    hζ (Complex.equivRealProdCLM.injective (h0.trans (map_zero _).symm))
  have hinv : ∀ ζ : ℂ, ζ ≠ 0 →
      (w ∘ Complex.equivRealProdCLM) ζ = (f ∘ Complex.equivRealProdCLM) ζ⁻¹ := fun ζ hζ => by
    simp only [comp_apply, hwf _ (hne hζ), planeInv_eq_inv,
      ContinuousLinearEquiv.symm_apply_apply]
  have hinv' : ∀ ζ : ℂ, ζ ≠ 0 →
      (f ∘ Complex.equivRealProdCLM) ζ = (w ∘ Complex.equivRealProdCLM) ζ⁻¹ := fun ζ hζ => by
    rw [hinv _ (inv_ne_zero hζ), inv_inv]
  suffices hall : ∀ ζ : ℂ, (f ∘ Complex.equivRealProdCLM) ζ = x₀ by
    simpa using hall (Complex.equivRealProdCLM.symm z)
  rcases h0 with h0 | h0
  · exact hconst _ _ hfc hwc hinv' ((congrArg f (map_zero Complex.equivRealProdCLM)).trans h0)
  · have hw0 : (w ∘ Complex.equivRealProdCLM) 0 = x₀ := by
      refine tendsto_nhds_unique (hwc.continuous.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) ?_
      refine Tendsto.congr' (EventuallyEq.symm (eventually_mem_nhdsWithin.mono hinv)) ?_
      refine (h0.comp ?_).comp (tendsto_inv₀_nhdsNE_zero.mono_right Metric.cobounded_le_cocompact)
      exact Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    have hw' := hconst _ _ hwc hfc hinv hw0
    intro ζ
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hfc.continuous
      continuous_const fun η hη => ?_) ζ
    rw [hinv' η hη, hw']

end FloerTheory.GenericPaths
