/-
Operators that cover the Cauchy-Riemann operator of a complex vector space.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StripMultiples

/-!
# Operators over the Cauchy-Riemann operator of the planes

An operator of the strip may cover `∂/∂s + i ∂/∂t` on functions with values in `ℂ^m`, under
projections of its sections.  Suppose that for each coordinate there is an admitted section, except
that it may grow, whose projection is a holomorphic function in this coordinate only.  Then the
covered operator has dense range on the projections of the sections: these contain the products of
the holomorphic function with functions of compact support that are real on the edges.

## Main definitions and results

* `SeidelSmith.IsMultiplier φ`: the holomorphic functions that are admitted.
* `SeidelSmith.isFibred_of_isMultiplier`: the dense range.
-/

open scoped ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (HasBoundedDeriv EndLimit)

noncomputable section

namespace SeidelSmith

/-- The function `φ` is holomorphic on the strip and not zero, decays at one end and grows more
slowly than `e^{π|t|}` at the other. -/
structure IsMultiplier (φ : ℝ × ℝ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ φ strip
  equation : ∀ q ∈ openStrip, fderiv ℝ φ q (1, 0) + Complex.I * fderiv ℝ φ q (0, 1) = 0
  exists_ne_zero : ∃ q ∈ openStrip, φ q ≠ 0
  exists_bound : ∃ (σ : ℤˣ) (δ C : ℝ), 0 < δ ∧
    (∀ q ∈ strip, 0 ≤ (σ : ℤ) * q.2 → ‖φ q‖ ≤ C * Real.exp (-(δ * |q.2|))) ∧
      ∀ q ∈ strip, (σ : ℤ) * q.2 ≤ 0 → ‖φ q‖ ≤ C * Real.exp ((Real.pi - δ) * |q.2|)

/-- The exponential functions `c e^{± i π z / 4}`. -/
theorem isMultiplier_exp (σ : ℤˣ) {c : ℂ} (hc : c ≠ 0) : IsMultiplier fun q =>
    c * Complex.exp ((σ : ℤ) * (Real.pi / 4) * Complex.I * (q.1 + q.2 * Complex.I)) := by
  set a : ℂ := (σ : ℤ) * (Real.pi / 4) * Complex.I with ha
  let e : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have he (q : ℝ × ℝ) : e q = q.1 + q.2 * Complex.I := Complex.equivRealProdCLM_symm_apply q
  have hn (q : ℝ × ℝ) : ‖c * Complex.exp (a * (q.1 + q.2 * Complex.I))‖ =
      ‖c‖ * Real.exp (-(Real.pi / 4 * ((σ : ℤ) * q.2))) := by
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [ha]
    ring
  have habs (q : ℝ × ℝ) : |((σ : ℤ) : ℝ) * q.2| = |q.2| := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine ⟨?_, fun q _ => ?_, ⟨(1 / 2, 0), ⟨by norm_num, mem_univ _⟩,
    mul_ne_zero hc (Complex.exp_ne_zero _)⟩, σ, Real.pi / 4, ‖c‖, by positivity,
      fun q _ hq => ?_, fun q _ hq => ?_⟩
  · simp only [← he]
    exact (contDiff_const.mul
      (Complex.contDiff_exp.comp (contDiff_const.mul e.contDiff))).contDiffOn
  · have h := ((e.hasFDerivAt (x := q)).const_mul a).cexp.const_mul c
    simp only [he] at h
    rw [h.fderiv]
    simp only [smul_apply, smul_eq_mul, he, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_one]
    linear_combination c * Complex.exp (a * (q.1 + q.2 * Complex.I)) * a * Complex.I_sq
  · rw [hn, ← habs, abs_of_nonneg hq]
  · rw [hn, ← habs, abs_of_nonpos hq, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg c)
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (neg_nonneg.2 hq)

variable {n m : ℕ}

/-- The coordinates of a decaying holomorphic function. -/
theorem isMultiplier_apply {f : ℝ × ℝ → Fin m → ℂ} (hf : f ∈ stripTargets m)
    (h : ∀ q ∈ openStrip, fderiv ℝ f q (1, 0) + Complex.I • fderiv ℝ f q (0, 1) = 0) {k : Fin m}
    (hk : ∃ q ∈ openStrip, f q k ≠ 0) : IsMultiplier fun q => f q k := by
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 0
  have hb : ∀ q ∈ strip, ‖f q k‖ ≤ C * Real.exp (-δ * |q.2|) := fun q hq =>
    (norm_le_pi_norm (f q) k).trans (by simpa using hC q hq)
  have hC0 : 0 ≤ C := by
    obtain ⟨q, hq, -⟩ := hk
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb q (TR.openStrip_subset_strip hq)))
      (Real.exp_pos _)
  refine ⟨contDiffOn_pi.1 hf.2.1 k, fun q hq => ?_, hk, 1, min δ 1, C, lt_min hδ one_pos,
    fun q hq _ => (hb q hq).trans ?_, fun q hq _ => (hb q hq).trans ?_⟩
  · have h1 := (ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp q
      ((hf.2.1.contDiffAt (mem_of_superset (isOpen_openStrip.mem_nhds hq)
        TR.openStrip_subset_strip)).differentiableAt (by simp)).hasFDerivAt
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0) + Complex.I * L (0, 1)) h1.fderiv).trans
      (congrFun (h q hq) k)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left δ 1) (abs_nonneg _))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [Real.pi_gt_three, min_le_right δ 1]

/-- A smooth function on the strip with compact support is an admitted right-hand side. -/
theorem mem_stripTargets_of_eq_zero {f : ℝ × ℝ → Fin n → ℂ} (h0 : ∀ q ∉ strip, f q = 0)
    (hf : ContDiffOn ℝ ∞ f strip) {R : ℝ} (hR : ∀ q, R ≤ |q.2| → f q = 0) : f ∈ stripTargets n := by
  refine Orientation.mem_stripTargets_of_ends h0 hf fun σ =>
    ((EndLimit.const 0 σ).congr (T₀ := R) fun q _ ht => hR q (ht.trans ?_)).convergesAtEnd
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using le_abs_self q.2
  · simpa using neg_le_abs q.2

/-- A functional on `L^p` that vanishes on each coordinate is zero. -/
theorem eq_zero_of_comp_single {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Lp (Fin m → ℂ) p μ →L[ℝ] ℝ}
    (h : ∀ k, l.comp ((ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) k).compLpL p μ) = 0) :
    l = 0 := by
  refine ContinuousLinearMap.ext fun F => ?_
  have hF : F = ∑ k, (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) k).compLpL p μ
      ((ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℝ] ℂ).compLpL p μ F) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k =>
        (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) k).compLpL p μ
          ((ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℝ] ℂ).compLpL p μ F),
      eventually_all.2 fun k => (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) k).coeFn_compLpL
        ((ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℝ] ℂ).compLpL p μ F),
      eventually_all.2 fun k =>
        (ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℝ] ℂ).coeFn_compLpL F] with q h1 h2 h3
    rw [h1]
    simp only [Finset.sum_apply, h2, h3]
    exact (Finset.univ_sum_single (F q)).symm
  rw [hF, map_sum]
  exact Finset.sum_eq_zero fun k _ => DFunLike.congr_fun (h k) _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {D : (ℝ × ℝ → Fin n → ℂ) → ℝ × ℝ → Fin n → ℂ}
  {Q : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- **The dense range.**  The operator covers the Cauchy-Riemann operator of `ℂ^m`, and for each
coordinate there is a section, real on the edges, over a holomorphic function. -/
theorem isFibred_of_isMultiplier (hp' : p ≠ ⊤) (hQ : HasBoundedDeriv Q strip)
    (hE : HasBoundedDeriv E strip) (hQE : ∀ q ∈ strip, ∀ v, Q q (E q v) = v)
    (hD : ∀ ξ ∈ stripSections n, ∀ q ∈ openStrip, Q q (D ξ q) =
      fderiv ℝ (fun z => Q z (ξ z)) q (1, 0) + Complex.I • fderiv ℝ (fun z => Q z (ξ z)) q (0, 1))
    (h : ∀ k, ∃ (φ : ℝ × ℝ → ℂ) (ζ : ℝ × ℝ → Fin n → ℂ), IsMultiplier φ ∧
      ContDiffOn ℝ ∞ ζ strip ∧ (∀ t, ζ (0, t) ∈ realVectors n ∧ ζ (1, t) ∈ realVectors n) ∧
        ∀ q ∈ strip, Q q (ζ q) = Pi.single k (φ q)) : IsFibred p D Q E := by
  have hopen : ∀ {q}, q ∈ openStrip → strip ∈ 𝓝 q := fun hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) TR.openStrip_subset_strip
  refine ⟨hQ, hE, hQE, fun ξ hξ h0 q hq => ?_, fun l hl => eq_zero_of_comp_single fun k => ?_⟩
  · have h1 : (fun z => Q z (ξ z)) =ᶠ[𝓝 q] fun _ => 0 :=
      eventually_of_mem (hopen hq) fun z hz => h0 z hz
    rw [hD ξ hξ q hq, h1.fderiv_eq]
    simp
  obtain ⟨φ, ζ, hφ, hζ, hre, hζφ⟩ := h k
  obtain ⟨σ, δ, C, hδ, hdec, hgr⟩ := hφ.exists_bound
  refine eq_zero_of_multiples hp' hφ.contDiffOn hφ.equation hφ.exists_ne_zero hδ hdec hgr
    fun h hh hc hhe hm => ?_
  -- the section over the product
  set ξ : ℝ × ℝ → Fin n → ℂ := indicator strip fun q =>
    (h q).re • ζ q + (h q).im • E q (Pi.single k (Complex.I * φ q)) with hξ
  have hξq : ∀ q ∈ strip, ξ q =
      (h q).re • ζ q + (h q).im • E q (Pi.single k (Complex.I * φ q)) := fun q hq =>
    indicator_of_mem hq _
  have hQξ : ∀ q ∈ strip, Q q (ξ q) = Pi.single k (φ q * h q) := fun q hq => by
    rw [hξq q hq, map_add, map_smul, map_smul, hQE q hq, hζφ q hq, ← Pi.single_smul,
      ← Pi.single_smul, ← Pi.single_add]
    refine congrArg _ ?_
    conv_rhs => rw [← Complex.re_add_im (h q)]
    simp only [Complex.real_smul]
    ring
  have hmem : ξ ∈ stripSections n := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    refine ⟨mem_stripTargets_of_eq_zero (R := R + 1) (fun q hq => indicator_of_notMem hq _)
      (ContDiffOn.congr ?_ hξq) fun q hq => ?_, fun t => ⟨?_, ?_⟩⟩
    · have h1 : ContDiffOn ℝ ∞ (fun q => (Pi.single k (Complex.I * φ q) : Fin m → ℂ)) strip :=
        (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) k).contDiff.comp_contDiffOn
          (contDiffOn_const.mul hφ.contDiffOn)
      exact ((Complex.reCLM.contDiff.comp hh).contDiffOn.smul hζ).add
        ((Complex.imCLM.contDiff.comp hh).contDiffOn.smul (hE.1.clm_apply h1))
    · have h1 : h q = 0 := image_eq_zero_of_notMem_tsupport fun hq' => by
        have := (norm_snd_le q).trans (hR q hq')
        rw [Real.norm_eq_abs] at this
        linarith
      by_cases hqs : q ∈ strip
      · rw [hξq q hqs, h1, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero]
      · exact indicator_of_notMem hqs _
    · intro j
      rw [hξq _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, (hhe t).1, zero_smul, add_zero]
      simp [(hre t).1 j]
    · intro j
      rw [hξq _ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, (hhe t).2, zero_smul, add_zero]
      simp [(hre t).2 j]
  set e : ℂ →L[ℝ] Fin m → ℂ := ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) k with he
  have hDξ : ∀ q ∈ openStrip, Q q (D ξ q) =
      e (φ q * (fderiv ℝ h q (1, 0) + Complex.I * fderiv ℝ h q (0, 1))) := fun q hq => by
    have h1 : (fun z => Q z (ξ z)) =ᶠ[𝓝 q] fun z => e (φ z * h z) :=
      eventually_of_mem (hopen hq) hQξ
    have h2 := e.hasFDerivAt.comp q
      (((hφ.contDiffOn.contDiffAt (hopen hq)).differentiableAt (by simp)).hasFDerivAt.mul
        (hh.differentiable (by simp) q).hasFDerivAt)
    rw [hD ξ hmem q hq, (h1.fderiv_eq.trans h2.fderiv :)]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, he,
      ContinuousLinearMap.single_apply]
    rw [← Pi.single_smul, ← Pi.single_add, smul_eq_mul]
    exact congrArg _ (by linear_combination h q * hφ.equation q hq)
  have hae : (fun q => Q q (D ξ q)) =ᵐ[volume.restrict strip] fun q =>
      e (φ q * (fderiv ℝ h q (1, 0) + Complex.I * fderiv ℝ h q (0, 1))) := by
    filter_upwards [TR.ae_mem_openStrip] with q hq using hDξ q hq
  have hm' := (e.comp_memLp' hm).ae_eq hae.symm
  refine (congrArg l (Lp.ext ?_)).trans (hl ξ hmem hm')
  filter_upwards [hae, hm'.coeFn_toLp, hm.coeFn_toLp, e.coeFn_compLpL (hm.toLp _)] with q a b c h
  exact h.trans (by rw [c, b, a])

end SeidelSmith
