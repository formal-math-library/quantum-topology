/-
Sums, products and integrals of integrals of cosines.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineGradient
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseSmooth

/-!
# The algebra of integrals of cosines

Integrals of cosines of phase functions are closed under sums, products and integrals over compact
sets of parameters.  They are smooth and bounded, and their gradients grow at most linearly.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isCosineFamily`
* `FurtherProofs.MonopoleKnot.IsCosineFamily.add`, `IsCosineFamily.mul`,
  `IsCosineFamily.setIntegral`
* `FurtherProofs.MonopoleKnot.IsCosineFamily.contDiff`
* `FurtherProofs.MonopoleKnot.IsCosineFamily.exists_abs_deriv_le`
-/

open scoped Manifold ContDiff NNReal
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {f f' : L → MonopoleFloer.Field Y → ℝ}

/-- The parameter of the integral may lie in any vector space of finite dimension. -/
theorem IsPhaseFunction.isCosineFamily [FiniteDimensional ℝ L'] [MeasurableSpace L'] [BorelSpace L']
    {c : L × L' → MonopoleFloer.Field Y → ℝ}
    {G : L × L' → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hc : IsPhaseFunction e c G)
    (m : Measure L') [IsFiniteMeasureOnCompacts m] {K : Set L'} (hK : IsCompact K) :
    IsCosineFamily e fun p x => ∫ s in K, Real.cos (c (p, s) x) ∂m := by
  obtain ⟨E⟩ : Nonempty ((Fin (Module.finrank ℝ L') → ℝ) ≃L[ℝ] L') :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  refine ⟨_, m.map E.symm.toHomeomorph, E.toHomeomorph ⁻¹' K, _, _,
    Measure.IsFiniteMeasureOnCompacts.map m _, E.toHomeomorph.isCompact_preimage.2 hK,
    hc.comp_left (g := fun q : L × (Fin (Module.finrank ℝ L') → ℝ) => (q.1, E q.2)) (by fun_prop),
    fun p x _ => ?_⟩
  have h : E.symm.toHomeomorph ⁻¹' (E.toHomeomorph ⁻¹' K) = K := by
    ext v
    simp
  rw [E.symm.toHomeomorph.measurableEmbedding.setIntegral_map, h]
  simp

namespace IsCosineFamily

/-- Only the values at smooth pairs matter. -/
theorem congr (hf : IsCosineFamily e f) (h : ∀ p x, IsSmoothField x → f' p x = f p x) :
    IsCosineFamily e f' := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  exact ⟨n, m, K, c, G, hm, hK, hc, fun p x hx => (h p x hx).trans (hf p x hx)⟩

/-- A smooth change of parameters. -/
theorem comp_left (hf : IsCosineFamily e f) {g : L' → L} (hg : ContDiff ℝ ∞ g) :
    IsCosineFamily e fun p => f (g p) := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  exact ⟨n, m, K, _, _, hm, hK, hc.comp_left (g := fun q : L' × (Fin n → ℝ) => (g q.1, q.2))
    (by fun_prop), fun p x hx => hf (g p) x hx⟩

/-- Bounded smooth functions of the parameter, as constant functions of pairs. -/
theorem of_contDiff {r : L → ℝ} (hr : ContDiff ℝ ∞ r) {C : ℝ} (hC : ∀ p, |r p| ≤ C) :
    IsCosineFamily e fun p _ => r p := by
  have h (p : L) : 0 < C + 1 ∧ |r p / (C + 1)| < 1 := by
    have h1 : 0 < C + 1 := by linarith [abs_nonneg (r p), hC p]
    rw [abs_div, abs_of_pos h1, div_lt_one h1]
    exact ⟨h1, by linarith [hC p]⟩
  have hc : ContDiff ℝ ∞ fun q : L × ℝ => Real.arccos (r q.1 / (C + 1)) :=
    contDiff_iff_contDiffAt.2 fun q => .comp (g := Real.arccos) q
      (Real.contDiffAt_arccos (abs_lt.1 (h q.1).2).1.ne' (abs_lt.1 (h q.1).2).2.ne)
      ((hr.comp contDiff_fst).div_const _).contDiffAt
  refine ((IsPhaseFunction.const hc).isCosineFamily (‖C + 1‖₊ • Measure.dirac 0)
    (isCompact_singleton (x := 0))).congr fun p x _ => ?_
  have h1 : (‖C + 1‖₊ • Measure.dirac (0 : ℝ)).real {0} = C + 1 := by
    simp [measureReal_def, (h p).1.le]
  dsimp only
  rw [setIntegral_const, h1, Real.cos_arccos (abs_lt.1 (h p).2).1.le (abs_lt.1 (h p).2).2.le,
    smul_eq_mul, mul_div_cancel₀ _ (h p).1.ne']

/-- Constant functions. -/
theorem const (r : ℝ) : IsCosineFamily e fun (_ : L) _ => r :=
  of_contDiff contDiff_const fun _ => le_rfl

variable [CompactSpace Y] [Nonempty Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- The cosines of a phase function are continuous in the parameter. -/
private theorem continuous_cos [FiniteDimensional ℝ L'] {c : L × L' → MonopoleFloer.Field Y → ℝ}
    {G : L × L' → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hc : IsPhaseFunction e c G)
    (p : L) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    Continuous fun s => Real.cos (c (p, s) x) :=
  Real.continuous_cos.comp (hc.contDiff he (s := fun s => (p, s)) (by fun_prop) (z := fun _ => x)
    ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩).continuous

/-- **Sums of integrals of cosines.** -/
theorem add (hf : IsCosineFamily e f) (hf' : IsCosineFamily e f') :
    IsCosineFamily e fun p x => f p x + f' p x := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  obtain ⟨n', m', K', c', G', hm', hK', hc', hf'⟩ := hf'
  have : IsFiniteMeasure (m.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have : IsFiniteMeasure (m'.restrict K') := isFiniteMeasure_restrict.2 hK'.measure_lt_top.ne
  let i (v : Fin n → ℝ) : (Fin n → ℝ) × (Fin n' → ℝ) × ℝ := (v, 0, 0)
  let i' (v : Fin n' → ℝ) : (Fin n → ℝ) × (Fin n' → ℝ) × ℝ := (0, v, 1)
  have hi : Continuous i := by fun_prop
  have hi' : Continuous i' := by fun_prop
  have hC := ((hc.comp_left (g := fun q : L × (Fin n → ℝ) × (Fin n' → ℝ) × ℝ => (q.1, q.2.1))
    (by fun_prop)).mul he (r := fun q => 1 - q.2.2.2) (by fun_prop)).add ((hc'.comp_left
      (g := fun q : L × (Fin n → ℝ) × (Fin n' → ℝ) × ℝ => (q.1, q.2.2.1)) (by fun_prop)).mul he
        (r := fun q => q.2.2.2) (by fun_prop))
  have hKK := (hK.image hi).union (hK'.image hi')
  refine (hC.isCosineFamily ((m.restrict K).map i + (m'.restrict K').map i') hKK).congr
    fun p x hx => ?_
  have h1 := continuous_cos he hC p hx
  have h2 (μ : Measure ((Fin n → ℝ) × (Fin n' → ℝ) × ℝ)) [IsFiniteMeasure μ] := Integrable.of_bound
    (μ := μ) h1.aestronglyMeasurable 1 (ae_of_all _ fun s => Real.abs_cos_le_one _)
  rw [Measure.restrict_add, integral_add_measure (h2 _) (h2 _),
    setIntegral_map hKK.measurableSet h1.aestronglyMeasurable hi.aemeasurable,
    setIntegral_map hKK.measurableSet h1.aestronglyMeasurable hi'.aemeasurable,
    Measure.restrict_restrict (hi.measurable hKK.measurableSet),
    Measure.restrict_restrict (hi'.measurable hKK.measurableSet),
    inter_eq_right.2 fun v hv => .inl (mem_image_of_mem i hv),
    inter_eq_right.2 fun v hv => .inr (mem_image_of_mem i' hv), hf p x hx, hf' p x hx]
  simp [i, i']

/-- **Products of integrals of cosines.** -/
theorem mul (hf : IsCosineFamily e f) (hf' : IsCosineFamily e f') :
    IsCosineFamily e fun p x => f p x * f' p x := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  obtain ⟨n', m', K', c', G', hm', hK', hc', hf'⟩ := hf'
  have h (r : ℝ) := (hc.comp_left (g := fun q : L × (Fin n → ℝ) × (Fin n' → ℝ) => (q.1, q.2.1))
    (by fun_prop)).add ((hc'.comp_left (g := fun q : L × (Fin n → ℝ) × (Fin n' → ℝ) => (q.1, q.2.2))
      (by fun_prop)).mul he (r := fun _ => r) contDiff_const)
  refine (((h 1).isCosineFamily ((2⁻¹ : ℝ≥0) • m.prod m') (hK.prod hK')).add he
    ((h (-1)).isCosineFamily ((2⁻¹ : ℝ≥0) • m.prod m') (hK.prod hK'))).congr fun p x hx => ?_
  have h1 (r : ℝ) := (continuous_cos he (h r) p hx).continuousOn.integrableOn_compact
    (μ := (2⁻¹ : ℝ≥0) • m.prod m') (hK.prod hK')
  rw [← integral_add (h1 1) (h1 (-1)), hf p x hx, hf' p x hx, ← setIntegral_prod_mul,
    Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, Real.cos_add, Real.cos_sub]
  push_cast
  ring

/-- **Integrals over a part of the parameters.** -/
theorem setIntegral [FiniteDimensional ℝ L'] [MeasurableSpace L'] [BorelSpace L']
    {f : L × L' → MonopoleFloer.Field Y → ℝ} (hf : IsCosineFamily e f) (m : Measure L')
    [IsFiniteMeasureOnCompacts m] {K : Set L'} (hK : IsCompact K) :
    IsCosineFamily e fun p x => ∫ s in K, f (p, s) x ∂m := by
  obtain ⟨n, m', K', c, G, hm, hK', hc, hf⟩ := hf
  have h := hc.comp_left (g := fun q : L × L' × (Fin n → ℝ) => ((q.1, q.2.1), q.2.2)) (by fun_prop)
  refine (h.isCosineFamily (m.prod m') (hK.prod hK')).congr fun p x hx => ?_
  rw [setIntegral_prod _ ((continuous_cos he h p hx).continuousOn.integrableOn_compact
    (hK.prod hK'))]
  exact integral_congr_ae (ae_of_all _ fun s => hf (p, s) x hx)

/-- **Integrals of cosines are smooth** in the parameter and along smooth families of pairs. -/
theorem contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hf : IsCosineFamily e f) {s : P → L} (hs : ContDiff ℝ ∞ s) {z : P → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) : ContDiff ℝ ∞ fun p => f (s p) (z p) := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  have h1 := hc.contDiff he (s := fun q : P × (Fin n → ℝ) => (s q.1, q.2)) (by fun_prop)
    (z := fun q => z q.1)
    ⟨IsSmoothFunctionFamily.comp_left (u := fun p y => (z p).1 y) hz.1 contDiff_fst,
      IsSmoothFunctionFamily.comp_left (u := fun p y => (z p).2 y) hz.2 contDiff_fst⟩
  have h2 := ParametricSetIntegral.contDiffOn_setIntegral (μ := m) (w := fun _ => 1) isOpen_univ
    uniqueDiffOn_univ hK (subset_univ K) continuousOn_const (Real.contDiff_cos.comp h1).contDiffOn
  simp only [one_smul, contDiffOn_univ] at h2
  exact (congrArg (ContDiff ℝ ∞) (funext fun p => hf (s p) (z p)
    ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id),
      hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩)).mpr h2

omit he [CompactSpace Y] [Nonempty Y] in
/-- Integrals of cosines are bounded. -/
theorem exists_abs_le (hf : IsCosineFamily e f) :
    ∃ C : ℝ, ∀ p x, IsSmoothField x → |f p x| ≤ C := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  refine ⟨1 * m.real K, fun p x hx => ?_⟩
  rw [hf p x hx]
  exact norm_setIntegral_le_of_norm_le_const (f := fun s => Real.cos (c (p, s) x))
    hK.measure_lt_top fun _ _ => Real.abs_cos_le_one _

/-- The gradients of integrals of cosines grow at most linearly with the spinor. -/
theorem exists_abs_deriv_le [T2Space Y] (hf : IsCosineFamily e f) {K : Set L} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ x h, IsSmoothField x → IsSmoothField h →
      |deriv (fun a : ℝ => f p (x + a • h)) 0| ≤
        C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) * fieldNorm e 0 h := by
  obtain ⟨n, m, K', c, G, hm, hK', hc, hf⟩ := hf
  obtain ⟨C, hC⟩ := hc.exists_abs_deriv_le he (hK.prod hK')
  refine ⟨C * m.real K', fun p hp x h hx hh => ?_⟩
  have hz := isSmoothFamily_add_smul hx hh
  have h1 := hc.contDiff he (s := fun q : ℝ × (Fin n → ℝ) => (p, q.2)) (by fun_prop)
    (z := fun q => x + q.1 • h)
    ⟨IsSmoothFunctionFamily.comp_left (u := fun a y => (x + a • h).1 y) hz.1 contDiff_fst,
      IsSmoothFunctionFamily.comp_left (u := fun a y => (x + a • h).2 y) hz.2 contDiff_fst⟩
  have h2 := ParametricSetIntegral.fderiv_setIntegral_apply (μ := m) (w := fun _ => 1) isOpen_univ
    uniqueDiffOn_univ hK' (subset_univ K') continuousOn_const
    ((Real.contDiff_cos.comp h1).of_le (by simp)).contDiffOn (mem_univ 0) 1
  have h3 : (fun a : ℝ => f p (x + a • h)) =
      fun a => ∫ s in K', Real.cos (c (p, s) (x + a • h)) ∂m :=
    funext fun a => hf p _ ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id),
      hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩
  simp only [one_smul, univ_prod_univ, fderivWithin_univ, Function.comp_apply,
    fderiv_apply_one_eq_deriv] at h2
  rw [h3, h2, mul_right_comm C, mul_right_comm, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hK'.measure_lt_top fun s hs => ?_
  have h4 := (h1.differentiable (by simp) (0, s)).hasFDerivAt
  have h5 := (h4.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))).deriv
  refine le_trans ?_ (hC (p, s) ⟨hp, hs⟩ x h hx hh)
  simp only [Function.comp_def, id] at h5 ⊢
  rw [h4.cos.fderiv, h5, smul_apply, norm_smul, norm_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

end IsCosineFamily

end FurtherProofs.MonopoleKnot
