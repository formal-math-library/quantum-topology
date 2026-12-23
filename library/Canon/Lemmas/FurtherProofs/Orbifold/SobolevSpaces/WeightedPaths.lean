/-
Sections over the cylinder on a closed bifold with an exponential weight are paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TestJets
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Operators
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.SquarePaths
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Weights

/-!
# The weighted Sobolev spaces on a bifold consist of paths

The sections of the weighted Sobolev spaces over the cylinder on a closed bifold are paths of square
integrable pairs, which do not depend on the weight.  The linear forms over the charts are inner
products with continuous paths with compact support.

## Main results

* `FurtherProofs.Orbifold.Official.exists_areWeightedPaths`: the paths.
* `FurtherProofs.Orbifold.Official.isCompactBorder_classBorder`: borders of smooth sections with
  compact support.
-/

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Set MeasureTheory UniformSpace InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border)
open FurtherProofs.InstantonKnot (imaginary pairsIn valuesIn)
open FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Forms

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The norm of a vector of a completion is bounded by its inner products. -/
private theorem norm_le_of_abs_inner_le {z : Completion S} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : S, |⟪z, (u : Completion S)⟫| ≤ c * ‖u‖) : ‖z‖ ≤ c := by
  have h1 (v : Completion S) : |⟪z, v⟫| ≤ c * ‖v‖ := by
    induction v using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih u => exact (h u).trans_eq (congrArg (c * ·) (Completion.norm_coe u).symm)
  have h2 := h1 z
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h2
  exact (norm_nonneg z).eq_or_lt.elim (fun h3 => h3 ▸ hc) fun h3 => le_of_mul_le_mul_right h2 h3

/-- **Bounded linear forms** are inner products with vectors of the completion, and these depend
continuously on a parameter if the forms do. -/
private theorem exists_continuous_inner_eq {X : Type*} [TopologicalSpace X] {l : X → S →ₗ[ℝ] ℝ}
    {C : ℝ} (hl : ∀ x u, |l x u| ≤ C * ‖u‖)
    (hc : ∀ x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ u, |l y u - l x u| ≤ ε * ‖u‖) :
    ∃ η : X → Completion S, Continuous η ∧ (∀ x (u : S), ⟪η x, (u : Completion S)⟫ = l x u) ∧
      ∀ x, l x = 0 → η x = 0 := by
  let e : S →ₗ[ℝ] Completion S := (Completion.toComplL (𝕜 := ℝ)).toLinearMap
  let η (x : X) : Completion S := (InnerProductSpace.toDual ℝ _).symm ((l x).extendOfNorm e)
  have h (x : X) (u : S) : ⟪η x, (u : Completion S)⟫ = l x u :=
    InnerProductSpace.toDual_symm_apply.trans <| LinearMap.extendOfNorm_eq
      (Completion.denseRange_coe : DenseRange e)
      ⟨C, fun u => (hl x u).trans_eq (congrArg (C * ·) (Completion.norm_coe u).symm)⟩ u
  refine ⟨η, continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_, h,
    fun x hx => norm_le_zero_iff.1 (norm_le_of_abs_inner_le le_rfl fun u => by simp [h, hx])⟩
  filter_upwards [hc x (ε / 2) (half_pos hε)] with y hy
  rw [dist_eq_norm]
  refine (norm_le_of_abs_inner_le (half_pos hε).le fun u => ?_).trans_lt (half_lt_self hε)
  rw [inner_sub_left, h, h]
  exact hy u

end Forms

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- The path of a smooth section with compact support. -/
private theorem MetricBundle.path_ae_eq {a : ℝ} {f : Lp V 2 T.cylinder.volume}
    {p : ℝ → Completion (SmoothSection F)} {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w)
    (hc : HasCompactSupport w)
    (hf : f =ᵐ[T.cylinder.volume] fun x => Real.exp (a * x.1) • w x)
    (hp : F.sliceEquiv f =ᵐ[volume] fun t => Real.exp (a * t) • p t) :
    ∀ᵐ t, p t = (hw.path t : SmoothSection F) := by
  have h1 := hw.memLp 2 hc
  have h2 : f =ᵐ[T.cylinder.volume] fun x => Real.exp (a * x.1) • (h1.toLp w) x := by
    filter_upwards [hf, h1.coeFn_toLp] with x h2 h3
    rw [h2, h3]
  filter_upwards [hp, MetricBundle.coeFn_sliceEquiv_smul (F := F) (φ := fun t => Real.exp (a * t))
    (by fun_prop) h2, hw.coeFn_sliceEquiv h1.coeFn_toLp] with t h3 h4 h5
  rw [h3, h5] at h4
  exact smul_right_injective _ (Real.exp_pos _).ne' h4

/-- A linear form which is the inner product with a path on a dense set of sections. -/
private theorem AreWeightedPaths.eq_integral {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
    {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X} {ε : ℝ}
    (h : AreWeightedPaths R p τ ε) {q : X → ℝ} (hq : q ∈ Q₀)
    {η : ℝ → Completion (SmoothSection F)} (hη : Continuous η) (hc : HasCompactSupport η)
    {W : Type*} {J : W → U₀} (hJ : DenseRange fun w => R.emb (J w))
    (he : ∀ w, q (J w) = ∫ t, ⟪η t, p (J w) t⟫) (u : U₀) : q u = ∫ t, ⟪η t, p u t⟫ := by
  have h1 : MemLp (fun t => Real.exp (-(ε * t)) • η t) 2 volume :=
    memLp_exp_smul (by fun_prop) hη hc
  have h2 (u : U₀) : F.sliceInner h1.toLp (R.emb u) = ∫ t, ⟪η t, p u t⟫ := by
    rw [MetricBundle.sliceInner_apply h1.coeFn_toLp, h.jetValue_emb]
    refine integral_congr_ae ?_
    filter_upwards [h.sliceEquiv_tgt ⟨u, h.le u.2⟩] with t ht
    rw [ht, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
  have h3 := hJ.equalizer ℓ.continuous (F.sliceInner _).continuous
    (funext fun w => (hℓ (J w)).symm.trans ((he w).trans (h2 (J w)).symm))
  exact (hℓ u).trans ((congrFun h3 _).trans (h2 u))

end Paths

end FurtherProofs.Orbifold

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M]

private theorem mapClass_shift_mem {δ : ℝ} {k : ℕ} {f : SectionClass A} (c : ℝ)
    (hf : f ∈ sobolevSubmodule P δ k) : mapClass (shift c) f ∈ sobolevSubmodule P δ k := by
  have h : mapClass (shift c) f = (isSectionChange_shift P c).classEquiv f :=
    congrArg (isSectionChange_shift P c).classEquiv (Quotient.out_eq f)
  exact h ▸ (isSectionChange_shift P c).classEquiv_mem hf

variable [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- A smooth section with compact support over the cylinder. -/
private theorem isSmooth_testSection (u : testSubmodule P) :
    (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsSmooth
      fun q : ℝ × Bifold A => toPair g hA (u.1 q.1) q.2 :=
  (isSmooth_toPair_iff g ho hA hB (u := fun t => ⟨u.1 t, u.2.1 t⟩)).2 u.2.2.1

private theorem hasCompactSupport_testSection (u : testSubmodule P) :
    HasCompactSupport fun q : ℝ × Bifold A => toPair g hA (u.1 q.1) q.2 := by
  obtain ⟨R, hR⟩ := u.2.2.2
  refine .intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun q hq => ?_
  have h : R < |q.1| := not_le.1 fun h => hq ⟨abs_le.1 h, mem_univ _⟩
  simpa only [hR _ h, zero_smul] using toPair_smul g hA 0 0 q.2

variable [MeasurableSpace M] [BorelSpace M]

/-- The components of a pair over a compact part of a chart are bounded in the mean. -/
private theorem exists_setLIntegral_le {i : A.Index} {K : Set (Coord 3)} (hK : IsCompact K)
    (hKi : K ⊆ A.domain i) : ∃ C : ℝ≥0, ∀ u : pairForms P,
      ∫⁻ x in K, ‖(u.1.1 i x, u.1.2 i x)‖ₑ ≤ C * ‖pairEquiv g ho hA hB u‖ₑ := by
  obtain ⟨C, hC⟩ := MetricBundle.exists_lintegral_components_le (μ := volume) hK
    (fun z hz => isReadAt_toPair g ho hA hB (P := P) (hKi hz))
    (fun u => (pairEquiv g ho hA hB u).isSmooth) 0
  have hK' : volume K ≠ ⊤ := hK.measure_ne_top
  refine ⟨C ^ (1 / 2 : ℝ) * (volume K).toNNReal ^ (1 / 2 : ℝ), fun u => ?_⟩
  have h1 : ContinuousOn (fun x => (u.1.1 i x, u.1.2 i x)) K := ((u.2.1.1 i).continuousOn.prodMk
    (continuousOn_pi.2 fun μ => (u.2.2.1 i μ).continuousOn)).mono hKi
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    (h1.aestronglyMeasurable (μ := volume) hK.measurableSet)
  have h3 := hC u univ MeasurableSet.univ
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Measure.restrict_univ,
    MetricBundle.orderSize_zero] at h3
  have h4 (x : Coord 3) : ‖iteratedFDeriv ℝ 0 (fun x => (u.1.1 i x, u.1.2 i x)) x‖ₑ =
      ‖(u.1.1 i x, u.1.2 i x)‖ₑ := enorm_eq_iff_norm_eq.2 norm_iteratedFDeriv_zero
  simp only [h4] at h3
  have h5 := (pairEquiv g ho hA hB u).eLpNorm_eq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top] at h5
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top] at h2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h2 h5
  have h0 : K ⊆ K ∩ (fun z => (A.chart i z : Bifold A)) ⁻¹' univ := fun z hz => ⟨hz, mem_univ _⟩
  have h6 := ENNReal.rpow_le_rpow ((lintegral_mono_set h0).trans h3) one_half_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le] at h6
  refine h2.trans ((mul_le_mul' (h6.trans_eq (congrArg (_ * ·) h5)) (le_of_eq ?_)).trans_eq
    (b := (C : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖pairEquiv g ho hA hB u‖ₑ * (volume K) ^ (1 / 2 : ℝ)) ?_)
  · norm_num
  · rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ one_half_pos.le,
      ENNReal.coe_rpow_of_nonneg _ one_half_pos.le, ENNReal.coe_toNNReal hK', mul_right_comm]

/-- **A form over a chart** is the inner product with a continuous path of pairs. -/
private theorem exists_inner_of_isTestMap {i : A.Index}
    {φ : ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] ℝ} (hφ : IsTestMap (univ ×ˢ A.domain i) φ) :
    ∃ η : ℝ → Completion (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs),
      Continuous η ∧ HasCompactSupport η ∧ ∀ u : testSubmodule P,
        ∫ p, φ p (valueAt (u : ℝ → FramePair A) i p) = ∫ t, ⟪η t,
          (pairEquiv g ho hA hB ⟨u.1 t, u.2.1 t⟩ : Completion (SmoothSection _))⟫ := by
  let K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.isCompact.image continuous_snd
  have hKi : K ⊆ A.domain i := image_subset_iff.2 fun p hp => (hφ.tsupport_subset hp).2
  obtain ⟨C, hC⟩ := exists_setLIntegral_le g ho hA hB (P := P) hK hKi
  let a (u : pairForms P) (x : Coord 3) : End3 × (Fin 3 → End3) := (u.1.1 i x, u.1.2 i x)
  have h0 {t : ℝ} {x : Coord 3} (hx : x ∉ K) : φ (t, x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
  have hb {ψ : Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] ℝ} {m : ℝ} (hm : 0 ≤ m)
      (hψ : ∀ x ∉ K, ψ x = 0) (h : ∀ x, ‖ψ x‖ ≤ m) (u : pairForms P) :
      |∫ x, ψ x (a u x)| ≤ m * C * ‖pairEquiv g ho hA hB u‖ := by
    lift m to ℝ≥0 using hm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by simp [hψ x hx]]
    have h1 : ‖∫ x in K, ψ x (a u x)‖ₑ ≤ m * (C * ‖pairEquiv g ho hA hB u‖ₑ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono fun x =>
        ((ψ x).le_opENorm (a u x)).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (h x)) le_rfl)) ?_)
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact mul_le_mul' le_rfl (hC u)
    rw [mul_assoc]
    exact NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h1)
  have hi (t : ℝ) (u : pairForms P) : Integrable fun x => φ (t, x) (a u x) :=
    IsTestMap.integrable (s := A.domain i) ⟨hφ.contDiff.comp (by fun_prop), .intro hK fun x => h0,
      (closure_minimal (Function.support_subset_iff'.2 fun x => h0) hK.isClosed).trans hKi⟩
      (A.isOpen_domain i) ((u.2.1.1 i).continuousOn.prodMk
        (continuousOn_pi.2 fun μ => (u.2.2.1 i μ).continuousOn))
  let l (t : ℝ) : pairForms P →ₗ[ℝ] ℝ :=
    { toFun u := ∫ x, φ (t, x) (a u x)
      map_add' u v := (integral_congr_ae (.of_forall fun x => (φ (t, x)).map_add (a u x)
        (a v x))).trans (integral_add (hi t u) (hi t v))
      map_smul' c u := (integral_congr_ae (.of_forall fun x => (φ (t, x)).map_smul c
        (a u x))).trans (integral_smul c _) }
  obtain ⟨m, hm⟩ := hφ.hasCompactSupport.exists_bound_of_continuous hφ.contDiff.continuous
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  obtain ⟨η, hη, hl, hl0⟩ := exists_continuous_inner_eq
    (l := fun t => l t ∘ₗ (pairEquiv g ho hA hB).symm.toLinearMap) (C := m * C)
    (fun t u => (hb hm0 (fun x => h0) (fun x => hm _) _).trans_eq (congrArg (fun v => m * C * ‖v‖)
      ((pairEquiv g ho hA hB).apply_symm_apply u))) (fun t ε hε => by
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
      (hφ.hasCompactSupport.uniformContinuous_of_continuous hφ.contDiff.continuous)
      (ε / (C + 1)) (by positivity)
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs u
    have h2 (v : pairForms P) : l s v - l t v = ∫ x, (φ (s, x) - φ (t, x)) (a v x) :=
      (integral_sub (hi s v) (hi t v)).symm
    have h3 := hb (ψ := fun x => φ (s, x) - φ (t, x)) (m := ε / (C + 1)) (by positivity)
      (fun x hx => by rw [h0 hx, h0 hx, sub_zero]) (fun x => (dist_eq_norm _ _).symm.trans_le
        (h1 (by simpa [Prod.dist_eq] using hs)).le) ((pairEquiv g ho hA hB).symm u)
    rw [← h2, LinearEquiv.apply_symm_apply] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [C.coe_nonneg])
  refine ⟨η, hη, .intro (hφ.hasCompactSupport.isCompact.image continuous_fst) fun t ht => hl0 t <|
    LinearMap.ext fun u => ?_, fun u => ?_⟩
  · have h1 (x : Coord 3) : φ (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht ⟨_, h, rfl⟩
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
    simp [h1]
  · rw [Measure.volume_eq_prod, integral_prod _ (hφ.integrable
      (isOpen_univ.prod (A.isOpen_domain i)) (u.2.2.1 i).continuousOn)]
    exact integral_congr_ae (.of_forall fun t => ((hl t _).trans (congrArg (l t)
      ((pairEquiv g ho hA hB).symm_apply_apply ⟨u.1 t, u.2.1 t⟩))).symm)

/-- **Forms over the charts** are inner products with continuous paths of pairs. -/
private theorem exists_inner_of_mem_testForms {q : FramePairPath A → ℝ} (hq : q ∈ testForms A) :
    ∃ η : ℝ → Completion (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs),
      Continuous η ∧ HasCompactSupport η ∧ ∀ u : testSubmodule P, q u =
        ∫ t, ⟪η t, ((isSmooth_testSection g ho hA hB u).path t : SmoothSection _)⟫ := by
  refine testForms_induction (p := fun q => ∃ η : ℝ → Completion (SmoothSection
    (quaternionBundle g ho hA hB).imaginaryPairs), Continuous η ∧ HasCompactSupport η ∧
      ∀ u : testSubmodule P, q u =
        ∫ t, ⟪η t, ((isSmooth_testSection g ho hA hB u).path t : SmoothSection _)⟫)
    (fun i φ hφ => exists_inner_of_isTestMap g ho hA hB hφ)
    ⟨0, continuous_zero, .zero, fun u => by simp⟩ ?_ ?_ hq
  · rintro q r ⟨η, hη, hc, h⟩ ⟨η', hη', hc', h'⟩
    refine ⟨η + η', hη.add hη', hc.add hc', fun u => ?_⟩
    have h1 := (Completion.continuous_coe _).comp
      (isSmooth_testSection g ho hA hB u).continuous_path
    have h2 {η : ℝ → Completion (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
        (hη : Continuous η) (hc : HasCompactSupport η) : Integrable fun t =>
          ⟪η t, ((isSmooth_testSection g ho hA hB u).path t : Completion (SmoothSection _))⟫ :=
      (hη.inner h1).integrable_of_hasCompactSupport
        (hc.mono fun t ht h => ht ((congrArg (⟪·, _⟫) h).trans (inner_zero_left _)))
    refine (congrArg₂ (· + ·) (h u) (h' u)).trans ((integral_add (h2 hη hc) (h2 hη' hc')).symm.trans
      (integral_congr_ae (.of_forall fun t => (inner_add_left _ _ _).symm)))
  · rintro c q ⟨η, hη, hc, h⟩
    exact ⟨c • η, hη.const_smul c, hc.smul_left, fun u => (congrArg (c * ·) (h u)).trans
      ((integral_const_mul c _).symm.trans (integral_congr_ae (.of_forall fun t =>
        (real_inner_smul_left _ _ _).symm)))⟩

variable [IsManifold I ∞ M] [BoundarylessManifold I M] {g ho hA hB} {δ : ℝ}

private theorem coeFn_tgt {v : FramePairPath A} {f : SectionClass A}
    (hf : f ∈ sobolevSubmodule P δ 0) (hv : Submodule.Quotient.mk v = f) :
    (sobolevRealisation g ho hA hB δ).tgt ⟨f, hf⟩ =ᵐ[(metricFrame g ho hA).cylinder.volume]
      weightedPair g hA δ v := by
  subst hv
  exact (exists_realisation g ho hA hB δ).choose_spec.2.2.1 v hf

/-- **The moved sections.** -/
private theorem tgt_shift (c : ℝ) {f : SectionClass A} (hf : f ∈ sobolevSubmodule P δ 0) :
    Real.exp (δ * c) • ((metricFrame g ho hA).isIdentification_translate (-c)).lpEquiv
      (pairsIn imaginary (valuesIn 3 imaginary)) rfl rfl
        ((sobolevRealisation g ho hA hB δ).tgt ⟨f, hf⟩) =
      (sobolevRealisation g ho hA hB δ).tgt ⟨_, mapClass_shift_mem c hf⟩ := by
  have hi := (metricFrame g ho hA).isIdentification_translate (-c)
  let y := (sobolevRealisation g ho hA hB δ).tgt ⟨f, hf⟩
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (Real.exp (δ * c)) (hi.lpEquiv _ rfl rfl y),
    hi.coeFn_lpEquiv rfl rfl y, hi.ae_comp (coeFn_tgt (hB := hB) hf (Quotient.out_eq f)),
    coeFn_tgt (hB := hB) (mapClass_shift_mem c hf) rfl] with p h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, h4]
  refine (congrArg _ (h3 (mem_univ _))).trans ?_
  unfold weightedPair
  rw [smul_smul, ← Real.exp_add]
  refine congrArg₂ (fun a b => Real.exp a • b) ?_ rfl
  show δ * c + δ * (p.1 + -c) = δ * p.1
  ring

variable (g ho hA hB) in
/-- **The weighted Sobolev spaces consist of paths**, which do not depend on the weight. -/
theorem exists_areWeightedPaths : ∃ p : SectionClass A → ℝ →
    Completion (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs), ∀ δ,
      AreWeightedPaths (sobolevRealisation g ho hA hB δ) p (fun c => mapClass (shift c)) δ := by
  obtain ⟨p, hp⟩ := MetricBundle.exists_path (quaternionBundle g ho hA hB).imaginaryPairs
    (P := fun δ w f => ∃ h : w ∈ sobolevSubmodule P δ 0,
      (sobolevRealisation g ho hA hB δ).tgt ⟨w, h⟩ = f) <| by
      rintro a b w _ _ ⟨h1, rfl⟩ ⟨h2, rfl⟩
      filter_upwards [coeFn_tgt (hB := hB) h1 (Quotient.out_eq w),
        coeFn_tgt (hB := hB) h2 (Quotient.out_eq w)] with q h3 h4
      refine h4.trans (Eq.trans ?_ (congrArg (Real.exp ((b - a) * q.1) • ·) h3).symm)
      unfold weightedPair
      rw [smul_smul, ← Real.exp_add, ← add_mul, sub_add_cancel]
  exact ⟨p, fun δ =>
    { le := sobolevSubmodule_anti P δ zero_le_one
      jetValue_emb := (exists_realisation g ho hA hB δ).choose_spec.2.2.2.1
      surjective_emb := (exists_realisation g ho hA hB δ).choose_spec.1
      sliceEquiv_tgt f := hp ⟨f.2, rfl⟩
      move_mem c := mapClass_shift_mem c
      move_mem' c := mapClass_shift_mem c
      form_mem {q} c := by
        rintro ⟨r, hr, rfl⟩
        exact ⟨_, comp_shift_mem_testForms hr c, funext fun u =>
          testForms_congr hr ((Submodule.Quotient.eq _).1 (Quotient.out_eq _))⟩
      move {f} c hf := MetricBundle.path_translate (hp ⟨hf, rfl⟩)
        (hp ⟨mapClass_shift_mem c hf, (tgt_shift c hf).symm⟩) }⟩

/-- **Borders of smooth sections with compact support** have compact support. -/
theorem isCompactBorder_classBorder {p : SectionClass A → ℝ →
      Completion (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
    {τ : ℝ → SectionClass A → SectionClass A}
    (h : AreWeightedPaths (sobolevRealisation g ho hA hB δ) p τ δ)
    {b : Border (FramePairPath A) (FramePairPath A)} (hb : IsTestBorder P b) :
    IsCompactBorder (sobolevSubmodule P δ 1 : Set (SectionClass A)) (sobolevSubmodule P δ 0)
      (classForms A) p (classBorder b) := by
  have h0 (u : testSubmodule P) := coeFn_tgt (g := g) (ho := ho) (hA := hA) (hB := hB)
    (testClass P δ 0 u).2 rfl
  have h1 (u : testSubmodule P) := h.sliceEquiv_tgt (testClass P δ 0 u)
  refine ⟨fun j => (testClass P δ 0 ⟨b.ψ j, hb.1 j⟩).2, fun k => ⟨_, hb.2 k, rfl⟩, fun j => ?_,
    fun k => ?_⟩
  · exact MetricBundle.exists_path_eq_zero (isSmooth_testSection g ho hA hB ⟨b.ψ j, hb.1 j⟩)
      (hasCompactSupport_testSection g hA _) (h0 ⟨b.ψ j, hb.1 j⟩) (h1 ⟨b.ψ j, hb.1 j⟩)
  · obtain ⟨η, hη, hc, he⟩ := exists_inner_of_mem_testForms g ho hA hB (hb.2 k)
    refine ⟨η, hη, hc, fun u hu => h.eq_integral ⟨_, hb.2 k, rfl⟩ hη hc
      (denseRange_emb_testClass g ho hA hB δ) (fun φ => ?_) ⟨u, hu⟩⟩
    refine (testForms_congr (hb.2 k) ((Submodule.Quotient.eq _).1 (Quotient.out_eq _))).trans
      ((he φ).trans (integral_congr_ae ?_))
    filter_upwards [MetricBundle.path_ae_eq (isSmooth_testSection g ho hA hB φ)
      (hasCompactSupport_testSection g hA φ) (h0 φ) (h1 φ)] with t ht
    exact congrArg _ ht.symm

end FurtherProofs.Orbifold.Official
