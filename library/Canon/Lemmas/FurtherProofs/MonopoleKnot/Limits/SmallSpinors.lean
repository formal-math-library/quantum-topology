/-
Spinors of monopoles over a compact part of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FormSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FormSequence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.ScaledSpinors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.SpreadZeros

/-!
# Spinors which do not get small

Monopoles of bounded energy over a compact part of a four-manifold solve equations whose metrics and
forms stay in a compact family, up to small forms.  Then their spinors do not get small on one set
compared with another one.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_integral_norm_spinor_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

section Forms

variable {η ζ : M → PairSpace} {m : ℕ} {c : ℝ≥0∞}

/-- The self-dual forms whose derivatives up to the order `m` are at most `c`. -/
private def smallForms (S : SpincBundle T) (m : ℕ) (c : ℝ≥0∞) : Set (M → PairSpace) :=
  {η | S.IsForm η ∧ ∀ x, S.targets.orderSize m η x ≤ c}

private theorem convex_smallForms : Convex ℝ (S.smallForms m c) := by
  rintro η ⟨h1, h2⟩ ζ ⟨h3, h4⟩ a b ha hb hab
  refine ⟨(h1.const_smul a).add (h3.const_smul b), fun x => ?_⟩
  refine (MetricBundle.orderSize_add_le m (h1.const_smul a).isSmooth
    (h3.const_smul b).isSmooth x).trans ?_
  have h5 := MetricBundle.orderSize_const_smul m h1.isSmooth a x
  have h6 := MetricBundle.orderSize_const_smul m h3.isSmooth b x
  refine (add_le_add (h5.trans_le (mul_le_mul' le_rfl (h2 x)))
    (h6.trans_le (mul_le_mul' le_rfl (h4 x)))).trans_eq ?_
  rw [← add_mul, Real.enorm_of_nonneg ha, Real.enorm_of_nonneg hb, ← ENNReal.ofReal_add ha hb, hab,
    ENNReal.ofReal_one, one_mul]

private theorem IsForm.eventually_smul_mem (h : S.IsForm η) (hc : 0 < c) :
    ∀ᶠ a in 𝓝 (0 : ℝ), a • η ∈ S.smallForms m c := by
  obtain ⟨C, hC⟩ := h.isSmooth.exists_orderSize_le_of_isCompact h.hasCompactSupport m
  have h1 : Tendsto (fun a : ℝ => ‖a‖ₑ * C) (𝓝 0) (𝓝 0) := by
    have h2 := ENNReal.Tendsto.mul_const (b := (C : ℝ≥0∞)) (continuous_enorm.tendsto (0 : ℝ))
      (Or.inr ENNReal.coe_ne_top)
    simpa using h2
  filter_upwards [h1.eventually_le_const hc] with a ha
  refine ⟨h.const_smul a, fun x => ?_⟩
  have h5 := MetricBundle.orderSize_const_smul m h.isSmooth a x
  refine h5.trans_le (le_trans (mul_le_mul' le_rfl ?_) ha)
  by_cases hx : x ∈ tsupport η
  · exact hC x hx
  · exact (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m hx).trans_le zero_le

/-- The forms of a family for parameters which converge, with small forms, converge. -/
private theorem Family.tendstoSmoothlyAt_form [I.Boundaryless] (P : S.Family Λ) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0)) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) {η : ℕ → M → PairSpace} (hη : ∀ n, η n ∈ S.smallForms (σ n) (c n))
    (x : M) : S.targets.TendstoSmoothlyAt atTop (fun n => P.form (l n) + η n) (P.form l₀) x := by
  have h1 : S.targets.IsSmoothFamily univ P.form := P.contMDiffOn_form
  have h2 (l : Λ) : S.targets.IsSmooth (P.form l) := h1.isSmooth (mem_univ l)
  refine (MetricBundle.convergesSmoothly_iff isOpen_univ
    (fun n y _ => ((h2 (l n)).add (hη n).1.isSmooth).isSmoothAt y) fun y _ =>
      (h2 l₀).isSmoothAt y).1 (fun m K _ hK ε hε => ?_) x (mem_univ x)
  have hε2 := ENNReal.half_pos hε.ne'
  filter_upwards [(h1.isSmoothLimit isOpen_univ (mem_univ l₀)).comp hl K hK m _ hε2,
    hc.eventually_le_const hε2, hσ.eventually_ge_atTop m] with n h4 h5 h6 y hy
  have h7 : (fun y => P.form (l n) y + η n y - P.form l₀ y) =
      fun y => (P.form (l n) - P.form l₀) y + η n y := funext fun y => add_sub_right_comm _ _ _
  rw [h7]
  exact (MetricBundle.orderSize_add_le m ((h2 (l n)).sub (h2 l₀)) (hη n).1.isSmooth y).trans
    ((add_le_add (h4 y hy) ((MetricBundle.orderSize_le_orderSize h6).trans
      (((hη n).2 y).trans h5))).trans_eq (ENNReal.add_halves ε))

end Forms

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Spinors of solutions do not get small.** -/
theorem exists_integral_norm_spinor_le (P : S.Family Λ) {Z : Set Λ} (hZ : IsCompact Z)
    {K W₁ W₂ : Set M} (hK : IsCompact K) (hKc : IsPreconnected (interior K)) (hW₁ : IsCompact W₁)
    (hW₁K : W₁ ⊆ interior K) (hW₂K : W₂ ⊆ K) (hW₂ : (interior W₂).Nonempty) (B C : ℝ) :
    ∃ δ > 0, ∃ A : Set (M → PairSpace), Convex ℝ A ∧
      (∀ η, S.IsForm η → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A) ∧
      ∀ η ∈ A, ∀ l ∈ Z, ∀ v, S.pairs.IsSmooth v →
        (∀ y ∈ K, S.theory.equation (P.metric l) v y + P.form l y + η y = 0) →
        ∫ y in K, (S.energyDensity (fun y => (v y).fst) y + ‖(v y).snd‖ ^ 4) ∂T.volume ≤ B →
        ∫ y in K \ W₂, ‖(v y).snd‖ ^ 2 ∂T.volume ≤ C * ∫ y in W₁, ‖(v y).snd‖ ^ 2 ∂T.volume →
          δ * ∫ y in W₁, ‖(v y).snd‖ ^ 2 ∂T.volume ≤ ∫ y in W₂, ‖(v y).snd‖ ^ 2 ∂T.volume := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  by_contra hcon
  push Not at hcon
  have hc0 (i : ℕ) : 0 < 1 / ((i : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hc : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc' : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hc
  have h1 (i : ℕ) := hcon _ (hc0 i) (S.smallForms i (ENNReal.ofReal (1 / (i + 1))))
    convex_smallForms fun η hη => hη.eventually_smul_mem (ENNReal.ofReal_pos.2 (hc0 i))
  choose η hη l hl v hv heq hB hC hlt using h1
  obtain ⟨l₀, -, σ, hσ, hlim⟩ := hZ.tendsto_subseq hl
  have hs (n : ℕ) := (MetricBundle.isSmooth_prod.1 (hv n)).2
  have hint (n : ℕ) {W : Set M} (hW : W ⊆ K) :
      IntegrableOn (fun y => ‖(v n y).snd‖ ^ 2) W T.volume :=
    (((hs n).continuous_norm.pow 2).continuousOn.integrableOn_compact hK).mono_set hW
  have h2 (n : ℕ) : ∫ y in K, ‖(v n y).snd‖ ^ 2 ∂T.volume ≤
      ∫ y in K \ W₂, ‖(v n y).snd‖ ^ 2 ∂T.volume + ∫ y in W₂, ‖(v n y).snd‖ ^ 2 ∂T.volume := by
    have h3 := hint n (W := K \ W₂) sdiff_subset
    rw [← integral_add_measure h3 (hint n hW₂K)]
    refine integral_mono_measure ((Measure.restrict_mono ?_ le_rfl).trans
      (Measure.restrict_union_le _ _)) (ae_of_all _ fun _ => sq_nonneg _)
        (Integrable.add_measure h3 (hint n hW₂K))
    rw [sdiff_union_of_subset hW₂K]
  have hpos (n : ℕ) : 0 < ∫ y in W₁, ‖(v n y).snd‖ ^ 2 ∂T.volume :=
    pos_of_mul_pos_right ((integral_nonneg fun _ => sq_nonneg _).trans_lt (hlt n)) (hc0 n).le
  -- the scaled spinors
  let t (n : ℕ) : ℝ := √(∫ y in W₁, ‖(v (σ n) y).snd‖ ^ 2 ∂T.volume)⁻¹
  have ht (n : ℕ) (W : Set M) : ∫ y in W, ‖t n • (v (σ n) y).snd‖ ^ 2 ∂T.volume =
      (∫ y in W₁, ‖(v (σ n) y).snd‖ ^ 2 ∂T.volume)⁻¹ *
        ∫ y in W, ‖(v (σ n) y).snd‖ ^ 2 ∂T.volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [norm_smul, mul_pow, t, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (inv_nonneg.2 (hpos _).le)]
  have hW₂t (n : ℕ) : ∫ y in W₂, ‖t n • (v (σ n) y).snd‖ ^ 2 ∂T.volume ≤ 1 / ((σ n : ℝ) + 1) := by
    rw [ht, inv_mul_le_iff₀ (hpos _), mul_comm]
    exact (hlt (σ n)).le
  have hKt (n : ℕ) : ∫ y in K, ‖t n • (v (σ n) y).snd‖ ^ 2 ∂T.volume ≤ C + 1 := by
    have h3 : 1 / ((σ n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [ht, inv_mul_le_iff₀ (hpos _), mul_comm]
    refine (h2 _).trans ((add_le_add (hC _) (hlt _).le).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h3) (hpos _).le
  have h3 := tendsto_setIntegral_of_local (μ := T.volume) hK hKc
    (u := fun n y => ‖t n • (v (σ n) y).snd‖ ^ 2)
    (fun n => ((hs (σ n)).const_smul (t n)).continuous_norm.pow 2) (fun _ _ => sq_nonneg _) hKt
    (fun x hx φ hφ => ?_) isOpen_interior (interior_subset.trans hW₂K) hW₂ ?_ hW₁ hW₁K
  · have h4 (n : ℕ) : ∫ y in W₁, ‖t n • (v (σ n) y).snd‖ ^ 2 ∂T.volume = 1 := by
      rw [ht, inv_mul_cancel₀ (hpos _).ne']
    simp only [h4] at h3
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)
  · have hx' := mem_interior_iff_mem_nhds.1 hx
    have hφ' := hφ.tendsto_atTop
    have h4 (n : ℕ) (y : M) :
        (P.form (l n) y + η n y).fst 0 = 0 ∧ (P.form (l n) y + η n y).snd = 0 :=
      ⟨(congrArg₂ (· + ·) (P.isForm (l n) y).1 ((hη n).1.eq_zero y).1).trans (add_zero 0),
        (congrArg₂ (· + ·) (P.isForm (l n) y).2 ((hη n).1.eq_zero y).2).trans (add_zero 0)⟩
    have h5 (n : ℕ) (y : M) (hy : y ∈ K) :
        S.theory.equation (P.metric (l n)) (v n) y + (P.form (l n) y + η n y) = 0 :=
      (add_assoc _ _ _).symm.trans (heq n y hy)
    have h6 (n : ℕ) (y : M) (hy : y ∈ K) :
        (S.theory.equation (P.metric (l n)) (v n) y).snd = 0 := by
      rw [eq_neg_of_add_eq_zero_left (h5 n y hy)]
      exact neg_eq_zero.2 (h4 n y).2
    have h7 (n : ℕ) : S.targets.IsSmooth (P.form (l n) + η n) :=
      (MetricBundle.IsSmoothFamily.isSmooth (F := S.targets) (P.contMDiffOn_form ·)
        (mem_univ (l n))).add (hη n).1.isSmooth
    have h8 : S.HasLocalLimit (fun n => v (σ (φ n))) x :=
      hasLocalLimit_of_tendsto P.isSmoothFamily_metric (hlim.comp hφ') (fun _ => hv _) hK hx'
        (r := fun n => P.form (l (σ (φ n))) + η (σ (φ n))) (fun n => h7 _)
        (P.tendstoSmoothlyAt_form (hlim.comp hφ') (hc'.comp (hσ.comp hφ).tendsto_atTop)
          (hσ.comp hφ).tendsto_atTop (fun n => hη (σ (φ n))) x) (fun n => h4 _)
        (Eventually.of_forall fun n => h5 _) (Eventually.of_forall fun n => hB _)
    exact h8.exists_subseq_tendsto_norm_spinor P.isSmoothFamily_metric (hlim.comp hφ')
      (fun _ => hv _) hK hx' (Eventually.of_forall fun n => h6 _) (t := fun n => t (φ n))
      (Eventually.of_forall fun n => hKt (φ n))
  · refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (hc.comp hσ.tendsto_atTop)
    refine (setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _)
      interior_subset.eventuallyLE).trans (hW₂t n)
    exact ((((hs (σ n)).const_smul (t n)).continuous_norm.pow 2).continuousOn.integrableOn_compact
      hK).mono_set hW₂K

end FurtherProofs.MonopoleKnot.SpincBundle
