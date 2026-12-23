/-
The norms of a pair over a closed bifold in different charts.
-/
import Canon.Lemmas.Analysis.EllipticTorus.SobolevIntegrals
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ChartNorms

/-!
# Norms of pairs in different charts

A pair of a section and a one-form over a closed bifold, multiplied by a bump function of the time,
is a section over the cylinder.  The norms of class `L²_k` of these sections over two covers by
compact parts of charts are equivalent, and so are those of the pairs.

## Main definition

* `InstantonFloer.Admissible.sliceNormSq`: the square of the norm over a part of a chart.

## Main result

* `InstantonFloer.Admissible.exists_sliceNormSq_le`: the norms in different charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb GaugeAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

section Bump

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {D : Set E} {w : E → G}

private theorem norm_comp_le {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {j : ℕ} {L : F →L[ℝ] F'} (hL : ‖L‖ ≤ 1)
    (m : F' [×j]→L[ℝ] G) : ‖m.compContinuousLinearMap fun _ => L‖ ≤ ‖m‖ :=
  (m.norm_compContinuousLinearMap_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => hL))

/-- The derivatives of a function of the second factor. -/
private theorem norm_iteratedFDeriv_snd (hD : IsOpen D) (hw : ContDiffOn ℝ ∞ w D) (j : ℕ)
    {p : ℝ × E} (hp : p.2 ∈ D) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × E => w q.2) p‖ = ‖iteratedFDeriv ℝ j w p.2‖ := by
  have hL : IsOpen (ContinuousLinearMap.snd ℝ ℝ E ⁻¹' D) := hD.preimage continuous_snd
  have h : iteratedFDeriv ℝ j (fun q : ℝ × E => w q.2) p =
      (iteratedFDeriv ℝ j w p.2).compContinuousLinearMap fun _ => .snd ℝ ℝ E := by
    rw [← iteratedFDerivWithin_of_isOpen _ hL hp, ← iteratedFDerivWithin_of_isOpen _ hD hp]
    exact (ContinuousLinearMap.snd ℝ ℝ E).iteratedFDerivWithin_comp_right hw hD.uniqueDiffOn
      hL.uniqueDiffOn hp (by exact_mod_cast le_top)
  rw [h]
  refine (norm_comp_le (ContinuousLinearMap.norm_snd_le ℝ ℝ E) _).antisymm ?_
  exact norm_comp_le (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
    ((iteratedFDeriv ℝ j w p.2).compContinuousLinearMap fun _ => .snd ℝ ℝ E)

/-- The derivatives of the product of a function of the time with compact support and a function of
the second factor. -/
private theorem exists_norm_iteratedFDeriv_smul_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (k : ℕ) : ∃ c : ℝ, ∀ (D : Set E) (w : E → G), IsOpen D →
      ContDiffOn ℝ ∞ w D → ∀ j ≤ k, ∀ p : ℝ × E, p.2 ∈ D →
        ‖iteratedFDeriv ℝ j (fun q : ℝ × E => χ q.1 • w q.2) p‖ ≤
          c * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l w p.2‖ := by
  have hk (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have h1 (i : ℕ) : ∃ c, ∀ t, ‖iteratedFDeriv ℝ i χ t‖ ≤ c :=
    (hs.iteratedFDeriv i).exists_bound_of_continuous (hχ.continuous_iteratedFDeriv (hk i))
  choose a ha using h1
  have ha0 (i : ℕ) : 0 ≤ a i := (norm_nonneg _).trans (ha i 0)
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i,
    fun D w hD hw j hj p hp => ?_⟩
  have hU : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD
  have hp' : p ∈ (univ : Set ℝ) ×ˢ D := ⟨mem_univ _, hp⟩
  have h2 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (n := j) (N := ∞)
    (f := fun q : ℝ × E => χ q.1) (g := fun q : ℝ × E => w q.2)
    (hχ.comp contDiff_fst).contDiffOn (hw.comp contDiffOn_snd fun q hq => hq.2) hU.uniqueDiffOn hp'
    (hk j)
  rw [iteratedFDerivWithin_of_isOpen _ hU hp'] at h2
  set R := ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l w p.2‖
  refine h2.trans (le_trans (Finset.sum_le_sum (g := fun i => (j.choose i : ℝ) * a i * R)
    fun i hi => ?_) ?_)
  · rw [iteratedFDerivWithin_of_isOpen _ hU hp', iteratedFDerivWithin_of_isOpen _ hU hp',
      norm_iteratedFDeriv_snd hD hw _ hp]
    have h3 : ‖iteratedFDeriv ℝ i (fun q : ℝ × E => χ q.1) p‖ ≤ a i := by
      have h := (ContinuousLinearMap.fst ℝ ℝ E).iteratedFDeriv_comp_right hχ p (hk i)
      exact (congrArg norm h).trans_le ((norm_comp_le (ContinuousLinearMap.norm_fst_le ℝ ℝ E)
        _).trans (ha i _))
    have h4 : ‖iteratedFDeriv ℝ (j - i) w p.2‖ ≤ R :=
      Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l w p.2‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hj)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h4 (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (ha0 i))
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i)
      (fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ha0 i))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The integral of a product of functions of the time and of the slice. -/
private theorem lintegral_mul [MeasurableSpace E] {μ : Measure E} [SFinite μ] {C : Set E}
    {f : ℝ → ENNReal} {g : E → ENNReal} (hf : AEMeasurable f) (hg : AEMeasurable g (μ.restrict C)) :
    ∫⁻ p in univ ×ˢ C, f p.1 * g p.2 ∂(volume : Measure ℝ).prod μ =
      (∫⁻ t, f t) * ∫⁻ x in C, g x ∂μ := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod_mul hf hg

end Bump

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- The square of the norm of a pair in `L²_k` over the part `C` of the chart `i`. -/
def sliceNormSq (k : ℕ) (i : A.Index) (C : Set (Coord 3)) (u : FramePair A) : ENNReal :=
  ∑ j ∈ Finset.range (k + 1), ∫⁻ x in C, ‖iteratedFDeriv ℝ j (fun y => (u.1 i y, u.2 i y)) x‖ₑ ^ 2

/-- The norms of a pair and of its product with a function of the time. -/
private theorem exists_normSq_smul (k : ℕ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∃ b : ENNReal,
    b ≠ ⊤ ∧ ∀ u ∈ pairForms P, ∀ i C, IsCompact C → C ⊆ A.domain i →
      sliceNormSq k i C u ≤ normSq 0 k i C (fun t => χ t • u) ∧
        normSq 0 k i C (fun t => χ t • u) ≤ b * sliceNormSq k i C u := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨c, hc⟩ := exists_norm_iteratedFDeriv_smul_le (E := Coord 3)
    (G := End3 × (Fin 3 → End3)) χ.contDiff χ.hasCompactSupport k
  refine ⟨χ, χ.contDiff, (k + 1 : ℕ) * (4 * (ENNReal.ofReal c ^ 2 * (k + 1 : ℕ))), by finiteness,
    fun u hu i C hC hCi => ?_⟩
  set w : Coord 3 → End3 × (Fin 3 → End3) := fun y => (u.1 i y, u.2 i y)
  have hw : ContDiffOn ℝ ∞ w (A.domain i) := (hu.1.1 i).prodMk (contDiffOn_pi.2 fun μ => hu.2.1 i μ)
  have hm (j : ℕ) : AEMeasurable (fun x => ‖iteratedFDeriv ℝ j w x‖ₑ ^ 2) (volume.restrict C) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hw (A.isOpen_domain i) (k := j)
      (by exact_mod_cast le_top)).mono hCi).enorm.aemeasurable hC.measurableSet |>.pow_const 2
  have hn : normSq 0 k i C (fun t => χ t • u) = ∑ j ∈ Finset.range (k + 1), ∫⁻ p in univ ×ˢ C,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => χ q.1 • w q.2) p‖ₑ ^ 2 := by
    simp only [normSq, zero_mul, Real.exp_zero, one_smul]
    rfl
  have hv (r : ℝ) (g : Coord 3 → ENNReal) (hg : AEMeasurable g (volume.restrict C)) :
      ∫⁻ p in univ ×ˢ C, (Metric.closedBall (0 : ℝ) r).indicator 1 p.1 * g p.2 =
        ENNReal.ofReal (2 * r) * ∫⁻ x in C, g x := by
    refine (lintegral_mul (measurable_one.indicator measurableSet_closedBall).aemeasurable
      hg).trans (congrArg (· * _) ?_)
    rw [lintegral_indicator_one measurableSet_closedBall, Real.volume_closedBall]
  rw [hn]
  have h0 {t r : ℝ} (h : t ∉ Metric.closedBall (0 : ℝ) r) (a : ENNReal) :
      (Metric.closedBall (0 : ℝ) r).indicator 1 t * a = 0 := by
    rw [indicator_of_notMem h, zero_mul]
  have h1 {t r : ℝ} (h : t ∈ Metric.closedBall (0 : ℝ) r) (a : ENNReal) :
      (Metric.closedBall (0 : ℝ) r).indicator 1 t * a = a := by
    rw [indicator_of_mem h, Pi.one_apply, one_mul]
  refine ⟨Finset.sum_le_sum fun j _ => ?_, (Finset.sum_le_card_nsmul _ _
    (4 * (ENNReal.ofReal c ^ 2 * (k + 1 : ℕ)) * sliceNormSq k i C u) fun j hj => ?_).trans_eq ?_⟩
  · have h2 := hv (1 / 2) _ (hm j)
    rw [mul_one_div_cancel two_ne_zero, ENNReal.ofReal_one, one_mul] at h2
    refine h2.symm.trans_le (setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet)
      fun p hp => ?_)
    by_cases ht : p.1 ∈ Metric.closedBall (0 : ℝ) (1 / 2)
    · have e : (fun q : ℝ × Coord 3 => χ q.1 • w q.2) =ᶠ[𝓝 p] fun q => w q.2 := by
        filter_upwards [continuousAt_fst.eventually (χ.eventuallyEq_one_of_mem_ball
          (Metric.closedBall_subset_ball one_half_lt_one ht))] with q hq
        rw [hq, Pi.one_apply, one_smul]
      rw [h1 ht, (e.iteratedFDeriv ℝ j).self_of_nhds, ← ofReal_norm, ← ofReal_norm,
        norm_iteratedFDeriv_snd (A.isOpen_domain i) hw j (hCi hp.2)]
    · rw [h0 ht]
      exact zero_le
  · have h2 := hv 2 _ (Finset.aemeasurable_fun_sum (Finset.range (k + 1)) fun l _ => hm l)
    rw [lintegral_finsetSum' _ fun l _ => hm l, show (2 * 2 : ℝ) = 4 by norm_num,
      ENNReal.ofReal_ofNat] at h2
    refine le_trans ?_ ((mul_le_mul_right h2.le (ENNReal.ofReal c ^ 2 * (k + 1 : ℕ))).trans_eq ?_)
    · rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet) fun p hp => ?_
      by_cases ht : p.1 ∈ Metric.closedBall (0 : ℝ) 2
      · have h3 := ENNReal.ofReal_le_ofReal
          (hc (A.domain i) w (A.isOpen_domain i) hw j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) p
            (hCi hp.2))
        rw [ENNReal.ofReal_mul' (Finset.sum_nonneg fun _ _ => norm_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _] at h3
        simp only [ofReal_norm] at h3
        rw [h1 ht, mul_assoc]
        refine (pow_le_pow_left' h3 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_right ((EllipticTorus.sq_sum_le_card_mul _ _).trans_eq ?_) _
        rw [Finset.card_range]
      · have e : (fun q : ℝ × Coord 3 => χ q.1 • w q.2) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.1
            (χ.tsupport_eq.symm ▸ ht : p.1 ∉ tsupport χ))] with q hq
          rw [hq, Pi.zero_apply, zero_smul]
        rw [(e.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero]
        simp
    · rw [sliceNormSq]
      ring
  · rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc]

/-- **Norms of pairs in different charts**: the norm of a smooth pair over a compact part of a chart
is bounded by its norms over a finite cover by compact parts of charts. -/
theorem exists_sliceNormSq_le [T2Space M] (P : BifoldBundle A)
    {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A) {i : A.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (hCi : C ⊆ A.domain i) (k : ℕ) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ u ∈ pairForms P,
      sliceNormSq k i C u ≤ c * ∑ l ∈ K.1, sliceNormSq k l (K.2 l) u := by
  obtain ⟨χ, hχ, b, hb, h⟩ := exists_normSq_smul (P := P) k
  obtain ⟨c, hc, h'⟩ := exists_normSq_le_sum P hK.1 hC hCi 0 k
  refine ⟨c * b, by finiteness, fun u hu => (h u hu i C hC hCi).1.trans ((h' (fun t => χ t • u)
    (fun t => (pairForms P).smul_mem _ hu) (fun l => ?_) fun t x _ hx => absurd ?_ hx).trans ?_)⟩
  · exact ContDiffOn.smul (f := fun q : ℝ × Coord 3 => χ q.1) (hχ.comp contDiff_fst).contDiffOn
      (((hu.1.1 l).prodMk (contDiffOn_pi.2 (hu.2.1 l))).comp contDiffOn_snd fun q hq => hq.2)
  · obtain ⟨l, hl, y, hy, e⟩ := hK.2 (A.chart i x)
    exact mem_iUnion₂.2 ⟨l, hl, y, hy, e⟩
  · refine (mul_le_mul_right (Finset.sum_le_sum fun l hl =>
      (h u hu l _ (hK.1 l hl).1 (hK.1 l hl).2).2) c).trans_eq ?_
    rw [← Finset.mul_sum, mul_assoc]

end InstantonFloer.Admissible
