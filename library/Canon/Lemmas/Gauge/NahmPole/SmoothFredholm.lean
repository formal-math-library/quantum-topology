/-
The linearisation at a Nahm pole has smooth coefficients up to a compact operator.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.Gauge.NahmPole.Forward.Global
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.Gauge.NahmPole.SmoothComparison

/-!
# Smooth coefficients up to a compact operator

At a Nahm pole the coefficient of order zero of `y L` need not be smooth up to the boundary.  The
linearisation differs from that at other fields with the same pole, at which all coefficients are
smooth, by a compact operator between the weighted spaces.  So for every weight both are Fredholm or
none is.

## Main results

* `KapustinWitten.EdgeSobolev.exists_isCompactOperator_values`: the values `y u` depend compactly
  on an element.
* `KapustinWitten.isCompactOperator_of_norm_rep_le`: maps of order zero that vanish at the boundary
  are compact.
* `KapustinWitten.isCompactOperator_sub_of_eq_add`: the difference is compact.
* `KapustinWitten.exists_smooth_comparison_isFredholm`: the comparison.
-/

open Set MeasureTheory Filter Topology FurtherTheorems.NahmPole FurtherNotions.NahmPole
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- An operator that a compact one bounds up to every small multiple of the norm is compact. -/
theorem isCompactOperator_of_forall_norm_sq_le {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : X →L[ℝ] Y} {K : X →L[ℝ] Z}
    (hK : IsCompactOperator K)
    (h : ∀ ε > 0, ∃ C, ∀ f, ‖D f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 + C * ‖K f‖ ^ 2) : IsCompactOperator D := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball D.toLinearMap one_pos).2
    ((Metric.totallyBounded_iff.2 fun ε hε => ?_).closure.isCompact_of_isClosed isClosed_closure)
  obtain ⟨C, hC⟩ := h (ε ^ 2 / 8) (by positivity)
  have hb : TotallyBounded (K '' Metric.ball 0 1) :=
    ((isCompactOperator_iff_isCompact_closure_image_ball K.toLinearMap one_pos).1
      hK).totallyBounded.subset subset_closure
  obtain ⟨t, ht, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hb (ε / (2 * (|C| + 1)))
    (by positivity)
  choose! p hp hKp using show ∀ z ∈ t, ∃ f ∈ Metric.ball (0 : X) 1, K f = z from ht
  refine ⟨(fun z => D (p z)) '' t, htf.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨z, hz, hfz⟩ := mem_iUnion₂.1 (hcov ⟨f, hf, rfl⟩)
  refine mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hz, ?_⟩
  have h2 : ‖f - p z‖ ≤ 2 := by
    have h0 := (norm_sub_le f (p z)).trans (add_le_add (mem_ball_zero_iff.1 hf).le
      (mem_ball_zero_iff.1 (hp z hz)).le)
    linarith
  have h3 : ‖K (f - p z)‖ ≤ ε / (2 * (|C| + 1)) := by
    rw [map_sub, hKp z hz, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hfz).le
  have h4 : C * ‖K (f - p z)‖ ^ 2 ≤ ε ^ 2 / 4 := by
    refine (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) h3 2) (sq_nonneg _)
      (abs_nonneg C)).trans ?_
    rw [div_pow, mul_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg C, mul_nonneg (sq_nonneg ε) (abs_nonneg C),
      mul_nonneg (sq_nonneg ε) (sq_nonneg C), sq_abs C]
  rw [Metric.mem_ball, dist_eq_norm]
  refine abs_lt_of_sq_lt_sq' ?_ hε.le |>.2
  have h5 := hC (f - p z)
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [map_sub] at h5
  show ‖D f - D (p z)‖ ^ 2 < ε ^ 2
  nlinarith [sq_nonneg ε, pow_pos hε 2]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]

section Values

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- **The values `y u` depend compactly on an element** of `y^λ H¹₀`: a compact operator bounds them
in square mean on the whole region of every chart. -/
theorem EdgeSobolev.exists_isCompactOperator_values (𝒰 : Atlas P o) (lam : ℝ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) ≃L[ℝ] H) :
    ∃ K : EdgeSobolev 𝒰 lam →L[ℝ] Fin 𝒰.size → Lp H 2 (volume : Measure Coord),
      IsCompactOperator K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f d,
        ∫ z in 𝒰.region d, (z 3 * ‖((f.rep d z).1.1, (f.rep d z).2.1)‖) ^ 2 ≤ C * ‖K f‖ ^ 2 := by
  obtain ⟨small, hu, -, hc⟩ := exists_iUnion_eq_closure_subset 𝒰.isOpen_core
    (fun _ => toFinite _) (eq_univ_of_forall fun x => mem_iUnion.2 (𝒰.exists_mem_core x))
  have hV : ∀ c, ∃ V, IsOpen V ∧ coords (𝒰.chart c) '' closure (small c) ⊆ V ∧
      V ∩ {z | 0 < z 3} ⊆ 𝒰.region c := fun c => by
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq (𝒰.chart c)
    obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1
      (contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn _ (𝒰.isOpen_core c)
    refine ⟨U ∩ V, hU.inter hV, ?_, fun z hz => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hs := 𝒰.mem_source_of_mem_core (hc c hx)
      have hd := coords_mem_domain hs
      exact ⟨(hUe ▸ hd).1, (hVe ▸ ⟨by rw [mem_preimage, param_coords hs]; exact hc c hx, hd⟩ :
        coords (𝒰.chart c) x ∈ V ∩ domain (𝒰.chart c)).1⟩
    · have hd : z ∈ domain (𝒰.chart c) := hUe ▸ ⟨hz.1.1, le_of_lt (a := (0 : ℝ)) hz.2⟩
      exact ⟨⟨hd, (hVe.symm ▸ ⟨hz.1.2, hd⟩ :
        z ∈ param (𝒰.chart c) ⁻¹' 𝒰.core c ∩ domain (𝒰.chart c)).1⟩, hz.2⟩
  choose V hVo hAV hVr using hV
  choose χ hχ hχc hχV _ O _ hAO hχ1 using fun c => DiracSystem.exists_cutoff
    (isClosed_closure.isCompact.image_of_continuousOn ((continuousOn_coords _).mono
      ((hc c).trans (subset_closure.trans (𝒰.closure_core_subset c))))) (hVo c) (hAV c)
  choose R hR hRe using fun c => EdgeSobolev.exists_isCompactOperator_reading (lam := lam) c
    (L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] H) (hχ c) (hχc c)
      ((inter_subset_inter_left _ (hχV c)).trans (hVr c))
  choose S hS hSn using hR
  choose M hM hMb using fun d c => 𝒰.exists_norm_transportJet_le lam d c
  choose N hN hNb using fun d c => 𝒰.exists_setIntegral_comp_change_le (V := H) d c
  choose a b ε ha _ _ hab using fun d c => 𝒰.exists_bound_ratio d c
  set κ := ‖(L.symm : H →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸))‖
  refine ⟨ContinuousLinearMap.pi R, ⟨univ.pi S, isCompact_univ_pi hS,
    mem_of_superset (iInter_mem.2 hSn) fun f hf c _ => mem_iInter.1 hf c⟩,
    ∑ d, ∑ c, (κ * M d c / a d c) ^ 2 * N d c, Finset.sum_nonneg fun d _ =>
      Finset.sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) (hN d c), fun f d => ?_⟩
  have hO : ∀ c, MeasurableSet (𝒰.overlap d c) := fun c => (𝒰.isOpen_overlap d c).measurableSet
  have hm : ∀ c, MemLp (R c f : Coord → _) 2 (volume.restrict (𝒰.region c)) := fun c =>
    (Lp.memLp (R c f)).mono_measure Measure.restrict_le_self
  have hi : ∀ c, Integrable ((𝒰.overlap d c).indicator
      fun z => (κ * M d c / a d c) ^ 2 * ‖R c f (𝒰.change d c z)‖ ^ 2)
      (volume.restrict (𝒰.region d)) := fun c => (IntegrableOn.integrable_indicator
        ((hNb d c (R c f) (hm c)).1.norm.integrable_sq.const_mul _) (hO c)).mono_measure
          Measure.restrict_le_self
  have hle : ∀ᵐ z ∂volume.restrict (𝒰.region d),
      (z 3 * ‖((f.rep d z).1.1, (f.rep d z).2.1)‖) ^ 2 ≤ ∑ c, (𝒰.overlap d c).indicator
        (fun z => (κ * M d c / a d c) ^ 2 * ‖R c f (𝒰.change d c z)‖ ^ 2) z := by
    filter_upwards [eventually_all.2 fun c => f.isWeightedForm_rep.1.transportJet_ae_eq
          (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c))
            d c,
        eventually_all.2 fun c => f.isWeightedForm_rep.2.transportJet_ae_eq
          (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c))
            d c,
        eventually_all.2 fun c => 𝒰.ae_comp_change d c (ae_restrict_of_ae (hRe c f)),
        ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z h1 h2 h3 hz
    obtain ⟨c, hx⟩ := mem_iUnion.1 (hu ▸ mem_univ (param (𝒰.chart d) z))
    have hxc := hc c (subset_closure hx)
    have hzO : z ∈ 𝒰.overlap d c := ⟨hz, hxc⟩
    refine le_trans ?_ (Finset.single_le_sum
      (fun c _ => indicator_nonneg (fun z _ => by positivity) z) (Finset.mem_univ c))
    rw [indicator_of_mem hzO, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hz.2.le (norm_nonneg _)) ?_ 2
    set w := 𝒰.change d c z
    have hw : w ∈ 𝒰.region c := 𝒰.change_mem_region hzO
    have hone : χ c w = 1 := hχ1 c w (hAO c ⟨_, subset_closure hx, rfl⟩)
    have hp : ‖((f.rep d z).1.1, (f.rep d z).2.1)‖ ≤
        M d c * ‖((f.rep c w).1.1, (f.rep c w).2.1)‖ := by
      have key : ∀ u : Fin 4 → 𝔸, ‖(𝒰.transportJet lam d c z (u, 0)).1‖ ≤ M d c * ‖u‖ := fun u =>
        (norm_fst_le _).trans ((hMb d c z hzO (u, 0)).trans_eq (by simp [Prod.norm_def]))
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · rw [show (f.rep d z).1 = _ from h1 c hxc]
        exact (key _).trans (mul_le_mul_of_nonneg_left (norm_fst_le (_, _)) (hM d c))
      · rw [show (f.rep d z).2 = _ from h2 c hxc]
        exact (key _).trans (mul_le_mul_of_nonneg_left (norm_snd_le (_, _)) (hM d c))
    have hy : z 3 ≤ w 3 / a d c := by
      rw [le_div_iff₀ (ha d c), mul_comm]
      exact (le_div_iff₀ hz.2).1 (hab d c z hzO).1.1
    have hL : ‖((f.rep c w).1.1, (f.rep c w).2.1)‖ ≤
        κ * ‖L ((f.rep c w).1.1, (f.rep c w).2.1)‖ := by
      simpa using (L.symm : H →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).le_opNorm
        (L ((f.rep c w).1.1, (f.rep c w).2.1))
    calc _ ≤ w 3 / a d c * (M d c * (κ * ‖L ((f.rep c w).1.1, (f.rep c w).2.1)‖)) :=
          mul_le_mul hy (hp.trans (mul_le_mul_of_nonneg_left hL (hM d c))) (norm_nonneg _)
            (div_nonneg hw.2.le (ha d c).le)
      _ = _ := by
          rw [h3 c hxc, indicator_of_mem hw, hone, one_mul, norm_smul, Real.norm_of_nonneg hw.2.le]
          simp only [ContinuousLinearEquiv.coe_coe]
          ring
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    (integrable_finsetSum _ fun c _ => hi c) hle).trans ?_
  rw [integral_finsetSum _ fun c _ => hi c, Finset.sum_mul]
  refine le_trans ?_ (Finset.single_le_sum (f := fun d => (∑ c, (κ * M d c / a d c) ^ 2 * N d c) *
    ‖ContinuousLinearMap.pi R f‖ ^ 2) (fun d _ => mul_nonneg (Finset.sum_nonneg fun c _ =>
      mul_nonneg (sq_nonneg _) (hN d c)) (sq_nonneg _)) (Finset.mem_univ d))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [setIntegral_indicator (hO c), inter_eq_right.2 (show 𝒰.overlap d c ⊆ 𝒰.region d from
    inter_subset_left), integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hNb d c (R c f) (hm c)).2.trans
    (mul_le_mul_of_nonneg_left ?_ (hN d c))) (sq_nonneg _)
  refine (setIntegral_le_integral (Lp.memLp (R c f)).norm.integrable_sq
    (Eventually.of_forall fun z => sq_nonneg _)).trans ?_
  rw [← norm_sq_eq_integral]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (ContinuousLinearMap.pi R f) c) 2

/-- **A map of order zero whose coefficient vanishes at the boundary is compact** between the
weighted spaces. -/
theorem isCompactOperator_of_norm_rep_le {𝒰 : Atlas P o} {lam : ℝ}
    {D : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)} {b : Fin 𝒰.size → Coord → ℝ}
    (hb : ∀ d, ContinuousOn (b d) (domain (𝒰.chart d)))
    (hb₀ : ∀ d, ∀ z ∈ domain (𝒰.chart d), z 3 = 0 → b d z = 0)
    (hD : ∀ f d, ∀ᵐ z ∂volume.restrict (𝒰.region d), ‖(D f).rep d z‖ ≤
      b d z * ‖((f.rep d z).1.1, (f.rep d z).2.1)‖) : IsCompactOperator D := by
  obtain ⟨K, hK, C, hC, hKC⟩ := EdgeSobolev.exists_isCompactOperator_values 𝒰 lam
    (toEuclidean (E := (Fin 4 → 𝔸) × (Fin 4 → 𝔸)))
  refine isCompactOperator_of_forall_norm_sq_le hK fun ε hε => ?_
  have hB : ∀ d, ∃ B, 0 ≤ B ∧ ∀ z ∈ 𝒰.region d, z 3 ≤ B ∧ b d z ^ 2 ≤ ε + B * z 3 ^ 2 := by
    intro d
    set Q := coords (𝒰.chart d) '' closure (𝒰.core d)
    have hQ : IsCompact Q := (𝒰.isCompact_closure_core d).image_of_continuousOn
      ((continuousOn_coords _).mono (𝒰.closure_core_subset d))
    have hQd : Q ⊆ domain (𝒰.chart d) :=
      image_subset_iff.2 fun x hx => coords_mem_domain (𝒰.closure_core_subset d hx)
    have hbQ : ContinuousOn (fun z => b d z ^ 2) Q := ((hb d).mono hQd).pow 2
    have hQε : IsCompact (Q ∩ (fun z => b d z ^ 2) ⁻¹' Ici ε) := hQ.of_isClosed_subset
      (hbQ.preimage_isClosed_of_isClosed hQ.isClosed isClosed_Ici) inter_subset_left
    have hpos : ∀ z ∈ Q ∩ (fun z => b d z ^ 2) ⁻¹' Ici ε, z 3 ≠ 0 := fun z hz h0 => by
      have h1 : ε ≤ b d z ^ 2 := hz.2
      rw [hb₀ d z (hQd hz.1) h0, zero_pow two_ne_zero] at h1
      exact absurd hε (not_lt.2 h1)
    obtain ⟨B₁, hB₁⟩ := hQε.exists_bound_of_continuousOn (f := fun z => b d z ^ 2 / z 3 ^ 2)
      ((hbQ.mono inter_subset_left).div ((continuous_apply 3).continuousOn.pow 2)
        fun z hz => pow_ne_zero 2 (hpos z hz))
    obtain ⟨B₂, hB₂⟩ := hQ.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
    refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun z hz => ?_⟩
    have hzQ : z ∈ Q := ⟨_, subset_closure hz.1.2, coords_param hz.1.1⟩
    refine ⟨((le_abs_self _).trans (hB₂ z hzQ)).trans (le_max_of_le_left (le_max_right _ _)), ?_⟩
    rcases le_total ε (b d z ^ 2) with h1 | h1
    · have h2 := (le_abs_self _).trans (hB₁ z ⟨hzQ, h1⟩)
      rw [div_le_iff₀ (pow_pos hz.2 2)] at h2
      exact (h2.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _))
        (sq_nonneg _))).trans (le_add_of_nonneg_left hε.le)
    · exact h1.trans (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (sq_nonneg _)))
  choose B hB₀ hB using hB
  refine ⟨(∑ d, B d) * C, fun f => ?_⟩
  set p : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun d z =>
    ((f.rep d z).1.1, (f.rep d z).2.1)
  have hp : ∀ d, MemLp (p d) 2 (volume.restrict (𝒰.region d)) := fun d =>
    ((ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)).prodMap
      (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))).comp_memLp' (f.memLp_rep d)
  have hyp : ∀ d, MemLp (fun z => z 3 * ‖p d z‖) 2 (volume.restrict (𝒰.region d)) := fun d => by
    refine (hp d).of_le_mul (c := B d) ((continuous_apply (A := fun _ : Fin 4 => ℝ)
      3).aestronglyMeasurable.mul (hp d).aestronglyMeasurable.norm) ?_
    filter_upwards [ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hz.2.le]
    exact mul_le_mul_of_nonneg_right (hB d z hz).1 (norm_nonneg _)
  have hd : ∀ d, ‖(D f).1 d‖ ^ 2 ≤ ε * ‖f‖ ^ 2 + (∑ d, B d) * C * ‖K f‖ ^ 2 := fun d => by
    rw [norm_sq_eq_integral]
    refine (integral_mono_of_nonneg (g := fun z => ε * ‖p d z‖ ^ 2 + B d * (z 3 * ‖p d z‖) ^ 2)
      (Eventually.of_forall fun z => sq_nonneg _) (((hp d).norm.integrable_sq.const_mul ε).add
        ((hyp d).integrable_sq.const_mul (B d))) ?_).trans ?_
    · filter_upwards [hD f d, ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z h1 hz
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (hB d z hz).2 (sq_nonneg _)).trans_eq (by ring)
    · rw [integral_add ((hp d).norm.integrable_sq.const_mul ε)
        ((hyp d).integrable_sq.const_mul (B d)), integral_const_mul, integral_const_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hε.le) ?_
      · refine (integral_mono (hp d).norm.integrable_sq (f.memLp_rep d).norm.integrable_sq fun z =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_prod_le_iff.2 ⟨?_, ?_⟩) 2).trans
          ((norm_sq_eq_integral (f.1 d)).ge.trans
            (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f.1 d) 2))
        · exact (norm_fst_le (f.rep d z).1).trans (norm_fst_le (f.rep d z))
        · exact (norm_fst_le (f.rep d z).2).trans (norm_snd_le (f.rep d z))
      · rw [mul_assoc]
        exact mul_le_mul (Finset.single_le_sum (fun d _ => hB₀ d) (Finset.mem_univ d)) (hKC f d)
          (integral_nonneg fun z => sq_nonneg _) (Finset.sum_nonneg fun d _ => hB₀ d)
  have h0 : 0 ≤ ε * ‖f‖ ^ 2 + (∑ d, B d) * C * ‖K f‖ ^ 2 :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun d _ => hB₀ d) hC)
      (sq_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun d => Real.le_sqrt_of_sq_le (hd d)) 2).trans_eq (Real.sq_sqrt h0)

omit [CompactSpace W] [T2Space W] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- On weighted jets the linearisations at fields with the same pole differ by the term of order
zero. -/
theorem norm_smul_linearization_sub_le
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F F₁ : Fields P}
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {z : Coord} (hy : 0 < z 3)
    {c : fieldValues G →L[ℝ] equationValues G}
    (h : ∀ u : Coord → fieldValues G, scaledLinearization g F φ i u z =
      scaledLinearization g F₁ φ i u z + c (u z)) (lam : ℝ) {j : OneJet 𝔸 × OneJet 𝔸}
    (hj : (j.1.1, j.2.1) ∈ fieldValues G) :
    ‖z 3 ^ (1 - lam) • linearization g F φ i z (unweight lam (z 3) j.1, unweight lam (z 3) j.2) -
        z 3 ^ (1 - lam) • linearization g F₁ φ i z
          (unweight lam (z 3) j.1, unweight lam (z 3) j.2)‖ ≤ ‖c‖ * ‖(j.1.1, j.2.1)‖ := by
  have hp := h fun _ => ⟨_, hj⟩
  rw [scaledLinearization, scaledLinearization, if_pos hy, if_pos hy, linearization, linearization,
    jetLinearization_eq_add _ _ _ (F₁.connectionIn φ i z) _ (F₁.higgsIn φ i z), smul_add,
    add_right_inj] at hp
  refine le_of_eq_of_le (congrArg norm (?_ : _ = ((c ⟨_, hj⟩ : equationValues G) : Target 𝔸)))
    (c.le_opNorm ⟨_, hj⟩)
  rw [← hp]
  simp only [linearization]
  rw [jetLinearization_eq_add _ _ _ (F₁.connectionIn φ i z) _ (F₁.higgsIn φ i z), smul_add,
    add_sub_cancel_left]
  have hu : ((((unweight lam (z 3) j.1).1, 0), ((unweight lam (z 3) j.2).1, 0)) :
      OneJet 𝔸 × OneJet 𝔸) = z 3 ^ lam • ((j.1.1, 0), (j.2.1, 0)) := by
    simp [unweight]
  refine (congrArg (fun j => z 3 ^ (1 - lam) • jetLinearization _ _ _ _ j) hu).trans ?_
  rw [linearization_smul, smul_smul, ← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]

/-- **The linearisations at fields with the same pole differ by a compact operator** between the
weighted spaces.  The hypothesis is the comparison of `y L` at both pairs of fields. -/
theorem isCompactOperator_sub_of_eq_add
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F F₁ : Fields P}
    (h : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ∃ c : Coord → fieldValues G →L[ℝ] equationValues G, ContinuousOn c (domain φ) ∧
        (∀ z ∈ domain φ, z 3 = 0 → c z = 0) ∧
        ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → scaledLinearization g F φ i u z =
          scaledLinearization g F₁ φ i u z + c z (u z))
    {𝒰 : Atlas P o} {lam : ℝ} {T T₁ : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (hT : IsLinearisationOn g F T) (hT₁ : IsLinearisationOn g F₁ T₁) :
    IsCompactOperator (T - T₁) := by
  choose c hc hc₀ hL using fun d =>
    h (𝒰.chart d) (𝒰.isOrientedChart d) (𝒰.triv d) (𝒰.source_subset d)
  refine isCompactOperator_of_norm_rep_le (fun d => (hc d).norm)
    (fun d z hz h0 => by rw [hc₀ d z hz h0, norm_zero]) fun f d => ?_
  filter_upwards [hT f d, hT₁ f d, Lp.coeFn_sub ((T f).1 d) ((T₁ f).1 d),
    f.isWeightedForm_rep.1.1 d, f.isWeightedForm_rep.2.1 d,
    ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z h1 h2 h3 h4 h5 hz
  refine le_of_eq_of_le (congrArg norm (h3.trans (congrArg₂ (· - ·) h1 h2)))
    (norm_smul_linearization_sub_le hz.2 (fun u => hL d u z hz.1.1 hz.2) lam
      fun ν => ⟨h4.1 ν, h5.1 ν⟩)

end Values

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- **At a Nahm pole the linearisation has smooth coefficients up to a compact operator.**  For
fields `F` with a Nahm pole on a compact manifold there are fields `F₁` with the same pole at which
all coefficients of `y L` are smooth up to `y = 0`.  Both linearisations have the same indicial
roots and elliptic weights, and between the weighted spaces, for every weight, they are bounded
operators that differ by a compact one, so that one of them is Fredholm exactly when the other
is. -/
theorem exists_smooth_comparison_isFredholm (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
    {t : Fin 3 → Matrix n n ℂ} {F : Fields P} (hpole : IsNahmPole g o t F) :
    ∃ F₁ : Fields P, IsNahmPole g o t F₁ ∧
      IsEllipticUniformlyDegenerate P o (scaledLinearization g F₁) ∞ ∧
      (∀ x lam, IsIndicialRoot P o (scaledLinearization g F) x lam ↔
        IsIndicialRoot P o (scaledLinearization g F₁) x lam) ∧
      (∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam ↔
        IsEllipticWeight P o (scaledLinearization g F₁) lam) ∧
      ∀ (𝒰 : Atlas P o) (lam : ℝ), ∃ T T₁ : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
        IsLinearisationOn g F T ∧ IsLinearisationOn g F₁ T₁ ∧ IsCompactOperator (T - T₁) ∧
          (T.IsFredholm ↔ T₁.IsFredholm) := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  have hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX Y hY =>
    Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed (hspan X hX) (hspan Y hY))
  obtain ⟨F₁, hpole₁, hell, hadd, hroot, hweight⟩ := exists_smooth_comparison hG hpole
  refine ⟨F₁, hpole₁, hell, hroot, hweight, fun 𝒰 lam => ?_⟩
  obtain ⟨T, hT⟩ := exists_isLinearisationOn hpole hlie 𝒰 lam
  obtain ⟨T₁, hT₁⟩ := exists_isLinearisationOn hpole₁ hlie 𝒰 lam
  have hK := isCompactOperator_sub_of_eq_add hadd hT hT₁
  refine ⟨T, T₁, hT, hT₁, hK, fun h => ?_, fun h => ?_⟩
  · simpa using (FloerAnalysis.isFredholm_add_compact h (K := T₁ - T) (by simpa using hK.neg)).1
  · simpa using (FloerAnalysis.isFredholm_add_compact h hK).1

end KapustinWitten

end
