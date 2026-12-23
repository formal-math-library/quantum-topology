/-
The Coulomb gauge of pairs of a form and a spinor near a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Charge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.CoulombNear

/-!
# The Coulomb gauge of pairs near a point

Near each point of a Riemannian four-manifold a pair of a form and a spinor is gauge equivalent to
one whose form has no divergence and is bounded in square mean by the energy.

## Main results

* `FurtherProofs.MonopoleKnot.sum_turn_extDeriv_trivial`,
  `FurtherProofs.MonopoleKnot.divergence_trivial`: the exterior derivative and the divergence of a
  form in the frame of a gauge.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_coulomb_gauge`: the Coulomb gauge.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {k : T.Index}

/-- The components of a form in a gauge are differentiable. -/
private theorem mdifferentiableAt_read {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {x : M}
    (hx : x ∈ T.source k) (ha : (MetricBundle.trivial T ℝ).forms.IsDiffAt a x) (i : Fin 4) :
    MDifferentiableAt I 𝓘(ℝ) (fun y => (MetricBundle.trivial T ℝ).forms.read k a y i) x :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : _ →L[ℝ] ℝ).differentiableAt.comp_mdifferentiableAt
    ((MetricBundle.isDiffAt_iff hx).1 ha)

/-- **The exterior derivative** of a form in the frame of a gauge. -/
theorem sum_turn_extDeriv_trivial {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {x : T.piece k}
    (ha : (MetricBundle.trivial T ℝ).forms.IsDiffAt a x) (i j : Fin 4) :
    let b (i : Fin 4) (y : T.piece k) : ℝ := (MetricBundle.trivial T ℝ).forms.read k a y i
    frameDeriv (T.gaugeFrame k) i (b j) x - frameDeriv (T.gaugeFrame k) j (b i) x -
        ∑ m, structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m x * b m x =
      ∑ p, ∑ q, T.turn k x i p * T.turn k x j q * (MetricBundle.trivial T ℝ).extDeriv a p q x := by
  intro b
  have h1 := MetricBundle.sum_turn_extDeriv x.2 ha i j
  have h2 (i j : Fin 4) : frameDeriv (T.gaugeFrame k) i (b j) x = _ :=
    T.frameDeriv_gaugeFrame_eq (mdifferentiableAt_read x.2 ha j) i
  have h3 (p : Fin 4) (v : ℝ) : (MetricBundle.trivial T ℝ).form k p x v = 0 := rfl
  simp only [h3, smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at h1
  rw [h2, h2]
  simp only [T.structureFunction_gaugeFrame]
  exact h1.symm

/-- **The divergence** of a form in the frame of a gauge. -/
theorem divergence_trivial {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {x : T.piece k}
    (ha : (MetricBundle.trivial T ℝ).forms.IsDiffAt a x) :
    let b (i : Fin 4) (y : T.piece k) : ℝ := (MetricBundle.trivial T ℝ).forms.read k a y i
    (MetricBundle.trivial T ℝ).divergence a x = ∑ i, (frameDeriv (T.gaugeFrame k) i (b i) x +
      frameDivergence (T.isLocalFrameOn_gaugeFrame k) i x * b i x) := by
  intro b
  have h1 := MetricBundle.turn_divergence x.2 ha
  have h2 (i : Fin 4) : frameDeriv (T.gaugeFrame k) i (b i) x = _ :=
    T.frameDeriv_gaugeFrame_eq (mdifferentiableAt_read x.2 ha i) i
  have h3 (p : Fin 4) (v : ℝ) : (MetricBundle.trivial T ℝ).form k p x v = 0 := rfl
  simp only [h3, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [h2, frameDivergence]
  simp only [T.structureFunction_gaugeFrame]
  rfl

namespace SpincBundle

variable [BoundarylessManifold I M]

/-- The components of the curvature are bounded by the density of the energy. -/
private theorem abs_curvature_le {a : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) (i j : Fin 4) (x : M) :
    |S.curvature a i j x| ≤ √(S.energyDensity a x) := by
  have h1 := S.algebra.norm_curvature_le_sqrt (lineForm a) i j x
  have h2 : ‖(Complex.I : ℍ[ℝ])‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
      Quaternion.inner_def]
    simp
  rwa [S.curvature_lineForm ha, norm_smul, h2, mul_one, Real.norm_eq_abs, abs_neg,
    energyDensity_lineForm ha] at h1

/-- The exterior derivative of a form in the frame of a gauge for another metric is bounded by the
energy. -/
private theorem exists_sq_extDeriv_le (S : SpincBundle T) (G : T.Stretch) {K : Set M}
    (hK : IsCompact K) (k : T.Index) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ a, (MetricBundle.trivial T ℝ).forms.IsSmooth a → ∀ x ∈ K, ∀ i j,
        (∑ p, ∑ q, T.turn k x i p * T.turn k x j q *
          (MetricBundle.trivial (T.stretch G) ℝ).extDeriv (G.components a) p q x) ^ 2 ≤
            C * (S.energyDensity a x + S.energyDensity 0 x) := by
  obtain ⟨N, hN⟩ := G.exists_abs_le hK
  have h0 : (MetricBundle.trivial T ℝ).forms.IsSmooth (0 : M → PiLp 2 fun _ : Fin 4 => ℝ) :=
    MetricBundle.isSmooth_zero
  refine ⟨2 * (256 * N ^ 2) ^ 2, by positivity, fun a ha x hx i j => ?_⟩
  set r := √(S.energyDensity a x)
  set r₀ := √(S.energyDensity 0 x)
  have h1 (p q : Fin 4) : |(MetricBundle.trivial (T.stretch G) ℝ).extDeriv (G.components a) p q x| ≤
      16 * (N ^ 2 * (r + r₀)) := by
    have h2 : (MetricBundle.trivial (T.stretch G) ℝ).extDeriv (G.components a) p q x =
        ∑ i, ∑ j, G.toFun x p i * G.toFun x q j * (S.curvature a i j x - S.curvature 0 i j x) := by
      have h3 := S.curvature_stretch ha G p q x
      have h4 := S.curvature_stretch h0 G p q x
      have h5 : G.components (0 : M → PiLp 2 fun _ : Fin 4 => ℝ) = 0 := by
        funext y
        ext i
        simp [G.components_apply]
      have h6 : (MetricBundle.trivial (T.stretch G) ℝ).extDeriv 0 p q x = 0 := by
        have h7 (i : Fin 4) : (MetricBundle.trivial (T.stretch G) ℝ).forms.deriv i 0 x = 0 :=
          MetricBundle.deriv_eq_zero_of_notMem_tsupport i
            (by rw [notMem_tsupport_iff_eventuallyEq])
        rw [MetricBundle.extDeriv, h7, h7, PiLp.zero_apply, PiLp.zero_apply, sub_zero]
      rw [curvature] at h3 h4
      rw [h5, h6, add_zero] at h4
      rw [h4] at h3
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact eq_sub_of_add_eq' h3
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans
        (b := ∑ _i : Fin 4, ∑ _j : Fin 4, N ^ 2 * (r + r₀)) ?_)
    · have h3 := (abs_nonneg _).trans (hN x hx p i)
      rw [abs_mul, abs_mul, sq]
      gcongr
      · exact hN x hx p i
      · exact hN x hx q j
      · exact (abs_sub _ _).trans
          (add_le_add (abs_curvature_le ha i j x) (abs_curvature_le h0 i j x))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_of_eq ?_
      ring
  have h2 : |∑ p, ∑ q, T.turn k x i p * T.turn k x j q *
      (MetricBundle.trivial (T.stretch G) ℝ).extDeriv (G.components a) p q x| ≤
        256 * N ^ 2 * (r + r₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans
        (b := ∑ _i : Fin 4, ∑ _j : Fin 4, 16 * (N ^ 2 * (r + r₀))) ?_)
    · rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (T.abs_turn_le_one k x _ _)
        (abs_nonneg _) (T.abs_turn_le_one k x _ _))).trans (h1 _ _)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_of_eq ?_
      ring
  have h3 (a : M → PiLp 2 fun _ : Fin 4 => ℝ) : √(S.energyDensity a x) ^ 2 = S.energyDensity a x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  rw [← h3 a, ← h3 0, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
  rw [mul_pow, mul_comm 2, mul_assoc]
  gcongr
  exact add_sq_le

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- On a compact set the volume for another metric is bounded by that of the metric. -/
private theorem exists_volume_restrict_le (G : T.Stretch) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, (T.stretch G).volume.restrict K ≤ (C : ℝ≥0∞) • T.volume.restrict K := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').continuousOn
  refine ⟨C.toNNReal, ?_⟩
  rw [G.volume_stretch, restrict_withDensity hK.measurableSet, ← withDensity_const]
  exact withDensity_mono ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx)))

/-- The exterior derivative of a form in the frame of a gauge is bounded in square mean by the
energy. -/
private theorem exists_eLpNorm_extDeriv_le (S : SpincBundle T) (G : T.Stretch) {K : Set M}
    (hK : IsCompact K) (k : T.Index) (B : ℝ) :
    ∃ D : ℝ≥0, ∀ a, (MetricBundle.trivial T ℝ).forms.IsSmooth a →
      ∫ x in K, S.energyDensity a x ∂T.volume ≤ B → ∀ i j,
        let b (i : Fin 4) (y : T.piece k) : ℝ :=
          (MetricBundle.trivial (T.stretch G) ℝ).forms.read k (G.components a) y i
        eLpNorm (fun z => frameDeriv ((T.stretch G).gaugeFrame k) i (b j) z -
          frameDeriv ((T.stretch G).gaugeFrame k) j (b i) z -
            ∑ m, structureFunction ((T.stretch G).isLocalFrameOn_gaugeFrame k) i j m z * b m z) 2
          ((frameVolume ((T.stretch G).gaugeFrame k)).restrict (Subtype.val ⁻¹' K)) ≤ D := by
  obtain ⟨C, hC0, hC⟩ := S.exists_sq_extDeriv_le G hK k
  obtain ⟨C', hC'⟩ := exists_volume_restrict_le G hK
  have h0 : (MetricBundle.trivial T ℝ).forms.IsSmooth (0 : M → PiLp 2 fun _ : Fin 4 => ℝ) :=
    MetricBundle.isSmooth_zero
  refine ⟨1 + C' * (C * (B + ∫ x in K, S.energyDensity 0 x ∂T.volume)).toNNReal,
    fun a ha hB i j => ?_⟩
  intro b
  set f : M → ℝ := fun x => ∑ p, ∑ q, T.turn k x i p * T.turn k x j q *
    (MetricBundle.trivial (T.stretch G) ℝ).extDeriv (G.components a) p q x
  have ha' := ((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha
  have h1 (x : T.piece k) : _ = f x :=
    sum_turn_extDeriv_trivial (T := T.stretch G) (x := x) (ha'.isDiffAt (x : M)) i j
  have hv := (T.stretch G).measurableEmbedding_val k
  have h2 (X : ℝ≥0∞) : X ≤ 1 + X ^ 2 := by
    rcases le_total X 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have h3 : eLpNorm (fun z : T.piece k => f z) 2
      ((frameVolume ((T.stretch G).gaugeFrame k)).restrict (Subtype.val ⁻¹' K)) ≤
        eLpNorm f 2 ((C' : ℝ≥0∞) • T.volume.restrict K) := by
    refine (hv.eLpNorm_map_measure (g := f)).symm.trans_le (eLpNorm_mono_measure f ?_)
    exact ((hv.restrict_map _ K).symm.trans (congrArg (Measure.restrict · K)
      ((T.stretch G).map_frameVolume_gaugeFrame k))).trans_le
        ((Measure.restrict_mono_measure Measure.restrict_le_self K).trans hC')
  have h4 : ∫⁻ x in K, ‖f x‖ₑ ^ 2 ∂T.volume ≤
      ENNReal.ofReal (C * (B + ∫ x in K, S.energyDensity 0 x ∂T.volume)) := by
    have i1 := (continuous_energyDensity (S := S) ha).continuousOn.integrableOn_compact
      (μ := T.volume) hK
    have i2 := (continuous_energyDensity (S := S) h0).continuousOn.integrableOn_compact
      (μ := T.volume) hK
    refine (setLIntegral_mono' hK.measurableSet fun x hx => ?_).trans
      ((ofReal_integral_eq_lintegral_ofReal ((i1.add i2).const_mul C) ?_).symm.trans_le
        (ENNReal.ofReal_le_ofReal ?_))
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      exact ENNReal.ofReal_le_ofReal (hC a ha x hx i j)
    · exact ae_of_all _ fun x => mul_nonneg hC0 (add_nonneg
        (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    · rw [integral_const_mul, integral_add' i1 i2]
      gcongr
  have h5 (μ : Measure M) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  refine ((eLpNorm_congr_ae (ae_of_all _ h1)).trans_le h3).trans ((h2 _).trans ?_)
  rw [h5, lintegral_smul_measure, smul_eq_mul]
  push_cast
  gcongr
  exact h4

/-- **The Coulomb gauge near a point.**  A pair is gauge equivalent to one whose form has no
divergence near the point, for another metric, and is bounded in square mean by the energy. -/
theorem exists_coulomb_gauge (S : SpincBundle T) (G : T.Stretch) {K : Set M} (hK : IsCompact K)
    {x : M} (hx : K ∈ 𝓝 x) (B : ℝ) :
    ∃ U : Set (T.piece (T.index x)), IsOpen U ∧ ⟨x, T.mem_source_index x⟩ ∈ U ∧ ∃ D : ℝ≥0,
      ∀ v, S.pairs.IsSmooth v → ∫ y in K, S.energyDensity (fun y => (v y).fst) y ∂T.volume ≤ B →
        ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ (∀ y, ‖g y‖ = 1) ∧
          (∀ y ∈ U, S.theory.fixing G 0 (gauge T g v) y = 0) ∧
          ∑ i, eLpNorm (fun y : T.piece (T.index x) =>
            (S.pairs.read (T.index x) (stretchPair G (gauge T g v)) y).fst i) 2
              ((frameVolume ((T.stretch G).gaugeFrame (T.index x))).restrict U) ≤ D := by
  set k := T.index x
  let x₀ : T.piece k := ⟨x, T.mem_source_index x⟩
  have he := (T.stretch G).isLocalFrameOn_gaugeFrame k
  have := (T.stretch G).sigmaCompactSpace_piece k
  obtain ⟨D, hD⟩ := S.exists_eLpNorm_extDeriv_le G hK k B
  have hO : (Subtype.val ⁻¹' K : Set (T.piece k)) ∈ 𝓝 x₀ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hx
  obtain ⟨U, hU, C, hC⟩ := exists_coulomb_near he x₀ hO
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  have hU' : interior (U ∩ {y | χ y = 1}) ∈ 𝓝 x₀ :=
    interior_mem_nhds.2 (inter_mem hU χ.eventuallyEq_one)
  refine ⟨interior (U ∩ {y | χ y = 1}), isOpen_interior, mem_of_mem_nhds hU', C * (16 * D),
    fun v hv hB => ?_⟩
  obtain ⟨ha, -⟩ := MetricBundle.isSmooth_prod.1 hv
  have ha' := ((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha
  -- the form in the gauge
  let a (i : Fin 4) (y : T.piece k) : ℝ :=
    (MetricBundle.trivial (T.stretch G) ℝ).forms.read k (G.components fun y => (v y).fst) y i
  have has (i : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ (a i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : _ →L[ℝ] ℝ).contMDiff.comp
      ((ha' k).comp_contMDiff contMDiff_subtype_val fun y => y.2)
  obtain ⟨θ, hθ, hdiv, hbd⟩ := hC a has
  -- the gauge transformation
  let ξ : M → ℝ := (MetricBundle.trivial T ℝ).ofPiece k fun y => χ y * θ y
  have hξ : ContMDiff I 𝓘(ℝ) ∞ ξ := MetricBundle.isSmooth_trivial.1
    (MetricBundle.isSmooth_ofPiece _ (χ.contMDiff.mul hθ) χ.hasCompactSupport.mul_right)
  have hξθ (y : T.piece k) : ξ y = χ y * θ y := MetricBundle.ofPiece_apply _ _ y
  let g (y : M) : ℂ := Complex.exp (ξ y * Complex.I)
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g :=
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp hξ
  have hg1 (y : M) : ‖g y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr (i : Fin 4) : EqOn (fun y : T.piece k =>
      (S.pairs.read k (stretchPair G (gauge T g v)) y).fst i)
      (fun y => a i y - frameDeriv ((T.stretch G).gaugeFrame k) i θ y)
      (interior (U ∩ {y | χ y = 1})) := fun y hy => by
    have hξd := hξ.mdifferentiableAt (x := (y : M)) (by simp)
    have h1 : frameDeriv ((T.stretch G).gaugeFrame k) i θ y =
        ∑ j, T.turn k y i j • gaugeForm (T.stretch G) g y j := by
      have h2 : θ =ᶠ[𝓝 y] fun z => ξ z := by
        filter_upwards [isOpen_interior.mem_nhds hy] with z hz
        rw [hξθ, (interior_subset hz).2, one_mul]
      simp only [g, gaugeForm_exp hξd]
      exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ =>
        L ((T.stretch G).gaugeFrame k i y)) h2.mfderiv_eq).trans
          ((T.stretch G).frameDeriv_gaugeFrame k hξd i)
    show (S.pairs.read k (stretchPair G (gauge T g v)) y).fst i = a i y - _
    rw [stretchPair_gauge, h1]
    refine Eq.trans (b := ∑ j, T.turn k y i j • ((stretchPair G v y).fst j -
      gaugeForm (T.stretch G) g y j)) rfl ?_
    simp only [smul_sub, Finset.sum_sub_distrib]
    rfl
  have hms : MeasurableSet (interior (U ∩ {y | χ y = 1})) := isOpen_interior.measurableSet
  refine ⟨g, hg, hg1, fun y hy => ?_, ?_⟩
  · have h1 := (MetricBundle.isSmooth_prod.1
      (isSmooth_stretchPair G (isSmooth_gauge hv hg hg1))).1
    have h2 : (MetricBundle.trivial (T.stretch G) ℝ).divergence
        (fun y => (stretchPair G (gauge T g v) y).fst) y = 0 := by
      refine (divergence_trivial (T := T.stretch G) (x := y) (h1.isDiffAt (y : M))).trans
        (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hdiv y (interior_subset hy).1))
      refine congrArg₂ (· + ·) ?_ (congrArg (frameDivergence he i y * ·) (hr i hy))
      exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L ((T.stretch G).gaugeFrame k i y))
        ((hr i).eventuallyEq_of_mem (isOpen_interior.mem_nhds hy)).mfderiv_eq
    have h3 : ⟪phase Complex.I (0 : ℍ[ℝ]), (stretchPair G (gauge T g v) (y : M)).snd⟫ = 0 := by
      rw [map_zero, inner_zero_left]
    refine (congrArg (fun r : ℝ => WithLp.toLp 2 (WithLp.toLp 2
      (Fin.cons (α := fun _ : Fin 4 => ℝ) r 0), (0 : ℍ[ℝ]))) (congrArg₂ (· + ·) h2 h3)).trans ?_
    exact WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext (Fin.cases (add_zero 0) fun _ => rfl)) rfl)
  · refine (Finset.sum_le_sum fun i _ => ?_).trans (hbd.trans ?_)
    · refine (eLpNorm_congr_ae ((ae_restrict_iff' hms).2
        (ae_of_all _ (hr i)))).trans_le ((eLpNorm_mono_measure _ (Measure.restrict_mono
          (interior_subset.trans inter_subset_left) le_rfl)).trans ?_)
      exact sobolevSize_le_succ
    · push_cast
      gcongr
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hD _ ha hB i j).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end SpincBundle

end FurtherProofs.MonopoleKnot
