/-
The bound of the spinors of monopoles for the metrics of a family.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Weitzenbock

/-!
# The bound of the spinors in a family of metrics

Let the left side of the Seiberg-Witten equations for a pair be as small as its spinor in `L²` on a
compact part.  Then the spinor is bounded in `L⁴` there, uniformly for the metrics of a compact
family.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isSmooth_stretchPair`: smooth pairs do not depend on the
  metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_integral_norm_spinor_pow_le`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace SpincBundle

variable (S : SpincBundle T) {χ : M → ℝ} {u : M → PairSpace}

/-- A smooth pair is smooth for every metric. -/
theorem isSmooth_stretchPair (G : T.Stretch) (hu : S.pairs.IsSmooth u) :
    (S.stretch G).pairs.IsSmooth (stretchPair G u) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hu
  exact MetricBundle.isSmooth_prod.2
    ⟨((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha, hφ⟩

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}
  (hG : MetricFrame.IsSmoothFamily G)

include hG

/-- The length of the gradient of a function for the metrics of a smooth family is continuous. -/
theorem continuousAt_norm_gradient (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (z₀ : Λ × M) :
    ContinuousAt (fun z : Λ × M =>
      ‖(MetricBundle.trivial (T.stretch (G z.1)) ℝ).gradient χ z.2‖) z₀ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index z₀.2
  have hk : (univ ×ˢ T.source k : Set (Λ × M)) ∈ 𝓝 z₀ :=
    (isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ _, T.mem_source_index z₀.2⟩
  have h1 (i : Fin 4) : ContinuousAt (fun z : Λ × M =>
      frameDeriv ((T.stretch (G z.1)).gauge k) i χ z.2) z₀ :=
    ((hG.contMDiffOn_frameDeriv (g := fun z => χ z.2) (hχ.comp contMDiff_snd).contMDiffOn
      i).contMDiffAt hk).continuousAt
  refine (((PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).continuousAt.comp
    (continuousAt_pi.2 h1)).norm).congr ?_
  filter_upwards [hk] with z hz
  refine Eq.trans (congrArg norm (PiLp.ext fun i => ?_))
    (((MetricBundle.trivial (T.stretch (G z.1)) ℝ).forms.turn k z.2).norm_map _)
  have h2 := MetricBundle.forms_read_gradient (F := MetricBundle.trivial (T.stretch (G z.1)) ℝ)
    hz.2 (hχ.mdifferentiable (by simp) z.2) i
  refine Eq.trans ?_ h2.symm
  exact (add_eq_left.2 (((MetricBundle.trivial (T.stretch (G z.1)) ℝ).gaugeForm_apply k i z.2
    _).trans (Finset.sum_eq_zero fun j _ => smul_zero _))).symm

omit [FiniteDimensional ℝ E] in
/-- The volume of the metrics of a smooth family is continuous. -/
private theorem continuousAt_det (z₀ : Λ × M) :
    ContinuousAt (fun z : Λ × M => ((G z.1).toFun z.2).det) z₀ := by
  set k := T.index z₀.2
  have hk : (univ ×ˢ T.source k : Set (Λ × M)) ∈ 𝓝 z₀ :=
    (isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ _, T.mem_source_index z₀.2⟩
  have h : Continuous fun A : Fin 4 → Fin 4 → ℝ => (Matrix.of A).det := continuous_id.matrix_det
  refine (h.continuousAt.comp (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    ((hG k i j).contMDiffAt hk).continuousAt)).congr (Eventually.of_forall fun z => ?_)
  exact (G z.1).det_turned k z.2

variable [BoundarylessManifold I M]

/-- The bounds for all metrics of a compact family. -/
private theorem exists_bounds {K : Set Λ} (hK : IsCompact K) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    {Q : Set M} (hQ : IsCompact Q) : ∃ C, 0 < C ∧ ∀ z ∈ K ×ˢ Q,
      (∀ i j p, ‖(S.stretch (G z.1)).plus.curvatureMap i j z.2 p‖ ≤ C * ‖p‖) ∧
        ‖(MetricBundle.trivial (T.stretch (G z.1)) ℝ).gradient χ z.2‖ ≤ C ∧
          ((G z.1).toFun z.2).det ≤ C ∧ ((G z.1).toFun z.2).det⁻¹ ≤ C := by
  have h0 {C C' : ℝ} (h : C ≤ C') {z : Λ × M}
      (hz : ∀ i j p, ‖(S.stretch (G z.1)).plus.curvatureMap i j z.2 p‖ ≤ C * ‖p‖) (i j p) :
      ‖(S.stretch (G z.1)).plus.curvatureMap i j z.2 p‖ ≤ C' * ‖p‖ :=
    (hz i j p).trans (mul_le_mul_of_nonneg_right h (norm_nonneg p))
  have h1 : ∃ C, ∀ z ∈ K ×ˢ Q, ∀ i j p,
      ‖(S.stretch (G z.1)).plus.curvatureMap i j z.2 p‖ ≤ C * ‖p‖ := by
    refine (hK.prod hQ).induction_on (p := fun s => ∃ C, ∀ z ∈ s, ∀ i j p,
      ‖(S.stretch (G z.1)).plus.curvatureMap i j z.2 p‖ ≤ C * ‖p‖) ⟨0, by simp⟩
      (fun s t hst ⟨C, hC⟩ => ⟨C, fun z hz => hC z (hst hz)⟩)
      (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz => hz.elim
        (fun hz => h0 (le_max_left _ _) (hC z hz)) fun hz => h0 (le_max_right _ _) (hC' z hz)⟩)
      fun z _ => ?_
    obtain ⟨C, hC⟩ := S.exists_norm_curvatureMap_stretch_le hG z.1 z.2
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun z hz => hz⟩
  have h2 {f : Λ × M → ℝ} (hf : ∀ z, ContinuousAt f z) : ∃ C, ∀ z ∈ K ×ˢ Q, f z ≤ C :=
    ((hK.prod hQ).bddAbove_image (continuous_iff_continuousAt.2 hf).continuousOn).imp
      fun C hC z hz => hC (mem_image_of_mem f hz)
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h5⟩ := h2 (continuousAt_norm_gradient hG hχ)
  obtain ⟨C₃, h3⟩ := h2 (continuousAt_det hG)
  obtain ⟨C₄, h4⟩ := h2 fun z => (continuousAt_det hG z).inv₀ ((G z.1).det_pos z.2).ne'
  refine ⟨max 1 (max (max C₁ C₂) (max C₃ C₄)), lt_max_of_lt_left one_pos, fun z hz =>
    ⟨h0 ?_ (h1 z hz), (h5 z hz).trans ?_, (h3 z hz).trans ?_, (h4 z hz).trans ?_⟩⟩ <;> simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

omit hG in
/-- Integrals over a compact set for two metrics which are close to each other there. -/
private theorem integral_stretch {G : T.Stretch} {C : ℝ} {Q : Set M} (hQ : IsCompact Q)
    (hC : ∀ x ∈ Q, (G.toFun x).det ≤ C ∧ (G.toFun x).det⁻¹ ≤ C) {g : M → ℝ}
    (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x) (hgQ : ∀ x ∉ Q, g x = 0) :
    ∫ x, g x ∂T.volume ≤ C * ∫ x, g x ∂(T.stretch G).volume ∧
      ∫ x, g x ∂(T.stretch G).volume ≤ C * ∫ x, g x ∂T.volume := by
  have hρ : Continuous fun x => (G.toFun x).det⁻¹ :=
    G.continuous_det.inv₀ fun x => (G.det_pos x).ne'
  have h1 : ∫ x, g x ∂(T.stretch G).volume = ∫ x, (G.toFun x).det⁻¹ * g x ∂T.volume := by
    rw [G.volume_stretch, integral_withDensity_eq_integral_toReal_smul
      hρ.measurable.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (inv_nonneg.2 (G.det_pos x).le), smul_eq_mul]
  have hi {f : M → ℝ} (hf : Continuous f) (hfQ : ∀ x ∉ Q, f x = 0) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hQ hfQ)
  have i1 := hi hg hgQ
  have i2 : Integrable (fun x => (G.toFun x).det⁻¹ * g x) T.volume :=
    hi (hρ.mul hg) fun x hx => mul_eq_zero_of_right _ (hgQ x hx)
  rw [h1, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono i1 (i2.const_mul C) fun x => ?_, integral_mono i2 (i1.const_mul C)
    fun x => ?_⟩
  · by_cases hx : x ∈ Q
    · have h := G.det_pos x
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (h0 x) ?_
      rw [← div_eq_mul_inv, one_le_div h]
      exact (hC x hx).1
    · simp [hgQ x hx]
  · by_cases hx : x ∈ Q
    · exact mul_le_mul_of_nonneg_right (hC x hx).2 (h0 x)
    · simp [hgQ x hx]

/-- **The bound of the spinors** on a compact part, for all metrics of a compact family. -/
theorem exists_integral_norm_spinor_pow_le {K : Set Λ} (hK : IsCompact K)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) (B : ℝ) :
    ∃ C, ∀ l ∈ K, ∀ v, S.pairs.IsSmooth v →
      ∫ x, χ x ^ 4 * ‖S.theory.equation (G l) v x‖ ^ 2 ∂T.volume ≤
        B * ∫ x, χ x ^ 4 * (1 + ‖(v x).snd‖ ^ 2) ∂T.volume →
      ∫ x, χ x ^ 4 * ‖(v x).snd‖ ^ 4 ∂T.volume ≤ C := by
  obtain ⟨C, hC0, hC⟩ := S.exists_bounds hG hK hχ hc
  refine ⟨2 * ((8 * C ^ 2 * |B| + 32 * C ^ 4 * B ^ 2) * ∫ x, χ x ^ 4 ∂T.volume +
    C ^ 2 * ∫ x in tsupport χ, (1024 * C ^ 4 + 4096 * C ^ 2 * χ x ^ 4) ∂T.volume),
      fun l hl v hv hB => ?_⟩
  have hu := S.isSmooth_stretchPair (G l) hv
  have hC' (x : M) (hx : x ∈ tsupport χ) := hC (l, x) ⟨hl, hx⟩
  dsimp only at hC'
  have h1 := (S.stretch (G l)).integral_norm_spinor_pow_four_le hχ hc (fun x hx => (hC' x hx).1) hu
  have hφ : Continuous fun x => ‖(v x).snd‖ := (MetricBundle.isSmooth_prod.1 hv).2.continuous_norm
  have hd := (MetricBundle.isSmooth_gradient
    (MetricBundle.isSmooth_trivial (T := T.stretch (G l)).2 hχ)).continuous_norm
  have h0 {x : M} (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h2 := (integral_stretch (g := fun x => χ x ^ 4 * ‖(v x).snd‖ ^ 4) hc
    (fun x hx => (hC' x hx).2.2) ((hχ.continuous.pow 4).mul (hφ.pow 4)) (fun x => by positivity)
      fun x hx => by simp [h0 hx]).1
  have h3 := (integral_stretch (g := fun x => χ x ^ 4 * ‖S.theory.equation (G l) v x‖ ^ 2) hc
    (fun x hx => (hC' x hx).2.2) ((hχ.continuous.pow 4).mul
      (((S.stretch (G l)).isSmooth_equation hu).continuous_norm.pow 2)) (fun x => by positivity)
        fun x hx => by simp [h0 hx]).2
  have c4 := ((hd.pow 4).const_mul 1024).add ((hχ.continuous.pow 4).const_mul (4096 * C ^ 2))
  have h4 := (integral_stretch (g := fun x => 1024 *
    ‖(MetricBundle.trivial (T.stretch (G l)) ℝ).gradient χ x‖ ^ 4 + 4096 * C ^ 2 * χ x ^ 4) hc
      (fun x hx => (hC' x hx).2.2) c4 (fun x => by positivity) fun x hx => by
        simp [h0 hx, MetricBundle.gradient_eq_zero_of_notMem_tsupport hx]).2
  have h5 : ∫ x, (1024 * ‖(MetricBundle.trivial (T.stretch (G l)) ℝ).gradient χ x‖ ^ 4 +
      4096 * C ^ 2 * χ x ^ 4) ∂T.volume ≤
        ∫ x in tsupport χ, (1024 * C ^ 4 + 4096 * C ^ 2 * χ x ^ 4) ∂T.volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) fun x hx => by
      simp [h0 hx, MetricBundle.gradient_eq_zero_of_notMem_tsupport hx]]
    refine setIntegral_mono_on (c4.continuousOn.integrableOn_compact hc)
      ((continuous_const.add ((hχ.continuous.pow 4).const_mul _)).continuousOn.integrableOn_compact
        hc) (isClosed_tsupport χ).measurableSet fun x hx => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (hC' x hx).2.1 4
    linarith
  have hi {g : M → ℝ} (hg : Continuous g) (hgχ : ∀ x ∉ tsupport χ, g x = 0) :
      Integrable g T.volume := hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hc hgχ)
  have i1 : Integrable (fun x => χ x ^ 4 * (1 + ‖(v x).snd‖ ^ 2)) T.volume :=
    hi ((hχ.continuous.pow 4).mul (continuous_const.add (hφ.pow 2))) fun x hx => by simp [h0 hx]
  have i2 : Integrable (fun x => χ x ^ 4 * ‖(v x).snd‖ ^ 4) T.volume :=
    hi ((hχ.continuous.pow 4).mul (hφ.pow 4)) fun x hx => by simp [h0 hx]
  have i3 : Integrable (fun x => χ x ^ 4) T.volume :=
    hi (hχ.continuous.pow 4) fun x hx => by simp [h0 hx]
  have h6 := integral_mono (i1.const_mul (8 * C ^ 2 * |B|)) ((i2.const_mul (1 / 2)).add
    (i3.const_mul (8 * C ^ 2 * |B| + 32 * C ^ 4 * B ^ 2))) fun x => by
      have h7 := mul_nonneg (pow_nonneg (sq_nonneg (χ x)) 2)
        (sq_nonneg (‖(v x).snd‖ ^ 2 - 8 * C ^ 2 * |B|))
      simp only [Pi.add_apply]
      rw [← sq_abs B]
      linarith
  simp only [Pi.add_apply] at h6
  rw [integral_const_mul, integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at h6
  have h7 : 0 ≤ ∫ x, χ x ^ 4 * (1 + ‖(v x).snd‖ ^ 2) ∂T.volume :=
    integral_nonneg fun x => by positivity
  have h8 := h2.trans (mul_le_mul_of_nonneg_left (h1.trans (add_le_add (mul_le_mul_of_nonneg_left
    (h3.trans (mul_le_mul_of_nonneg_left hB hC0.le)) (by norm_num : (0 : ℝ) ≤ 8)) (h4.trans
      (mul_le_mul_of_nonneg_left h5 hC0.le)))) hC0.le)
  have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self B) h7)
    (by positivity : 0 ≤ 8 * C ^ 2)
  linarith

end Family

end SpincBundle

end FurtherProofs.MonopoleKnot
