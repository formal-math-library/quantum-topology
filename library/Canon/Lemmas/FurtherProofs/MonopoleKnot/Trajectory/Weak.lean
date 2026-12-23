/-
Weak solutions of the adjoint equation along a flow line are obstructions.
-/
import Canon.Lemmas.Analysis.ExponentialIntegrable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Regular
import Canon.Lemmas.FurtherProofs.PropertyP.End.OrientedFrame

/-!
# Weak solutions of the adjoint equation

A square integrable section on the cylinder which is orthogonal to the linearised equation along a
flow line, for all variations with compact support in time, is an obstruction.

## Main result

* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_isObstruction_of_weak`: the theorem.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer Filter UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- Weighted paths run backwards. -/
theorem comp_neg_mem_weightedPaths {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : Module.End ℝ S} {hT : SolvableOperator T} {a b : ℝ} {p : ℝ → S}
    (hp : p ∈ InstantonKnot.weightedPaths hT a b) :
    (fun t => p (-t)) ∈ InstantonKnot.weightedPaths hT (-b) (-a) := fun n j => by
  have h := isBddSmooth_comp_neg (hp n j)
  have h1 (t : ℝ) : weightExponent a b (-t) = weightExponent (-b) (-a) t := by
    simp only [weightExponent, neg_neg]
    ring
  simpa only [h1] using h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- Decaying paths of sections are square integrable in the time and the point. -/
theorem IsJetScale.memLp {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {T : Module.End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T}
    (h : IsJetScale hT) (hc : InstantonKnot.HasSmoothCore hT) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → FrameFields e.isFrame P} (hf : f ∈ InstantonKnot.weightedPaths hT (-δ) δ) :
    MemLp (fun p : ℝ × Y => f p.1 p.2) 2 (volume.prod (frameVolume e.toFun)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := CompactSpace.isFiniteMeasure (μ := frameVolume e.toFun)
  have hs := ((h.isSmoothFamily_iff hc).2 (contDiff_embed_of_mem hf)).continuous
  refine (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).2 ?_
  have hm := (hs.norm.pow 2).aestronglyMeasurable (μ := volume.prod (frameVolume e.toFun))
  refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun t =>
    integrable_frameVolume e.isFrame ((f t).contMDiff.continuous.norm.pow 2), ?_⟩
  obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hδ hf 0
  refine ((integrable_exp_neg_abs_time hδ).const_mul (C ^ 2)).mono' hm.norm.integral_prod_right'
    (ae_of_all _ fun t => ?_)
  have h1 : ∫ y, ‖‖f t y‖ ^ 2‖ ∂frameVolume e.toFun = ‖f t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq, norm_pow, norm_norm]
  have h2 := hC t
  rw [SolvableOperator.embed_zero, Completion.norm_coe] at h2
  refine (congrArg norm h1).trans_le ?_
  rw [norm_pow, norm_norm]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 ?_) two_ne_zero) (sq_nonneg C)
  nlinarith [abs_nonneg t]

variable {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hq : IsTame e.isFrame u q) (hz : IsFlowLine e.isFrame u q x y z)

include hu hu0

/-- Weak solutions of the adjoint equation along a flow line are obstructions, for an oriented
frame. -/
theorem IsFlowLine.exists_isObstruction_of_orientedFrame (hx : IsMonopole e.isFrame u q x)
    (hy : IsMonopole e.isFrame u q y)
    (hxN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun x))
    (hyN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun y))
    {G : ℝ × Y → SpinorPair} (hG : MemLp G 2 (volume.prod (frameVolume e.toFun)))
    (hw : ∀ V W : ℝ → FrameFields e.isFrame SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(V t)) →
      (∀ t y, HasDerivAt (fun s => V s y) (W t y) t) → (∃ R, ∀ t, R ≤ |t| → V t = 0) →
      ∫ p, ⟪G p, (W p.1 + sliceOperator hn hq.isSmoothMap (isSmoothField_slice hz.smooth p.1)
        (V p.1)) p.2⟫ ∂volume.prod (frameVolume e.toFun) = 0) :
    ∃ k, IsObstruction e.isFrame u q z k ∧
      G =ᵐ[volume.prod (frameVolume e.toFun)] fun p => extendedSection (0, k p.1) p.2 := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := CompactSpace.isFiniteMeasure (μ := frameVolume e.toFun)
  set μ := (volume : Measure ℝ).prod (frameVolume e.toFun)
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hs {r : ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
      (hv : v ∈ InstantonKnot.weightedPaths hT (-r) r) :
      FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) :=
    (h.isSmoothFamily_iff hc).2 (contDiff_embed_of_mem hv)
  have hE := hz.isExponentialPath hu hu0 hT hq hx hy hxN hyN
  have hzs := isSmoothField_slice hz.smooth
  have hi {F F' : ℝ × Y → SpinorPair} (hF : MemLp F 2 μ) (hF' : MemLp F' 2 μ) :
      Integrable (fun p => ⟪F p, F' p⟫) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hF'.toLp F')).congr ?_
    filter_upwards [hF.coeFn_toLp, hF'.coeFn_toLp] with p h1 h2
    rw [h1, h2]
  -- the product with `G` as a functional on the decaying paths
  let φ : InstantonKnot.weightedPaths hT (-1) 1 →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ p, ⟪G p, f.1 p.1 p.2⟫ ∂μ
      map_add' := fun f g => by
        rw [← integral_add (hi hG (h.memLp hc one_pos f.2)) (hi hG (h.memLp hc one_pos g.2))]
        exact integral_congr_ae (ae_of_all _ fun p => inner_add_right _ _ _)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun p => real_inner_smul_right _ _ _) }
  obtain ⟨r, hr, g, hg, hgs, hφ⟩ := hE.exists_adjoint (isSmoothTerm_pairTerm hu hu0 hn hq hT) hc
    (hx.injective_sub_pairTerm hu hu0 hq hxN) (hy.injective_sub_pairTerm hu hu0 hq hyN) one_pos φ
    fun r hr v hv f hvf => by
      obtain ⟨v', hv', hvd⟩ := InstantonKnot.exists_derivative hc hv
      have hvv' (t : ℝ) : v' t + sliceOperator hn hq.isSmoothMap (hzs t) (v t) = f.1 t := by
        have h1 : v' t = f.1 t + freeOperator hn (v t) - pairTerm hn hq.isSmoothMap
            (pairSection e.isFrame (hzs t)) (v t) :=
          Completion.coe_injective _ ((hvd 0 t).unique (hvf t))
        rw [h1, add_sub_assoc, ← LinearMap.sub_apply, freeOperator_sub_pairTerm]
        simp
      -- cut the solution off late
      set b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
      have hb' : Continuous (deriv b) := (b.contDiff (n := ⊤)).continuous_deriv (by simp)
      obtain ⟨M, hM⟩ := hb'.bounded_above_of_compact_support b.hasCompactSupport.deriv
      have hN (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
      have hbs (n : ℕ) : ContDiff ℝ ∞ fun t : ℝ => b (t / (n + 1)) :=
        b.contDiff.comp (contDiff_id.div_const _)
      have hb (n : ℕ) (t : ℝ) :
          HasDerivAt (fun t => b (t / (n + 1))) (deriv b (t / (n + 1)) / (n + 1)) t :=
        (((b.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).div_const _)).congr_deriv (mul_one_div _ _)
      have h1 (n : ℕ) := hw (fun t => b (t / (n + 1)) • v t)
        (fun t => b (t / (n + 1)) • v' t + (deriv b (t / (n + 1)) / (n + 1)) • v t)
        (((hbs n).contMDiff.comp contMDiff_fst).smul (hs hv))
        (fun t y => (hb n t).smul (h.hasDerivAt_of_coe (hs hv) (hvd 0 t) y))
        ⟨2 * (n + 1), fun t ht => by
          have h1 : b (t / (n + 1)) = 0 := b.zero_of_le_dist <| by
            rw [dist_zero_right, norm_div, Real.norm_of_nonneg (hN n).le]
            exact (le_div_iff₀ (hN n)).2 ht
          simp only [h1, zero_smul]⟩
      have hf := h.memLp hc one_pos f.2
      have hvm := h.memLp hc hr hv
      have h2 : Tendsto (fun n : ℕ => ∫ p, ⟪G p, b (p.1 / (n + 1)) • f.1 p.1 p.2 +
          (deriv b (p.1 / (n + 1)) / (n + 1)) • v p.1 p.2⟫ ∂μ) atTop (𝓝 (φ f)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun p => ‖G p‖ * (‖f.1 p.1 p.2‖ + M * ‖v p.1 p.2‖)) (fun n => ?_) ?_ (fun n => ?_) ?_
        · exact hG.1.inner ((((hbs n).continuous.comp continuous_fst).smul
            (hs f.2).continuous).add (((hb'.comp (continuous_fst.div_const _)).div_const _).smul
              (hs hv).continuous)).aestronglyMeasurable
        · exact hG.norm.integrable_mul (hf.norm.add (hvm.norm.const_mul M))
        · refine ae_of_all _ fun p => (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _))
          · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
          · rw [norm_smul, norm_div, Real.norm_of_nonneg (hN n).le]
            refine mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _) ?_).trans (hM _))
              (norm_nonneg _)
            linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · refine ae_of_all _ fun p => ?_
          have h3 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          have h4 : Tendsto (fun n : ℕ => p.1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop h3
          have h5 := (b.continuous.tendsto 0).comp h4
          have h6 := ((hb'.tendsto 0).comp h4).div_atTop h3
          have h7 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
          have h8 := tendsto_const_nhds (x := G p) |>.inner ((h5.smul_const (f.1 p.1 p.2)).add
            (h6.smul_const (v p.1 p.2))) (𝕜 := ℝ)
          rw [h7, one_smul, zero_smul, add_zero] at h8
          exact h8
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => (h1 n).symm.trans ?_)
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [map_smul, ← hvv', FrameFields.coe_add, FrameFields.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_add]
      rw [add_right_comm]
  obtain ⟨h0, hk⟩ := isObstruction_of_solvesPath hu hu0 hq hz.smooth hz.flow hr hg hgs
  refine ⟨_, hk, ?_⟩
  have hg' := comp_neg_mem_weightedPaths hg
  rw [neg_neg] at hg'
  have hgm := h.memLp hc hr hg'
  have hD := hG.sub hgm
  have h1 := ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓘(ℝ, ℝ).prod (𝓡 3))
    (hD.locallyIntegrable (by norm_num)) fun χ hχ hχc => ?_
  · filter_upwards [h1] with p hp
    refine (sub_eq_zero.1 hp).trans (congrFun ?_ p.2)
    exact (extendedSection.apply_symm_apply _).symm.trans
      (congrArg extendedSection (Prod.ext (h0 _) rfl))
  refine ext_inner_left ℝ fun a => ?_
  rw [inner_zero_right, ← integral_inner ((hD.locallyIntegrable
    (by norm_num)).integrable_smul_left_of_hasCompactSupport hχ.continuous hχc)]
  have hVs : FarTopology.InstantonClosed.IsSmoothFamily fun t y => χ (t, y) • a :=
    hχ.smul contMDiff_const
  set V : ℝ → FrameFields e.isFrame SpinorPair := fun t => .mk e.isFrame _ (contMDiff_slice hVs t)
  have hV : V ∈ InstantonKnot.weightedPaths hT (-1) 1 := fun n j => by
    refine isBddSmooth_of_hasCompactSupport ?_ (HasCompactSupport.intro (hχc.image continuous_fst)
      fun t ht => ?_) j
    · simp only [map_smul]
      exact (contDiff_weightExponent _ _).exp.smul (h.contDiff_embed hVs n)
    · have h2 : V t = 0 := FrameFields.ext' (funext fun y => by
        have h3 : χ (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht ⟨_, h, rfl⟩
        exact (congrArg (· • a) h3).trans (zero_smul _ _))
      simp only [h2, smul_zero, map_zero]
  have hVm := h.memLp hc one_pos hV
  have h2 := hφ ⟨V, hV⟩
  have h3 : ∫ t, ⟪V t, g (-t)⟫ = ∫ p, ⟪V p.1 p.2, g (-p.1) p.2⟫ ∂μ := by
    rw [integral_prod _ (hi hVm hgm)]
    exact integral_congr_ae (ae_of_all _ fun t => FrameFields.inner_def _ _)
  have h4 := integral_sub (hi hG hVm) (hi hVm hgm)
  rw [← h3, ← h2] at h4
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (h4.trans (sub_self _))
  have h5 : V p.1 p.2 = χ p • a := rfl
  simp only [h5, Pi.sub_apply, real_inner_smul_right, real_inner_smul_left, inner_sub_right,
    mul_sub, real_inner_comm a]

omit hu hu0 in
/-- **Weak solutions of the adjoint equation** along a flow line are obstructions. -/
theorem IsFlowLine.exists_isObstruction_of_weak {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hz : IsFlowLine he u q x y z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ MonopoleFloer.IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ MonopoleFloer.IsNondegenerate he u q (blowUp e y))
    {G : ℝ × Y → SpinorPair} (hG : MemLp G 2 (volume.prod (frameVolume e)))
    (hw : ∀ V W : ℝ → FrameFields he SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(V t)) →
      (∀ t y, HasDerivAt (fun s => V s y) (W t y) t) → (∃ R, ∀ t, R ≤ |t| → V t = 0) →
      ∫ p, ⟪G p, (W p.1 + sliceOperator hn hq.isSmoothMap (isSmoothField_slice hz.smooth p.1)
        (V p.1)) p.2⟫ ∂volume.prod (frameVolume e) = 0) :
    ∃ k, IsObstruction he u q z k ∧
      G =ᵐ[volume.prod (frameVolume e)] fun p => extendedSection (0, k p.1) p.2 := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact hz.exists_isObstruction_of_orientedFrame hu hu0 hq hx.1 hy.1 hx.2 hy.2 hG hw

end FurtherProofs.MonopoleKnot
