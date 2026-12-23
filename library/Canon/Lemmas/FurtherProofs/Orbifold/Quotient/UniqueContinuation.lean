/-
Unique continuation over the quotient of a manifold by an involution.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Equation

/-!
# Unique continuation over a quotient by an involution

An orbifold is the quotient of a manifold by an involution.  The solutions over the orbifold of an
equation which sees the images of the leaves are solutions over the manifold of an equation which
sees the leaves.  So unique continuation over the manifold gives unique continuation over the
orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSolutionAlong.comp_proj`: the solutions over the
  manifold.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.hasContinuation`: unique continuation.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {s : Finset (Move I M)} {m : Move I M}
  {θ : Cover I M → ℝ}

private theorem norm_smul_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (v : V) :
    ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The sum of the squares of the function `θ` on the manifold over the points of a fibre. -/
private def fibreSq (m : Move I M) (θ : Cover I M → ℝ) (x : M) : ℝ :=
  θ (lift x) ^ 2 + θ (move m (lift x)) ^ 2

private theorem fibreSq_nonneg (x : M) : 0 ≤ fibreSq m θ x := by
  unfold fibreSq
  positivity

variable [I.Boundaryless] (hs : IsInvolution s m)
include hs

private theorem fibreSq_proj (y : Cover I M) :
    fibreSq m θ (proj y) = θ y ^ 2 + θ (move m y) ^ 2 := by
  obtain h | h := hs.eq_or_eq_move (proj_lift (I := I) (proj y)).symm
  · rw [fibreSq, h]
  · rw [fibreSq, h, hs.move_move, add_comm]

omit [I.Boundaryless] in
private theorem contMDiff_move : ContMDiff I I ∞ (move m : Cover I M → Cover I M) :=
  contMDiffOn_univ.1 (hs.source_eq ▸ contMDiffOn_move m)

private theorem isSmoothFunction_fibreSq (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) :
    IsSmoothFunction I (fibreSq m θ) := by
  have h1 := (hθ.pow 2).add ((hθ.comp (contMDiff_move hs)).pow 2)
  exact (congrArg (ContMDiff I 𝓘(ℝ) ∞) (funext fun y => fibreSq_proj hs y)).mpr h1

/-- The derivatives of the sum of the squares over the fibres are bounded. -/
private theorem exists_abs_frameDeriv_le (hθ : IsBoundedCutoff T.cover.frame θ) :
    ∃ C, ∀ x, fibreSq m θ x ≤ C ∧ ∀ i, |T.frameDeriv i (fibreSq m θ) x| ≤ C := by
  have hσ := isSmoothFunction_fibreSq hs hθ.contMDiff
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have h1 : Continuous fun y => ∑ i, ‖frameDeriv T.cover.frame i (fibreSq m θ ∘ proj) y‖ ^ 2 := by
    simpa [InstantonKnot.MetricBundle.deriv_trivial] using
      ((InstantonKnot.MetricBundle.isSmooth_trivial (T := T.cover)).2
        hσ).continuous_sum_sq_norm_deriv
  have h2 (y : Cover I M) (hy : y ∈ regular) (i : Fin n) :
      ‖frameDeriv T.cover.frame i (fibreSq m θ ∘ proj) y‖ ≤ 4 * C ^ 2 := by
    have h3 : fibreSq m θ ∘ proj = fun y => θ y * θ y + (θ ∘ move m) y * (θ ∘ move m) y :=
      funext fun z => (fibreSq_proj hs z).trans (by simp only [sq, Function.comp_apply])
    have h4 := hθ.contMDiff.mdifferentiable (by simp)
    have h5 := (h4.comp ((contMDiff_move hs).mdifferentiable (by simp))) y
    have h6 : frameDeriv T.cover.frame i (θ ∘ move m) y = frameDeriv T.cover.frame i θ (move m y) :=
      (T.isIdentification_move m).frameDeriv_comp ⟨hs.source_eq ▸ mem_univ y, hy⟩ i (h4 _)
    have h7 {a b : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) : |a * b| ≤ C ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    rw [h3, frameDeriv_fun_add (f := fun z => θ z * θ z)
      (g := fun z => (θ ∘ move m) z * (θ ∘ move m) z) _ _ ((h4 y).mul (h4 y)) (h5.mul h5),
      frameDeriv_fun_mul _ _ (h4 y) (h4 y), frameDeriv_fun_mul _ _ h5 h5, h6]
    have h8 := h7 (hC y).1 ((hC y).2 i)
    have h9 := h7 (hC (move m y)).1 ((hC (move m y)).2 i)
    rw [mul_comm (frameDeriv T.cover.frame i θ y),
      mul_comm (frameDeriv T.cover.frame i θ (move m y))]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    simp only [Real.norm_eq_abs, Function.comp_apply]
    linarith
  have h3 (y : Cover I M) : ∑ i, ‖frameDeriv T.cover.frame i (fibreSq m θ ∘ proj) y‖ ^ 2 ≤
      ∑ _i : Fin n, (4 * C ^ 2) ^ 2 :=
    closure_minimal (fun z hz => Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h2 z hz i) 2) (isClosed_le h1 continuous_const)
        (dense_regular y)
  refine ⟨max (2 * C ^ 2) (√(∑ _i : Fin n, (4 * C ^ 2) ^ 2)), fun x => ⟨?_, fun i => ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    have h4 (y : Cover I M) : θ y ^ 2 ≤ C ^ 2 :=
      sq_le_sq' (abs_le.1 (hC y).1).1 (abs_le.1 (hC y).1).2
    rw [fibreSq, two_mul]
    exact add_le_add (h4 _) (h4 _)
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right _ _)
    exact (Finset.single_le_sum (f := fun i => ‖frameDeriv T.cover.frame i (fibreSq m θ ∘ proj)
      (lift x)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h3 _)

/-- Cut-offs whose squares tend to the sum of the squares over the fibres. -/
private theorem isBoundedCutoff_fibreSq (hθ : IsBoundedCutoff T.cover.frame θ) {ε : ℝ}
    (hε : 0 < ε) : T.IsBoundedCutoff fun x => fibreSq m θ x / √(fibreSq m θ x + ε) := by
  obtain ⟨C, hC⟩ := exists_abs_frameDeriv_le hs hθ
  have hσ := isSmoothFunction_fibreSq hs hθ.contMDiff
  have h0 (x : M) : fibreSq m θ x ∈ Icc 0 C := ⟨fibreSq_nonneg x, (hC x).1⟩
  have h1 : ContDiffOn ℝ ∞ (fun t => t / √(t + ε)) (Ioi (-ε)) :=
    contDiffOn_id.div ((contDiffOn_id.add contDiffOn_const).sqrt fun t ht =>
      (neg_lt_iff_pos_add.1 ht).ne') fun t ht => (Real.sqrt_pos.2 (neg_lt_iff_pos_add.1 ht)).ne'
  have h2 : Icc 0 C ⊆ Ioi (-ε) := fun t ht => (neg_lt_zero.2 hε).trans_le ht.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.continuousOn.mono h2)
  obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h1.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono h2)
  refine ⟨fun y => ?_, max K (K' * C), fun x =>
    ⟨(hK _ (h0 x)).trans (le_max_left _ _), fun i => ?_⟩⟩
  · exact ContDiffAt.comp_contMDiffAt (f := fibreSq m θ ∘ proj) (x := y)
      (h1.contDiffAt (isOpen_Ioi.mem_nhds (h2 (h0 (proj y))))) (hσ y)
  · rw [T.frameDeriv_fun_comp hσ ((h1.contDiffAt (isOpen_Ioi.mem_nhds (h2 (h0 x)))).differentiableAt
      (by simp)), abs_mul]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (hK' _ (h0 x)) ((hC x).2 i) (abs_nonneg _)
      ((norm_nonneg _).trans (hK' _ (h0 x)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Integrals over the manifold of squares with weights. -/
private theorem lintegral_smul_comp_proj (hθ : Continuous θ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} (hf : AEStronglyMeasurable f T.volume) :
    ∫⁻ y, ‖θ y • f (proj y)‖ₑ ^ 2 ∂T.cover.volume =
      ∫⁻ x, ENNReal.ofReal (fibreSq m θ x * ‖f x‖ ^ 2) ∂T.volume := by
  classical
  have h1 : ∀ᵐ y ∂T.cover.volume, f (proj y) = hf.mk f (proj y) :=
    T.ae_volume_iff.1 hf.ae_eq_mk
  rw [lintegral_congr_ae (g := fun y => ‖θ y • hf.mk f (proj y)‖ₑ ^ 2)
    (h1.mono fun y hy => by simp only [hy]), T.lintegral_cover]
  · refine lintegral_congr_ae ?_
    have h2 : ∀ᵐ x ∂T.volume, (lift x : Cover I M) ∈ regular := by
      refine T.ae_volume_iff.2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
      exact lift_mem_regular_iff.2 (not_not.1 hy)
    filter_upwards [h2, hf.ae_eq_mk] with x hx hfx
    have h3 : (proj ⁻¹' {x} : Set (Cover I M)) =
        ↑({lift x, move m (lift x)} : Finset (Cover I M)) := by
      ext z
      rw [mem_preimage, mem_singleton_iff, Finset.coe_pair, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hz => hs.eq_or_eq_move ((proj_lift x).trans hz.symm), ?_⟩
      rintro (rfl | rfl)
      exacts [proj_lift x, (hs.proj_move _).trans (proj_lift x)]
    refine (congrArg (fun S : Set (Cover I M) => ∑' y : S, ‖θ y • hf.mk f (proj y.1)‖ₑ ^ 2)
      h3).trans ?_
    rw [Finset.tsum_subtype' _ fun y => ‖θ y • hf.mk f (proj y)‖ₑ ^ 2,
      Finset.sum_pair (hs.move_ne hx).symm, hs.proj_move, proj_lift, ← hfx]
    have h4 (c : ℝ) : ‖c • f x‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2 * ‖f x‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul_sq]
    rw [h4, h4, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    rfl
  · exact (((hθ.stronglyMeasurable.smul (hf.stronglyMeasurable_mk.comp_measurable
      continuous_proj.measurable)).enorm).pow_const 2)

/-- Integrals over the manifold of squares with weights. -/
private theorem integral_smul_comp_proj (hθ : Continuous θ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} (hf : AEStronglyMeasurable f T.volume) :
    ∫ y, ‖θ y • f (proj y)‖ ^ 2 ∂T.cover.volume = ∫ x, fibreSq m θ x * ‖f x‖ ^ 2 ∂T.volume := by
  have h1 : AEStronglyMeasurable (fun y => f (proj y)) T.cover.volume :=
    T.aestronglyMeasurable_iff.1 hf
  have h2 : Measurable (fibreSq m θ) := (((hθ.measurable.comp measurable_lift).pow_const 2).add
    ((hθ.comp (contMDiff_move hs).continuous).measurable.comp measurable_lift |>.pow_const 2))
  have h3 : AEStronglyMeasurable (fun y => ‖θ y • f (proj y)‖ ^ 2) T.cover.volume :=
    (hθ.aestronglyMeasurable.smul h1).norm.pow 2
  have h4 : AEStronglyMeasurable (fun x => fibreSq m θ x * ‖f x‖ ^ 2) T.volume :=
    h2.aestronglyMeasurable.mul (hf.norm.pow 2)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) h3,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => mul_nonneg (fibreSq_nonneg _)
      (sq_nonneg _)) h4, ← lintegral_smul_comp_proj hs hθ hf]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {f : M → V}
  {g : M → PiLp 2 fun _ : Fin n => V} {Z : Cover I M → Set (Cover I M)}

/-- **Solutions over the manifold.** -/
theorem IsSolutionAlong.comp_proj (hZ : ∀ y, ∀ z ∈ Z y, move m z ∈ Z (move m y))
    (h : F.IsSolutionAlong F' γ (fun x => proj '' Z (lift x)) f g) (hf : MemLp f 2 T.volume) :
    F.cover.IsSolutionAlong F'.cover γ Z (f ∘ proj) (g ∘ proj) where
  isLocalJet := h.isLocalJet.comp_proj
  exists_field := by
    obtain ⟨Y, hY, h1⟩ := h.exists_field
    refine ⟨fun y => Y (proj y), hY, fun U hU hZU => ?_⟩
    have h2 := T.ae_volume_iff.1 (h1 _ (isOpenMap_proj U hU) fun x => ?_)
    · filter_upwards [h2] with y hy hyU using hy (mem_image_of_mem _ hyU)
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, huz⟩
      obtain rfl | rfl := hs.eq_or_eq_move huz.symm
      · exact disjoint_left.1 (hZU _) hz hu
      · exact disjoint_left.1 (hZU _) (hZ _ _ hz) hu
  exists_integral_le := by
    obtain ⟨C, hC⟩ := h.exists_integral_le
    refine ⟨max C 0, fun θ hθ hθZ => ?_⟩
    have hg : AEStronglyMeasurable (fun x => ∑ i, γ i (g x i)) T.volume := by
      have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
      have : SigmaCompactSpace M := sigmaCompactSpace_quotient I M
      let K : CompactExhaustion M := default
      have h1 : AEStronglyMeasurable g T.volume := by
        rw [← Measure.restrict_univ (μ := T.volume), ← K.iUnion_eq, aestronglyMeasurable_iUnion_iff]
        exact fun k => (h.isLocalJet.memLp_deriv (K.isCompact k)).1
      have h2 : Continuous fun v : PiLp 2 fun _ : Fin n => V => ∑ i, γ i (v i) := by fun_prop
      exact h2.comp_aestronglyMeasurable h1
    have e1 := integral_smul_comp_proj hs hθ.contMDiff.continuous hg
    have e2 := integral_smul_comp_proj hs hθ.contMDiff.continuous hf.1
    refine (e1.trans_le ?_).trans_eq (congrArg _ e2.symm)
    by_cases hi : Integrable (fun x => fibreSq m θ x * ‖∑ i, γ i (g x i)‖ ^ 2) T.volume
    swap
    · rw [integral_undef hi]
      exact mul_nonneg (le_max_right _ _)
        (integral_nonneg fun x => mul_nonneg (fibreSq_nonneg _) (sq_nonneg _))
    set φ : ℕ → M → ℝ := fun k x => fibreSq m θ x / √(fibreSq m θ x + (k + 1 : ℝ)⁻¹)
    have hφ (k : ℕ) : T.IsBoundedCutoff (φ k) := isBoundedCutoff_fibreSq hs hθ (by positivity)
    have h1 (k : ℕ) (x : M) : φ k x ^ 2 ≤ fibreSq m θ x ∧
        fibreSq m θ x - (k + 1 : ℝ)⁻¹ ≤ φ k x ^ 2 := by
      have h2 := fibreSq_nonneg (m := m) (θ := θ) x
      have h3 : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
      have h4 : φ k x ^ 2 = fibreSq m θ x ^ 2 / (fibreSq m θ x + (k + 1 : ℝ)⁻¹) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [h4, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      constructor <;> nlinarith
    have h2 (k : ℕ) := hC (φ k) (hφ k) fun x => by
      rintro _ ⟨z, hz, rfl⟩
      have h3 : fibreSq m θ (proj z) = fibreSq m θ x := by
        rw [fibreSq_proj hs, hθZ _ z hz, hθZ _ _ (hZ _ _ hz)]
        rfl
      simp only [φ, h3]
    have h4 (x : M) : Tendsto (fun k => φ k x ^ 2) atTop (𝓝 (fibreSq m θ x)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun k => (h1 k x).2)
        fun k => (h1 k x).1
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (fibreSq m θ x)
    refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
      (F := fun k x => ‖φ k x • ∑ i, γ i (g x i)‖ ^ 2) _
      (fun k => ((hφ k).contMDiff.continuous.aestronglyMeasurable.smul hg).norm.pow 2) hi
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)) fun k => (h2 k).trans
        (mul_le_mul (le_max_left _ _) (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ?_ (ae_of_all _ fun x => ?_)) (integral_nonneg fun _ => sq_nonneg _) (le_max_right _ _))
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul_sq]
      exact mul_le_mul_of_nonneg_right (h1 k x).1 (sq_nonneg _)
    · simp only [norm_smul_sq]
      exact (h4 x).mul_const _
    · obtain ⟨B, hB⟩ := exists_abs_frameDeriv_le hs hθ
      have h5 := (isSmoothFunction_fibreSq hs hθ.contMDiff).continuous
      refine ((hf.integrable_norm_pow two_ne_zero).const_mul B).mono'
        (h5.aestronglyMeasurable.mul (hf.1.norm.pow 2)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fibreSq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hB x).1 (sq_nonneg _)
    · exact (norm_smul_sq _ _).trans_le (mul_le_mul_of_nonneg_right (h1 k x).1 (sq_nonneg _))

end MetricBundle

/-- **Unique continuation over a quotient by an involution.**  If the equation over the manifold has
unique continuation for leaves which the involution keeps, so has that over the orbifold. -/
theorem OrbifoldSpace.IsInvolution.hasContinuation {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {Z : Cover I M → Set (Cover I M)} (hZ : ∀ y, ∀ z ∈ Z y, move m z ∈ Z (move m y)) {U : Set M}
    (h : F.onCover.HasContinuation Z (proj ⁻¹' U)) :
    F.HasContinuation (fun x => proj '' Z (lift x)) U := fun f _ hf h0 =>
  T.ae_volume_iff.2 (h _ _ (hf.comp_proj hs hZ (Lp.memLp f)) (T.ae_volume_iff.1 h0))

end FurtherProofs.Orbifold
