/-
Forms which keep a connection in its orbit to first order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap

/-!
# Tangents of the orbits of gauge transformations

Let `B` be a connection on a closed manifold of dimension four, and let `b` be a form.  Suppose that
there are gauge transformations which carry `B + s b` to forms at a distance from `B` which is small
compared with `s`, for arbitrarily small `s`.  Then a subsequence of them has a limit, which
preserves `B`, and `b` is the covariant derivative of a section.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isJet_of_gradient`: a section of class `L²_1`
  with a smooth covariant derivative is smooth.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_covForm_eq_of_near`: tangents of orbits.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory Filter Topology
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Approximate solutions for small multiples of a perturbation.**  They have a subsequence with a
limit in the kernel, and the perturbation carries the limit to the range. -/
theorem exists_tendsto_subseq_mem_range {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : X →L[ℝ] Y} {K : X →L[ℝ] Z}
    (hK : IsCompactOperator K) {C : ℝ} (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖K x‖)) (P : Z →L[ℝ] Y)
    {x : ℕ → X} {R : ℝ} (hx : ∀ n, ‖K (x n)‖ ≤ R) {s : ℕ → ℝ} (hs : ∀ n, s n ≠ 0)
    (hs0 : Tendsto s atTop (𝓝 0))
    (hy : Tendsto (fun n => (s n)⁻¹ • D (x n) + P (K (x n))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) ∧ D a = 0 ∧
      P (K a) ∈ D.range := by
  have h1 : Tendsto (fun n => s n • P (K (x n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hs0.norm.mul_const (‖P‖ * R))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm_of_le (hx n)) (norm_nonneg _)
  have h2 : Tendsto (fun n => D (x n)) atTop (𝓝 0) := by
    have h3 := (hs0.smul hy).sub h1
    rw [smul_zero, sub_zero] at h3
    refine h3.congr fun n => ?_
    rw [smul_add, smul_inv_smul₀ (hs n), add_sub_cancel_right]
  obtain ⟨S, hS⟩ := h2.norm.bddAbove_range
  obtain ⟨φ, a, hφ, ha⟩ := FloerAnalysis.exists_tendsto_subseq_of_norm_le hK h
    (R := |C| * (S + R)) (fun n => (h (x n)).trans (mul_le_mul (le_abs_self C)
      (add_le_add (hS ⟨n, rfl⟩) (hx n)) (by positivity) (abs_nonneg C))) h2
  refine ⟨φ, a, hφ, ha, tendsto_nhds_unique ((D.continuous.tendsto a).comp ha)
    (h2.comp hφ.tendsto_atTop), ?_⟩
  have h3 := (((P ∘L K).continuous.tendsto a).comp ha).sub (hy.comp hφ.tendsto_atTop)
  rw [sub_zero] at h3
  refine (FloerAnalysis.semiFredholm_of_norm_le D K hK h).2.mem_of_tendsto h3
    (.of_forall fun n => ⟨-(s (φ n))⁻¹ • x (φ n), ?_⟩)
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}

/-- The adjoint of the symbol of the deformation operator on sections. -/
theorem sum_adjoint_valueSymbol_single {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (a : PiLp 2 fun _ : Fin 4 => V) :
    ∑ i, ContinuousLinearMap.adjoint (valueSymbol V i) (WithLp.toLp 2 (Pi.single 0 (a i))) = a := by
  refine ext_inner_right ℝ fun b => ?_
  rw [sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single 0]
  · fin_cases i <;> simp [valueSymbol_apply, symbolMatrix, Fin.sum_univ_four]
  · intro m _ hm
    simp [hm]
  · simp

/-- A section of class `L²_1` with a smooth covariant derivative is smooth. -/
theorem MetricBundle.exists_isJet_of_gradient [Nonempty M] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {J : F.jets}
    {c : M → PiLp 2 fun _ : Fin 4 => V} (hc : F.forms.IsSmooth c)
    (hJ : F.jetGradient J =ᵐ[T.volume] c) : ∃ w, F.IsJet J.1 w ∧ F.gradient w = c := by
  obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
  have h1 : F.values.diracOperator (fun i => -ContinuousLinearMap.adjoint (valueSymbol V i)) 0
      (mapJets hL J) =ᵐ[T.volume] fun x => -c x := by
    filter_upwards [coeFn_diracOperator_zero
      (γ := fun i => -ContinuousLinearMap.adjoint (valueSymbol V i)) (mapJets hL J),
      coeFn_jetGradient_mapJets hL J, hJ] with x h2 h3 h4
    rw [h2, h3, h4]
    refine (Finset.sum_neg_distrib _).trans (congrArg _ ?_)
    exact (Finset.sum_congr rfl fun i _ => congrArg _ (hL' (c x i))).trans
      (sum_adjoint_valueSymbol_single (c x))
  obtain ⟨w, hw, -⟩ := F.isParallelSymbol_valueSymbol.adjoint.exists_isJet
    isDiracSymbol_valueSymbol.adjoint T.finrank_eq hc.neg h1
  have h2 := hw.mapJet F.isParallel_values_proj
  have h3 (v : V) : L v 0 = v := by rw [hL']; exact Pi.single_eq_same (M := fun _ => V) 0 v
  have h4 : mapJet T (PiLp.projₗ 2 (fun _ : Fin 4 => V) 0) (mapJets hL J).1 = J.1 := by
    refine jetSpace_ext ?_ ?_
    · filter_upwards [coeFn_mapJet_fst (PiLp.projₗ 2 (fun _ : Fin 4 => V) 0) (mapJets hL J).1,
        coeFn_jetValue_mapJets hL J] with x h5 h6
      rw [h5]
      exact (congrArg (fun p : PiLp 2 fun _ : Fin 4 => V => p 0) h6).trans (h3 _)
    · filter_upwards [coeFn_mapJet_snd (PiLp.projₗ 2 (fun _ : Fin 4 => V) 0) (mapJets hL J).1,
        coeFn_jetGradient_mapJets hL J] with x h5 h6
      rw [h5]
      exact PiLp.ext fun i => (congrArg
        (fun p : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V => p i 0) h6).trans (h3 _)
  rw [h4] at h2
  refine ⟨_, h2, funext fun x => eqOn_of_ae_eq isOpen_univ
    (fun x _ => (isSmooth_gradient h2.isSmooth).isSmoothAt x) (fun x _ => hc.isSmoothAt x) ?_
      (mem_univ x)⟩
  filter_upwards [h2.snd_ae_eq, hJ] with x h5 h6 _
  rw [← h5, ← h6]
  rfl

/-- **Sections which are nearly parallel for small multiples of a perturbation.**  They give a
parallel section which the perturbation carries to a covariant derivative. -/
theorem MetricBundle.exists_gradient_eq_of_near [Nonempty M] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {Z : M → V →L[ℝ] PiLp 2 fun _ : Fin 4 => V}
    (hZ : ∀ u, F.IsSmooth u → F.forms.IsSmooth fun x => Z x (u x))
    (h : ∀ ε > 0, ∃ s ∈ Ioo 0 ε, ∃ u, F.IsSmooth u ∧ (∀ x, ‖u x‖ = 1) ∧
      ∫ x, ‖F.gradient u x + s • Z x (u x)‖ ^ 2 ∂T.volume ≤ ε * s ^ 2) :
    ∃ k ζ, F.IsSmooth k ∧ (∀ x, ‖k x‖ = 1) ∧ F.gradient k = 0 ∧ F.IsSmooth ζ ∧
      F.gradient ζ = fun x => Z x (k x) := by
  have hZL := memLp_top_field hZ
  set P := fieldMulL T.volume Z hZL
  choose s hs u hu hu1 hsu using fun m : ℕ => h (1 / ((m : ℝ) + 1)) (by positivity)
  choose U hU using fun m => (hu m).exists_isJet (HasCompactSupport.of_compactSpace _)
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (fun m => (s m)⁻¹ • F.jetGradient (U m) + P (F.jetValue (U m)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => √(1 / ((m : ℝ) + 1))) (fun m =>
      Real.le_sqrt_of_sq_le ?_) (Real.sqrt_zero ▸ hlim.sqrt)
    have h1 : (s m)⁻¹ • F.jetGradient (U m) + P (F.jetValue (U m)) =
        (s m)⁻¹ • (F.jetGradient (U m) + s m • P (F.jetValue (U m))) := by
      rw [smul_add, inv_smul_smul₀ (hs m).1.ne']
    rw [h1, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
      inv_mul_le_iff₀ (pow_pos (hs m).1 2), mul_comm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae ?_).trans_le (hsu m)
    filter_upwards [Lp.coeFn_add (F.jetGradient (U m)) (s m • P (F.jetValue (U m))),
      Lp.coeFn_smul (s m) (P (F.jetValue (U m))), coeFn_fieldMulL hZL (F.jetValue (U m)),
      (hU m).fst_ae_eq, (hU m).snd_ae_eq] with x h1 h2 h3 h4 h5
    have h6 : F.jetGradient (U m) x = F.gradient (u m) x := h5
    have h7 : F.jetValue (U m) x = u m x := h4
    rw [real_inner_self_eq_norm_sq, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h6, h7]
  have hR (m : ℕ) := Lp.norm_le_of_ae_bound (f := F.jetValue (U m)) zero_le_one
    ((hU m).fst_ae_eq.mono fun x hx => ((congrArg norm hx).trans (hu1 m x)).le)
  have hnorm (K : F.jets) : ‖K‖ ≤ 1 * (‖F.jetGradient K‖ + ‖F.jetValue K‖) := by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h2 : ‖K‖ ^ 2 = ‖F.jetValue K‖ ^ 2 + ‖F.jetGradient K‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 K.1
    nlinarith [norm_nonneg (F.jetValue K), norm_nonneg (F.jetGradient K)]
  obtain ⟨φ, a, -, ha, ha0, J, hJ⟩ := exists_tendsto_subseq_mem_range (D := F.jetGradient)
    (K := F.jetValue) F.isCompactOperator_jetValue hnorm P hR (fun m => (hs m).1.ne')
    (squeeze_zero (fun m => (hs m).1.le) (fun m => (hs m).2.le) hlim) hy
  obtain ⟨k, hk, hk0⟩ := exists_isJet_of_gradient (F := F) (J := a) (c := 0)
    isSmooth_zero (by rw [ha0]; exact Lp.coeFn_zero _ _ _)
  obtain ⟨ζ, hζ, hζ0⟩ := exists_isJet_of_gradient (F := F) (J := J) (hZ k hk.isSmooth) (by
    rw [show F.jetGradient J = P (F.jetValue a) from hJ]
    filter_upwards [coeFn_fieldMulL hZL (F.jetValue a), hk.fst_ae_eq] with x h1 h2
    exact h1.trans (congrArg (Z x) h2))
  refine ⟨k, ζ, hk.isSmooth, congrFun ((Continuous.ae_eq_iff_eq T.volume
    (continuous_iff_continuousAt.2 fun x => (hk.isSmooth.isSmoothAt x).continuousAt_norm)
      continuous_const).1 ?_), hk0, hζ.isSmooth, hζ0⟩
  obtain ⟨ψ, -, hψ⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.jetValue.continuous.tendsto a).comp ha)).exists_seq_tendsto_ae
  filter_upwards [hψ, hk.fst_ae_eq, ae_all_iff.2 fun m => (hU (φ (ψ m))).fst_ae_eq]
    with x h3 h4 h5
  have h6 : F.jetValue a x = k x := h4
  rw [h6] at h3
  refine tendsto_nhds_unique h3.norm (tendsto_const_nhds.congr fun m => ?_)
  exact ((congrArg norm (h5 m)).trans (hu1 _ x)).symm

variable {F : QuaternionBundle T} {B b : M → FormSpace}

/-- **Tangents of orbits.**  A form which keeps a connection in its orbit to first order is the
covariant derivative of a section. -/
theorem QuaternionBundle.exists_covForm_eq_of_near (hB : F.IsConnection B) (hb : F.IsConnection b)
    (h : ∀ ε > 0, ∃ s ∈ Ioo 0 ε, ∃ u ∈ F.gaugeGroup,
      ∫ x, ‖F.gaugeTransform u (B + s • b) x - B x‖ ^ 2 ∂T.volume ≤ ε * s ^ 2) :
    ∃ η, F.IsSmooth η ∧ (∀ x, (η x).re = 0) ∧ F.covForm B η = b := by
  rcases isEmpty_or_nonempty M with hM | _
  · exact ⟨0, MetricBundle.isSmooth_zero, fun x => rfl, funext fun x => hM.elim x⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨k, ζ, hk, hk1, hk0, hζ, hζ0⟩ := MetricBundle.exists_gradient_eq_of_near
    (F := F.between hB hB) (Z := fun x => LinearMap.toContinuousLinearMap
      ((mapForm 4).flip (b x) ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip))
    (fun u hu => F.isParallelPairing_mul.flip.forms.isSmooth hu hb.1) fun ε hε => by
      obtain ⟨s, hs, u, hu, hsu⟩ := h ε hε
      refine ⟨s, hs, u, hu.1, hu.2, (integral_congr_ae (ae_of_all _ fun x => ?_)).trans_le hsu⟩
      beta_reduce
      rw [norm_gaugeTransform_sub (hu.2 x), gradient_between]
      congr 2
      ext i : 1
      show F.defect B B u x i + s • (b x i * u x) = F.deriv i u x + (B x i + s • b x i) * u x -
        u x * B x i
      rw [defect_apply, add_mul, smul_mul_assoc]
      abel
  rw [gradient_between] at hk0 hζ0
  have h0 (x : M) : k x ≠ 0 := norm_ne_zero_iff.1 (by simp [hk1 x])
  have hk' (x : M) : F.IsSmoothAt k x := hk.isSmoothAt x
  have hζ' (x : M) : F.IsSmoothAt ζ x := hζ.isSmoothAt x
  have h1 : F.gaugeTransform k B = B := funext fun x => PiLp.ext fun i => sub_eq_zero.1 <| by
    rw [gaugeTransform_sub_apply (h0 x), hk0]
    exact mul_zero _
  have h2 (x : M) (i : Fin 4) : F.defect B B (fun y => ζ y * (k y)⁻¹) x i = b x i := by
    have h3 := defect_gaugeTransform_inv (A := B) (hk' x) (h0 x)
    rw [h1] at h3
    rw [defect_mul_apply (hζ' x).isDiffAt (isSmoothAt_inv (hk' x) (h0 x)).isDiffAt, h3, hζ0]
    exact (congrArg (_ + ·) (mul_zero _)).trans ((add_zero _).trans
      (mul_inv_cancel_right₀ (h0 x) (b x i)))
  have h3 : F.IsSmooth fun y => ζ y * (k y)⁻¹ := MetricBundle.isSmooth_iff.2 fun x =>
    isSmoothAt_mul (hζ' x) (isSmoothAt_inv (hk' x) (h0 x))
  refine ⟨_, F.isParallel_im.isSmooth h3, fun x => rfl, funext fun x => PiLp.ext fun i => ?_⟩
  refine (congrArg (· + ⁅B x i, (ζ x * (k x)⁻¹).im⁆)
    (F.isParallel_im.deriv (h3.isDiffAt x) i)).trans ?_
  have h4 := h2 x i
  rw [defect_apply] at h4
  generalize F.deriv i _ x = d, ζ x * (k x)⁻¹ = q at h4 ⊢
  show d.im + ⁅B x i, q.im⁆ = b x i
  ext
  · simp [Ring.lie_def, hB.2 x i, hb.2 x i]
    ring
  all_goals
    rw [← h4]
    simp [Ring.lie_def, hB.2 x i]
    ring

end FurtherProofs.InstantonKnot
