/-
The perturbed critical classes of the trivial bundle are the perturbed critical set of the empty
link.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.ConnectionApproximation

/-!
# The perturbed critical set of the empty link

On a closed framed three-manifold let a holonomy perturbation of the singular connections for the
empty link and one of the trivial bundle have the same gradient at smooth connections.  Then the
gradient of the former is equivariant and preserves the Sobolev classes, so that its critical points
are gauge equivalent to smooth ones, and the perturbed critical sets agree.

* `FurtherTheory.EmptyLink.formalGradient_gauge`: equivariance.
* `FurtherTheory.EmptyLink.memFrameL2Sobolev_formalGradient`: the Sobolev classes.
* `FurtherTheory.EmptyLink.exists_equiv_perturbedCriticalSet`: the bijection.
-/

open Set MeasureTheory Manifold InstantonFloer Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ B c : Form M} {k m : ℕ}
  (d : HolonomyPerturbationData e.isFrame B₀ k) (ρ : d.PerturbationSpace)

omit [T2Space M] [CompactSpace M] in
/-- The weighted coefficients of a perturbation are summable. -/
theorem summable_weight : Summable fun i => d.weight i * |ρ i| := by
  have h : Memℓp (d.weighting ⇑ρ) 1 := ρ.2
  refine ((memℓp_gen_iff (by simp)).1 h).congr fun i => ?_
  simp [HolonomyPerturbationData.weighting, abs_of_pos (d.weight_pos i)]

omit [T2Space M] in
/-- The gradients of the cylinder functions are bounded by the weights. -/
theorem exists_norm_gradient_le : ∃ K, 0 ≤ K ∧ ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k,
    ∀ a x, ‖d.gradient i B a x‖ ≤ K * d.weight i := by
  obtain ⟨K, hK⟩ := d.derivative_bound 0
  refine ⟨|K|, abs_nonneg K, fun i B hB a x => ?_⟩
  have h := (hK i B hB 0 (fun j => ⟨contMDiff_const, HasCompactSupport.of_compactSpace _,
    fun x => rfl⟩) (by simp)).2 a x
  rw [iteratedDeriv_zero, smul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (d.weight_pos i).le)

omit [T2Space M] in
/-- The series of the formal gradient converges. -/
theorem summable_smul_gradient (hB : B ∈ singularConnections e.isFrame B₀ k) (a : Fin 3) (x : M) :
    Summable fun i => ρ i • d.gradient i B a x := by
  obtain ⟨K, -, hK⟩ := exists_norm_gradient_le d
  refine .of_norm_bounded ((summable_weight d ρ).mul_left K) fun i => ?_
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK i B hB a x) (abs_nonneg _)

/-- The formal gradient is square integrable. -/
theorem memLp_formalGradient (hB₀ : IsConnection B₀) (hB : B ∈ singularConnections e.isFrame B₀ k)
    (a : Fin 3) : MemLp (d.formalGradient ρ B a) 2 (frameVolume e.toFun) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, -, hK⟩ := exists_norm_gradient_le d
  refine .of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => ∑ i ∈ Finset.range n, ρ i • d.gradient i B a x) (fun n =>
      Finset.aestronglyMeasurable_fun_sum _ fun i _ => (((memCovariantL2Sobolev_iff
        (fun a => (hB₀ a).1) k).1 (d.gradient_mem i B hB) fun _ => a).memLp.1.const_smul (ρ i)))
    (ae_of_all _ fun x => (summable_smul_gradient d ρ hB a x).hasSum.tendsto_sum_nat))
    (∑' i, K * (d.weight i * |ρ i|)) (ae_of_all _ fun x => ?_)
  refine tsum_of_norm_bounded ((summable_weight d ρ).mul_left K).hasSum fun i => ?_
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK i B hB a x) (abs_nonneg _)

omit [T2Space M] [CompactSpace M] in
/-- The formal gradient is imaginary. -/
theorem re_formalGradient (B : Form M) (a : Fin 3) (x : M) :
    (d.formalGradient ρ B a x).re = 0 := by
  rw [← Quaternion.star_eq_neg]
  show star (∑' i, ρ i • d.gradient i B a x) = -∑' i, ρ i • d.gradient i B a x
  rw [tsum_star, ← tsum_neg]
  exact tsum_congr fun i => by simp [Quaternion.star_eq_neg.2 (d.gradient_re i B a x)]

omit [T2Space M] in
/-- The pairings with the gradients of the cylinder functions are bounded. -/
theorem exists_abs_sum_inner_le (hc : IsConnection c) : ∃ K, ∀ i,
    ∀ B ∈ singularConnections e.isFrame B₀ k, ∀ x,
      |ρ i * ∑ a, ⟪d.gradient i B a x, c a x⟫| ≤ K * (d.weight i * |ρ i|) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_le d
  choose R hR using fun a => isCompact_univ.exists_bound_of_continuousOn
    (hc a).1.continuous.continuousOn
  refine ⟨K * ∑ a, |R a|, fun i B hB x => ?_⟩
  have h1 : |∑ a, ⟪d.gradient i B a x, c a x⟫| ≤ ∑ a, K * d.weight i * |R a| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hK i B hB a x)
        ((hR a x (mem_univ x)).trans (le_abs_self _)) (norm_nonneg _)
        (mul_nonneg hK0 (d.weight_pos i).le)))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

/-- The pairing with the formal gradient is a series. -/
theorem formPairing_formalGradient (hB₀ : IsConnection B₀)
    (hB : B ∈ singularConnections e.isFrame B₀ k) (hc : IsConnection c) :
    formPairing e.toFun (d.formalGradient ρ B) c =
      ∑' i, ρ i * formPairing e.toFun (d.gradient i B) c := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK⟩ := exists_abs_sum_inner_le d ρ hc
  have hi : ∀ i, Integrable (fun x => ρ i * ∑ a, ⟪d.gradient i B a x, c a x⟫)
      (frameVolume e.toFun) := fun i =>
    .of_bound ((Finset.aestronglyMeasurable_fun_sum _ fun a _ => (((memCovariantL2Sobolev_iff
      (fun a => (hB₀ a).1) k).1 (d.gradient_mem i B hB) fun _ => a).memLp.1.inner
        (hc a).1.continuous.aestronglyMeasurable)).const_mul _) _ (ae_of_all _ (hK i B hB))
  have h := integral_tsum_of_summable_integral_norm (μ := frameVolume e.toFun) hi
    (.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) (fun i =>
      (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
        (norm_norm _).trans_le (hK i B hB x))))
      (((summable_weight d ρ).mul_left K).mul_right ((frameVolume e.toFun).real univ)))
  simp only [formPairing_eq fun a => (hc a).2, mul_left_comm (ρ _) (8 : ℝ), tsum_mul_left]
  simp only [integral_const_mul] at h
  rw [h]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))
  have h1 : HasSum (fun i => ∑ a, ⟪ρ i • d.gradient i B a x, c a x⟫)
      (∑ a, ⟪d.formalGradient ρ B a x, c a x⟫) := hasSum_sum fun a _ => by
    simpa only [real_inner_comm, innerSL_apply_apply, HolonomyPerturbationData.formalGradient,
      combination] using (innerSL ℝ (c a x)).hasSum (summable_smul_gradient d ρ hB a x).hasSum
  simp only [real_inner_smul_left, ← Finset.mul_sum] at h1
  exact h1.tsum_eq.symm

/-- **The formal gradient is continuous** for uniform convergence of the connections and weak
convergence of the gradients. -/
theorem tendsto_formPairing_formalGradient {b : Form M} (hB₀ : IsConnection B₀)
    (hB : B ∈ singularConnections e.isFrame B₀ k) (hb : ∀ a, Continuous (b a))
    (hbre : ∀ a x, (b a x).re = 0) (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a) {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n)) (hAb : ∀ a, TendstoUniformly (fun n => A n a) (b a) atTop)
    (hc : IsConnection c) :
    Tendsto (fun n => formPairing e.toFun (d.formalGradient ρ (A n)) c) atTop
      (𝓝 (formPairing e.toFun (d.formalGradient ρ B) c)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK⟩ := exists_abs_sum_inner_le d ρ hc
  have hAm : ∀ n, A n ∈ singularConnections e.isFrame B₀ k := fun n =>
    mem_singularConnections hB₀ (hA n)
  rw [formPairing_formalGradient d ρ hB₀ hB hc]
  simp only [formPairing_formalGradient d ρ hB₀ (hAm _) hc]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i =>
    8 * (K * (d.weight i * |ρ i|) * (frameVolume e.toFun).real univ))
    ((((summable_weight d ρ).mul_left K).mul_right _).mul_left 8) (fun i =>
      (tendsto_formPairing_gradient d hB₀ hB hb hbre hBb hA hAb i hc).const_mul (ρ i))
    (.of_forall fun n i => ?_)
  rw [formPairing_eq fun a => (hc a).2, mul_left_comm, ← integral_const_mul, norm_mul,
    Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => hK i _ (hAm n) x)) (by norm_num)

/-- **The formal gradient is equivariant** under gauge transformations of class `L²_{k+1}`. -/
theorem formalGradient_gauge (hk : 3 ≤ k) (hB₀ : IsConnection B₀) {B' D : Form M} {g : M → ℍ[ℝ]}
    (hre : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0)
    (hB : ∀ a, MemFrameL2Sobolev e.isFrame k (B a)) (hg1 : ∀ᵐ x ∂frameVolume e.toFun, ‖g x‖ = 1)
    (hgD : ∀ a, IsWeakFrameDeriv e.isFrame a g (D a))
    (hD : ∀ a, MemFrameL2Sobolev e.isFrame k (D a))
    (hB' : ∀ a, B' a =ᵐ[frameVolume e.toFun] fun x => (g x)⁻¹ * B a x * g x + (g x)⁻¹ * D a x)
    (a : Fin 3) : d.formalGradient ρ B' a =ᵐ[frameVolume e.toFun]
      fun x => (g x)⁻¹ * d.formalGradient ρ B a x * g x := by
  filter_upwards [ae_all_iff.2 fun i => gradient_gauge d hk hB₀ i hre hB hg1 hgD hD hB' a] with x hx
  show ∑' i, ρ i • d.gradient i B' a x = (g x)⁻¹ * (∑' i, ρ i • d.gradient i B a x) * g x
  rw [← tsum_mul_left, ← tsum_mul_right]
  exact tsum_congr fun i => by rw [hx, mul_smul_comm, smul_mul_assoc]

variable {P : PerturbationFamily e} {π : P.Element} {d ρ}

/-- **The formal gradient preserves the Sobolev classes** if it is the gradient of a holonomy
perturbation of the trivial bundle at smooth connections. -/
theorem memFrameL2Sobolev_formalGradient (hB₀ : IsConnection B₀) (hm : 3 ≤ m) (hk : k ≤ m)
    (h : ∀ A : Form M, IsConnection A → ∀ a,
      d.formalGradient ρ A a =ᵐ[frameVolume e.toFun] P.gradient π A a)
    (hre : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0)
    (hB : ∀ a, MemFrameL2Sobolev e.isFrame m (B a)) (a : Fin 3) :
    MemFrameL2Sobolev e.isFrame m (d.formalGradient ρ B a) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨b, A, hb, hbre, hBb, hA, hAb, C, hC⟩ := exists_smooth_approximation hm hre hB
  have hP : ∀ n, IsConnection (P.gradient π (A n)) := fun n => P.isConnection_gradient π (hA n)
  obtain ⟨K, hK0, hK⟩ := FarTopology.InstantonClosed.exists_norm_gradient_sub_le_sup P
  have hW : ∀ a, ∃ W, Continuous W ∧ TendstoUniformly (fun n => P.gradient π (A n) a) W atTop := by
    intro a
    refine exists_tendstoUniformly_of_cauchy (fun n => (hP n a).1.continuous) fun ε hε => ?_
    have hπ : 0 ≤ K * P.norm π := mul_nonneg hK0 (tsum_nonneg fun i =>
      mul_nonneg (P.weight_pos i).le (abs_nonneg _))
    set R := ε / (K * P.norm π + 1) with hR
    have hR0 : 0 < R := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun a =>
      Metric.tendstoUniformly_iff.1 (hAb a) _ (half_pos hR0))
    refine ⟨N, fun n hn n' hn' x => ?_⟩
    have h1 := hK π (A n') (A n - A n') R (hA n') (fun a => ⟨(hA n a).1.sub (hA n' a).1, fun x => by
      simp [(hA n a).2, (hA n' a).2]⟩) hR0 (fun a x => by
      rw [Pi.sub_apply, Pi.sub_apply, ← dist_eq_norm]
      linarith [dist_triangle_left (A n a x) (A n' a x) (b a x), hN n hn a x, hN n' hn' a x]) a x
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    rw [hR, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  choose W hWc hWu using hW
  have hWre : ∀ a x, (W a x).re = 0 := fun a x => tendsto_nhds_unique
    ((Quaternion.continuous_re.tendsto _).comp ((hWu a).tendsto_at x))
    (tendsto_const_nhds.congr fun n => ((hP n a).2 x).symm)
  have hBm := mem_singularConnections_of_memFrameL2Sobolev (k := k) hB₀ hre fun a =>
    memFrameL2Sobolev_mono hk (hB a)
  refine (memFrameL2Sobolev_of_tendsto_gradient (by omega) hA hC (hWc a) (hWu a)).congr_ae ?_
  refine ae_eq_of_formPairing_eq (fun a => ?_) (memLp_formalGradient d ρ hB₀ hBm)
    (fun a => ae_of_all _ (hWre a)) (fun a => ae_of_all _ (re_formalGradient d ρ B a))
    (fun c hc => tendsto_nhds_unique ?_
      (tendsto_formPairing_formalGradient d ρ hB₀ hBm hb hbre hBb hA hAb hc)) a
  · exact (hWc a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hcomm : ∀ {V : Form M}, (∀ a x, (V a x).re = 0) →
        formPairing e.toFun V c = formPairing e.toFun c V := fun hV => by
      rw [formPairing_eq fun a => (hc a).2, formPairing_eq hV]
      simp only [real_inner_comm]
    rw [hcomm hWre]
    refine (tendsto_formPairing (fun a => (hc a).1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun n a => (hP n a).1.continuous)
      (fun n a => (hP n a).2) hWc hWre hWu).congr fun n => ?_
    rw [← hcomm fun a => (hP n a).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun a => h _ (hA n) a] with x hx
    simp only [hx]

/-- **The perturbed critical classes of the trivial bundle** are the perturbed critical set of the
empty link, the class of `A` being the one that contains `A`. -/
theorem exists_equiv_perturbedCriticalSet (hk : 4 ≤ k) (hB₀ : IsConnection B₀)
    (h : ∀ A : Form M, IsConnection A → ∀ a,
      d.formalGradient ρ A a =ᵐ[frameVolume e.toFun] P.gradient π A a) :
    ∃ φ : CriticalClass P π ≃ perturbedCriticalSet d ρ,
      ∀ A : {A : Form M // A ∈ criticalSet P π}, A.1 ∈ (φ (.mk A)).1 := by
  obtain ⟨φ, hφ⟩ := exists_equiv_smooth_classes hB₀ h
  refine ⟨φ.trans (Equiv.subtypeEquivRight fun c => and_iff_left_of_imp ?_), hφ⟩
  rintro ⟨B, ⟨hB, h0⟩, rfl⟩
  obtain ⟨A, hA, hBA, hA0⟩ := exists_smooth_of_hasVanishingGradient hk hB₀
    (fun m hm B hre hB => memFrameL2Sobolev_formalGradient hB₀ (by omega) hm h hre hB)
    (fun B B' g D hre hB hg hgD hD hB' =>
      formalGradient_gauge d ρ (by omega) hB₀ hre hB hg hgD hD hB') hB h0
  exact ⟨A, ⟨⟨mem_singularConnections hB₀ hA, hA0⟩, hBA⟩, hA⟩

end FurtherTheory.EmptyLink
