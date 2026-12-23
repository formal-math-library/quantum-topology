/-
Smooth approximations of connections of Sobolev class and the limits of their gradients.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.CylinderGradient
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SobolevJets
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupBound
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.BoundedLimit

/-!
# Smooth approximations of connections of Sobolev class

On a closed framed three-manifold a connection of class `L²_m`, `3 ≤ m`, of the trivial bundle is a
uniform limit of smooth ones with bounded Sobolev norms.  If the gradients of a holonomy
perturbation at such connections converge uniformly, then the limit is of class `L²_m`.

* `FurtherTheory.EmptyLink.exists_smooth_approximation`: the approximation.
* `FurtherTheory.EmptyLink.memFrameL2Sobolev_of_tendsto_gradient`: limits of gradients.
-/

open Set MeasureTheory Manifold InstantonFloer Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ B : Form M} {k m : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] in
/-- Uniform Cauchy sequences of continuous functions converge uniformly. -/
theorem exists_tendstoUniformly_of_cauchy {w : ℕ → M → ℍ[ℝ]} (hw : ∀ n, Continuous (w n))
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ n' ≥ N, ∀ x, ‖w n x - w n' x‖ ≤ ε) :
    ∃ b, Continuous b ∧ TendstoUniformly w b atTop := by
  have hc : CauchySeq fun n => (⟨w n, hw n⟩ : C(M, ℍ[ℝ])) := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn n' hn' => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    exact (ContinuousMap.dist_le (half_pos hε).le).2 fun x =>
      (dist_eq_norm _ _).trans_le (hN n hn n' hn' x)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b, b.continuous, ContinuousMap.tendsto_iff_tendstoUniformly.1 hb⟩

/-- On a finite measure space uniform convergence implies convergence in square mean. -/
theorem tendsto_eLpNorm_of_tendstoUniformly {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] {v : ℕ → X → F} {W : X → F}
    (h : TendstoUniformly v W atTop) : Tendsto (fun n => eLpNorm (v n - W) 2 μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h1 : Tendsto (fun δ : ℝ => μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))) (.inr (ENNReal.rpow_ne_top_of_nonneg
        (by positivity) (measure_ne_top μ univ)))
  obtain ⟨δ, hδ, hδ0⟩ := ((h1.eventually_le_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [Metric.tendstoUniformly_iff.1 h δ hδ0] with n hn
  refine (eLpNorm_le_of_ae_bound (ae_of_all _ fun x => ?_)).trans hδ
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hn x).le

open FurtherProofs.PropertyP (IsApproximation)
open FurtherProofs.MonopoleKnot (sobolevSize)

omit [T2Space M] [CompactSpace M] in
/-- The differences of an approximation are small in the Sobolev norm. -/
theorem tendsto_sobolevSize_sub (j : ℕ) {w : ℕ → M → ℍ[ℝ]}
    (hw : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w n))
    (h : ∀ l : List (Fin 3), l.length ≤ j → ∃ g : M → ℍ[ℝ], MemLp g 2 (frameVolume e.toFun) ∧
      Tendsto (fun n => eLpNorm (l.foldr (frameDeriv e.toFun) (w n) - g) 2 (frameVolume e.toFun))
        atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => sobolevSize e.toFun univ j (w p.1 - w p.2)) (atTop ×ˢ atTop)
      (𝓝 0) := by
  induction j generalizing w with
  | zero =>
    obtain ⟨g, hg, hlim⟩ := h [] le_rfl
    have h1 := (hlim.comp tendsto_fst).add (hlim.comp tendsto_snd)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun p => ?_
    have hm : ∀ n, AEStronglyMeasurable (w n - g) (frameVolume e.toFun) := fun n =>
      (hw n).continuous.aestronglyMeasurable.sub hg.1
    simp only [FurtherProofs.MonopoleKnot.sobolevSize_zero, Measure.restrict_univ]
    rw [← sub_sub_sub_cancel_right (w p.1) (w p.2) g]
    exact eLpNorm_sub_le (hm _) (hm _) one_le_two
  | succ j ih =>
    have hd : ∀ i n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e.toFun i (w n)) := fun i n =>
      e.contMDiff_deriv i (hw n)
    have h1 := (ih hw fun l hl => h l (hl.trans (Nat.le_succ j))).add (tendsto_finsetSum
      Finset.univ fun i _ => ih (hd i) fun l hl => by simpa using h (l ++ [i]) (by simpa using hl))
    rw [Finset.sum_const_zero, add_zero] at h1
    refine h1.congr fun p => ?_
    rw [FurtherProofs.MonopoleKnot.sobolevSize_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have h2 := FarTopology.InstantonClosed.frameDeriv_add' (e := e.toFun) i
      ((hw p.1).sub (hw p.2)) (hw p.2)
    exact sub_eq_of_eq_add (h2 ▸ congrArg _ (sub_add_cancel _ _).symm)

open FarTopology.InstantonClosed (meanNorm sobolevNorm_two_sq)

/-- **Connections of class `L²_m` are approximated by smooth ones**, uniformly and with bounded
Sobolev norms. -/
theorem exists_smooth_approximation (hm : 3 ≤ m)
    (hre : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0)
    (hB : ∀ a, MemFrameL2Sobolev e.isFrame m (B a)) :
    ∃ (b : Form M) (A : ℕ → Form M), (∀ a, Continuous (b a)) ∧ (∀ a x, (b a x).re = 0) ∧
      (∀ a, B a =ᵐ[frameVolume e.toFun] b a) ∧ (∀ n, IsConnection (A n)) ∧
      (∀ a, TendstoUniformly (fun n => A n a) (b a) atTop) ∧
      ∃ C : ℝ, ∀ n, sobolevNorm e m 2 (A n) ≤ C := by
  obtain ⟨L, hL0, hL1, -⟩ := exists_clm_im
  choose w hw using fun a => FurtherProofs.PropertyP.exists_isApproximation
    (isCompact_univ (X := M)) (hB a) (by simp)
  set A : ℕ → Form M := fun n a x => L (w a n x)
  have hA : ∀ n, IsConnection (A n) := fun n a =>
    ⟨L.contMDiff.comp ((hw a).contMDiff n), fun x => hL0 _⟩
  have hAB : ∀ a, IsApproximation e.toFun m (fun x => L (B a x)) fun n => A n a := fun a =>
    (hw a).clm_comp e.isFrame L
  obtain ⟨C, hC⟩ := FurtherProofs.MonopoleKnot.exists_enorm_le_sobolevSize (V := ℍ[ℝ]) e.isFrame
    (isCompact_univ (X := M)) (L := univ) (by simp)
  rw [finrank_euclideanSpace_fin] at hC
  have hlim : ∀ a, ∃ b, Continuous b ∧ TendstoUniformly (fun n => A n a) b atTop := fun a => by
    refine exists_tendstoUniformly_of_cauchy (fun n => (hA n a).1.continuous) fun ε hε => ?_
    have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tendsto_sobolevSize_sub (e := e) 3
      (fun n => (hA n a).1) fun l hl => (hAB a).exists_tendsto l (hl.trans hm)) (.inr (by simp))
    rw [mul_zero, prod_atTop_atTop_eq] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_const (ENNReal.ofReal_pos.2 hε))
    refine ⟨max N.1 N.2, fun n hn n' hn' x => ?_⟩
    have h1 := (hC _ ((hA n a).1.sub (hA n' a).1) x (mem_univ x)).trans
      (hN (n, n') ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn'⟩)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h1
  choose b hb hAb using hlim
  refine ⟨b, A, hb, fun a x => ?_, fun a => ?_, hA, hAb, ?_⟩
  · refine tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp ((hAb a).tendsto_at x)) ?_
    exact tendsto_const_nhds.congr fun n => ((hA n a).2 x).symm
  · obtain ⟨φ, hφm, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun n => (hA n a).1.continuous.aestronglyMeasurable)
      (L.continuous.comp_aestronglyMeasurable (hB a).memLp.1) (hAB a).tendsto).exists_seq_tendsto_ae
    filter_upwards [hφ, hre a] with x hx hrx
    rw [hL1 _ hrx] at hx
    exact tendsto_nhds_unique hx (((hAb a).tendsto_at x).comp hφm.tendsto_atTop)
  · have hR : ∀ a (l : List (Fin 3)), ∃ R : ℝ, l.length ≤ m → ∀ n,
        meanNorm e.toFun (e.iteratedDeriv l (A n a)) ≤ R := fun a l => by
      by_cases hl : l.length ≤ m
      · obtain ⟨R, hR⟩ := (hAB a).exists_eLpNorm_le e.isFrame hl
        exact ⟨R, fun _ n => ENNReal.toReal_le_coe_of_le_coe (hR n)⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose R hR using hR
    refine ⟨√(∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a, R a (List.ofFn w) ^ 2),
      fun n => Real.le_sqrt_of_sq_le ?_⟩
    rw [sobolevNorm_two_sq (hA n)]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ ENNReal.toReal_nonneg (hR a _ ?_ n) 2
    simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)

variable {P : PerturbationFamily e} {π : P.Element}

omit [CompactSpace M] in
/-- Limits of the gradients at connections of bounded Sobolev norm are of Sobolev class. -/
theorem memFrameL2Sobolev_of_tendsto_gradient (hm : 2 ≤ m) {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n)) {C : ℝ} (hC : ∀ n, sobolevNorm e m 2 (A n) ≤ C) {a : Fin 3}
    {W : M → ℍ[ℝ]} (hWc : Continuous W)
    (hW : TendstoUniformly (fun n => P.gradient π (A n) a) W atTop) :
    MemFrameL2Sobolev e.isFrame m W := by
  have := P.compactSpace
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hs : ∀ n i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => π.1 i • P.grad i (A n) a x := fun n i =>
    ((P.isGradient i _ (hA n)).1.smul (π.1 i) a).1
  obtain ⟨K, hK⟩ := P.exists_sobolevNorm_smul_grad_le m 2 le_rfl (by omega)
  simp only [Nat.cast_ofNat] at hK
  obtain ⟨K', hK'0, hK'⟩ := P.exists_norm_grad_le
  refine FurtherProofs.PropertyP.memFrameL2Sobolev_of_tendsto e.isFrame m
    (v := fun n x => ∑ i ∈ Finset.range n, π.1 i • P.grad i (A n) a x)
    (fun n => contMDiff_finsetSum fun i _ => hs n i) (fun w hw => ?_) hWc.aestronglyMeasurable ?_
  · set D : ℝ := |K| * (1 + |C|) ^ m
    have hi : ∀ n i, eLpNorm (w.foldr (frameDeriv e.toFun) fun x => π.1 i • P.grad i (A n) a x) 2
        (frameVolume e.toFun) ≤ ENNReal.ofReal (D * (P.weight i * |π.1 i|)) := fun n i => by
      have h0 : 0 ≤ P.weight i * |π.1 i| := mul_nonneg (P.weight_pos i).le (abs_nonneg _)
      have h1 := FarTopology.InstantonClosed.meanNorm_iteratedDeriv_le_sobolevNorm (e := e)
        ((P.isGradient i _ (hA n)).1.smul (π.1 i)) hw a
      have h2 := FarTopology.InstantonClosed.sobolevNorm_two_nonneg (e := e) m (A n)
      refine (ENNReal.le_ofReal_iff_toReal_le (FurtherProofs.PropertyP.memLp_foldr_frameDeriv
        e.isFrame w (hs n i) (.of_compactSpace _)).eLpNorm_ne_top (by positivity)).2 (h1.trans
          ((hK i (π.1 i) _ (hA n)).trans ?_))
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) (pow_le_pow_left₀
        (by positivity) (by linarith [hC n, le_abs_self C]) m) (by positivity) (abs_nonneg K)) h0
    refine ⟨(D * P.norm π).toNNReal, fun n => ?_⟩
    rw [show w.foldr (frameDeriv e.toFun)
      (fun x => ∑ i ∈ Finset.range n, π.1 i • P.grad i (A n) a x) = ∑ i ∈ Finset.range n,
        w.foldr (frameDeriv e.toFun) fun x => π.1 i • P.grad i (A n) a x from funext fun x => by
          rw [foldr_frameDeriv_sum e.isFrame _ fun i _ => hs n i, Finset.sum_apply]]
    refine (eLpNorm_sum_le (fun i _ => (contMDiff_foldr_frameDeriv e.isFrame (hs n i)
      w).continuous.aestronglyMeasurable) one_le_two).trans ((Finset.sum_le_sum fun i _ =>
        hi n i).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := P.weight_pos i; positivity,
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (π.summable.sum_le_tsum _ fun i _ =>
      by have := P.weight_pos i; positivity) (by positivity))
  · have h1 : TendstoUniformly (fun N (p : ℕ × M) => ∑ i ∈ Finset.range N,
        π.1 i • P.grad i (A p.1) a p.2) (fun p => P.gradient π (A p.1) a p.2) atTop :=
      tendstoUniformly_tsum_nat (π.summable.mul_left K') fun i p => by
        rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK' i _ (hA p.1) a p.2) (abs_nonneg _)
    refine tendsto_eLpNorm_of_tendstoUniformly (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
    filter_upwards [Metric.tendstoUniformly_iff.1 h1 _ (half_pos hε),
      Metric.tendstoUniformly_iff.1 hW _ (half_pos hε)] with n h2 h3 x
    linarith [dist_triangle (W x) (P.gradient π (A n) a x)
      (∑ i ∈ Finset.range n, π.1 i • P.grad i (A n) a x), h2 (n, x), h3 x]

end FurtherTheory.EmptyLink
