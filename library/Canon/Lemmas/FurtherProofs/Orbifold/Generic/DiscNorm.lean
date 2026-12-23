/-
The variations of transports round the loops of solid tori in the norm of `L²`.
-/
import Canon.Lemmas.Analysis.PeriodicLinearEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.CylinderTerms

/-!
# Variations over discs in the square mean

A connection on an orbifold of dimension three has transports round the loops of immersed solid tori
in a trivial part.  Their derivatives along a one-form are square integrable over the disc of the
loops, and the norm is at most a multiple of that of the one-form.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_integral_discData_le`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold TopologicalSpace MeasureTheory
open InstantonFloer.Closed (CylinderData OrientedFrame Form alongCurve)
open FarTopology.InstantonClosed (discData continuous_discData norm_curveTransport)
open FurtherProofs.InstantonKnot (Plane HasLoopBound exists_hasLoopBound)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U}

/-- Velocities in the part and in the regular part. -/
private theorem mfderiv_val_apply {q : ℝ × Plane → U} {p : ℝ × Plane}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ × Plane) (𝓡 3) q p) (v : ℝ × Plane) :
    mfderiv 𝓘(ℝ, ℝ × Plane) (𝓡 3) (fun p => (q p).1) p v =
      mfderiv 𝓘(ℝ, ℝ × Plane) (𝓡 3) q p v := by
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × Plane)) (I' := 𝓡 3) (I'' := 𝓡 3) p
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (x := q p) one_ne_zero) hq
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact DFunLike.congr_fun h v

variable [MeasurableSpace X] [BorelSpace X]

/-- One-forms on the velocities of the loops of a solid torus. -/
private theorem norm_alongCurve_le (h : F.IsPart e A₀) {q : ℝ × Plane → U} {C : ℝ≥0} {c t : ℝ}
    {y : Plane} (hq : MDifferentiableAt 𝓘(ℝ, ℝ × Plane) (𝓡 3) q (t, y))
    (hC : HasLoopBound T.onRegular (fun p => (q p).1) c C) (b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (ht : t ∈ Icc 0 c) (hy : ‖y‖ ≤ 1) :
    ‖alongCurve e (onPart U b) (fun t => q (t, y)) t‖ ≤ 3 * C * ‖b (q (t, y)).1.1‖ := by
  obtain ⟨a, ha, haC⟩ := hC.exists_mfderiv_eq (t, y) ⟨ht, mem_closedBall_zero_iff.2 hy⟩ (1, 0)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Plane) (fun t : ℝ => (t, y)) t
      (ContinuousLinearMap.inl ℝ ℝ Plane) :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)).hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => q (t, y)) t (1 : ℝ) =
      ∑ i, a i • e.toFun i (q (t, y)) := by
    simp only [h.toFun_eq]
    exact (DFunLike.congr_fun (hq.hasMFDerivAt.comp t h1).mfderiv (1 : ℝ)).trans
      ((mfderiv_val_apply hq (1, 0)).symm.trans ha)
  have h3 (i : Fin 3) : e.isFrame.coeff i (q (t, y))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => q (t, y)) t (1 : ℝ)) = a i := by
    rw [h2, map_sum]
    simp [e.isFrame.coeff_self (mem_univ _)]
  have h4 (i : Fin 3) : ‖a i • onPart U b i (q (t, y))‖ ≤ C * ‖b (q (t, y)).1.1‖ := by
    rw [norm_smul]
    exact mul_le_mul ((haC i).trans_eq (by simp)) (PiLp.norm_apply_le _ i) (norm_nonneg _) C.2
  rw [alongCurve]
  simp only [h3]
  exact (norm_sum_le_of_le _ fun i _ => h4 i).trans_eq (by simp [mul_assoc])

variable [CompactSpace X]

/-- Integrals over a solid torus. -/
private theorem integral_loop_le {q : ℝ × Plane → RegularPart (𝓡 3) X} {c : ℝ} {C : ℝ≥0}
    (hq : HasLoopBound T.onRegular q c C) {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    ∫ p, f (q p).1 ∂(volume.restrict (Icc 0 c)).prod (volume.restrict (Metric.closedBall 0 1)) ≤
      C * ∫ x, f x ∂T.volume := by
  have h1 : Continuous fun x : RegularPart (𝓡 3) X => f x.1 :=
    hf.comp isOpenEmbedding_val.continuous
  have h2 : Integrable (fun x : RegularPart (𝓡 3) X => f x.1) T.onRegular.volume :=
    (T.measurePreserving_val.integrable_comp_emb isOpenEmbedding_val.measurableEmbedding).2
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
  have h3 := integral_mono_measure hq.map_le (ae_of_all _ fun x : RegularPart (𝓡 3) X => h0 x.1)
    (h2.smul_measure ENNReal.coe_ne_top)
  rw [integral_map hq.contMDiff.continuous.aemeasurable h1.aestronglyMeasurable,
    integral_smul_measure] at h3
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact h3.trans_eq (congrArg ((C : ℝ) * ·) (T.measurePreserving_val.integral_comp
    isOpenEmbedding_val.measurableEmbedding f))

/-- **The variations over the disc** in the square mean. -/
theorem exists_integral_discData_le [T2Space X] (h : F.IsPart e A₀) (D : CylinderData U) :
    ∃ C : ℝ, ∀ a b, F.IsConnection a → F.IsConnection b → ∫ y in Metric.closedBall (0 : Plane) 1,
      ‖(discData e (A₀ + onPart U a) (onPart U b) D.q y).2‖ ^ 2 ≤ C * ∫ x, ‖b x‖ ^ 2 ∂T.volume := by
  have hd (j : Fin D.l) (p : ℝ × Plane) :=
    (D.contMDiff_q j p).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  obtain ⟨C, hC⟩ := exists_hasLoopBound T.onRegular (q := fun j p => (D.q j p.1 p.2).1)
    (fun j => contMDiff_subtype_val.comp (D.contMDiff_q j)) (fun j p hp v w hvw =>
      D.immersion_q j p.1 p.2 hp (((mfderiv_val_apply (hd j p) v).symm.trans hvw).trans
        (mfderiv_val_apply (hd j p) w))) (2 * Real.pi)
  set L := 2 * Real.pi
  set B := Metric.closedBall (0 : Plane) 1
  set K : ℝ := (3 * C) ^ 2 * L
  refine ⟨∑ _ : Fin D.l, K * C, fun a b ha hb => ?_⟩
  have hL : 0 < L := Real.two_pi_pos
  have hA := h.isConnection.add (h.isConnection_onPart ha)
  have hb' := h.isConnection_onPart hb
  have hf : Continuous fun x => ‖b x‖ ^ 2 := hb.1.continuous_norm.pow 2
  have hq (j : Fin D.l) : Continuous fun p : ℝ × Plane => (D.q j p.1 p.2).1.1 :=
    isOpenEmbedding_val.continuous.comp (continuous_subtype_val.comp (D.contMDiff_q j).continuous)
  -- one loop
  have h1 (j : Fin D.l) {y : Plane} (hy : y ∈ B) :
      ‖(discData e (A₀ + onPart U a) (onPart U b) D.q y).2 j‖ ^ 2 ≤
        K * ∫ t in Icc 0 L, ‖b (D.q j t y).1.1‖ ^ 2 := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => D.q j t y :=
      (D.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff
    have hby : Continuous fun t => ‖b (D.q j t y).1.1‖ :=
      hb.1.continuous_norm.comp ((hq j).comp (Continuous.prodMk_left y))
    have h2 : ‖(discData e (A₀ + onPart U a) (onPart U b) D.q y).2 j‖ ≤
        ∫ t in 0..L, 3 * C * ‖b (D.q j t y).1.1‖ := by
      refine (norm_neg _).trans_le ?_
      rw [norm_mul, norm_curveTransport e hc hA, one_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hL.le (ae_of_all _ fun t ht => ?_)
        ((hby.const_mul _).intervalIntegrable _ _)
      rw [norm_mul, norm_mul, norm_star, norm_curveTransport e hc hA, one_mul, mul_one]
      exact h.norm_alongCurve_le (hd j _) (hC j) b (Ioc_subset_Icc_self ht)
        (mem_closedBall_zero_iff.1 hy)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [intervalIntegral.integral_const_mul, mul_pow, mul_assoc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL.le]
    exact mul_le_mul_of_nonneg_left (PeriodicLinearEquation.sq_integral_le hby hL) (sq_nonneg _)
  -- all loops
  have h2 {y : Plane} (hy : y ∈ B) : ‖(discData e (A₀ + onPart U a) (onPart U b) D.q y).2‖ ^ 2 ≤
      ∑ j, K * ∫ t in Icc 0 L, ‖b (D.q j t y).1.1‖ ^ 2 := by
    have h3 (j : Fin D.l) := (sq_nonneg _).trans (h1 j hy)
    refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun j _ => h3 j)).1
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
        Real.le_sqrt_of_sq_le ((h1 j hy).trans ?_))
    exact Finset.single_le_sum (f := fun j => K * ∫ t in Icc 0 L, ‖b (D.q j t y).1.1‖ ^ 2)
      (fun j _ => h3 j) (Finset.mem_univ j)
  have h3 (j : Fin D.l) : Integrable (fun p : ℝ × Plane => ‖b (D.q j p.1 p.2).1.1‖ ^ 2)
      ((volume.restrict (Icc 0 L)).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hf.comp (hq j)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 1))
  -- the solid tori
  refine (setIntegral_mono_on ?_ ?_ Metric.isClosed_closedBall.measurableSet fun y => h2).trans ?_
  · exact ((continuous_discData e D hA hb').snd.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  · exact integrable_finsetSum _ fun j _ => (h3 j).integral_prod_right.const_mul K
  · rw [integral_finsetSum _ fun j _ => (h3 j).integral_prod_right.const_mul K, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_const_mul, mul_assoc K, ← integral_prod_symm _ (h3 j)]
    exact mul_le_mul_of_nonneg_left (integral_loop_le (hC j) hf fun x => sq_nonneg _)
      (by positivity)

end FurtherProofs.Orbifold.QuaternionBundle.IsPart
