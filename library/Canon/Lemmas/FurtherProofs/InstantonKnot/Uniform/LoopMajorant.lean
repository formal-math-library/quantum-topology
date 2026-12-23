/-
Averages over families of loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Estimated

/-!
# Averages over families of loops

The averages over the loops of a family of systems whose estimates have constants in a growth class
are bounded on all Lebesgue spaces and gain integrability, with constants in this class.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.IsEstimated.exists_loopMajorant`: the averages as
  majorants.
* `FurtherProofs.InstantonKnot.LoopSystem.IsEstimated.exists_eLpNorm_six_le`,
  `FurtherProofs.InstantonKnot.LoopSystem.IsEstimated.exists_loop_average_le`: integrability.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem.IsEstimated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {Λ : Type*} {ι : Λ → Type} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)}
  {S : ∀ α, LoopSystem F (ι α)} {k : ∀ α, ι α} {b : ∀ α, Box T ((S α).loop (k α))}
  {χ : Λ → ℝ × Plane → ℝ} (hb : IsTemperedBox D b χ)
include hb

/-- The parameters of the loops through the points that are used. -/
private theorem exists_parameter : ∃ A ∈ D, ∀ α, 1 ≤ A α ∧ ∀ {K : Set Plane},
    (∀ p ∈ tsupport (χ α), p.2 ∈ K) → ∃ y : N → Plane, Measurable y ∧
      (∀ x ∈ (S α).loop (k α) '' tsupport (χ α), y x = ((b α).map.invFun x).2) ∧
        (T.volume.restrict ((S α).loop (k α) '' tsupport (χ α))).map y ≤
          (A α : ℝ≥0∞) • volume.restrict K := by
  obtain ⟨C, hC, h₁⟩ := hb.exists_volume_le
  let P : ℝ≥0 := (4 * Real.pi).toNNReal
  refine ⟨1 + C * algebraMap _ _ P, D.add_mem D.one_mem (D.mul_mem hC (D.algebraMap_mem P)),
    fun α => ⟨le_self_add, fun {K} hK => ?_⟩⟩
  obtain ⟨y, hy, hyb, hle⟩ := (b α).exists_parameter
    ((S α).contMDiff_loop (k α)).continuous (isClosed_tsupport (χ α)).measurableSet
    (hb.tsupport_subset α) (fun p hp => ⟨hb.mem_Icc α hp, hK p hp⟩) (h₁ α)
  refine ⟨y, hy, hyb, hle.trans ?_⟩
  gcongr
  refine le_trans ?_ (ENNReal.coe_le_coe.2 (le_add_self : C α * P ≤ 1 + C α * P))
  rw [ENNReal.coe_mul]
  gcongr
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [(S α).width_le]

variable [∀ α, Fintype (ι α)] [∀ α, DecidableEq (ι α)] {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ}
  (h : IsEstimated D S f k) [T2Space N]
include h

/-- **The averages over the loops** as majorants. -/
theorem exists_loopMajorant : ∃ C ∈ D, ∀ α, ∃ J : PropertyP.Majorant T.volume, J.bound ≤ C α ∧
    (∀ g x, J.toFun g x = (S α).average (b α) (χ α) g x) ∧
      ∀ g : ℝ × N → ℝ≥0∞, Measurable g →
        Measurable fun p : ℝ × N => J.toFun (fun y => g (p.1, y)) p.2 := by
  obtain ⟨C, hC, h₁⟩ := h.exists_hasLoopBound
  obtain ⟨A, hA, h₂⟩ := exists_parameter hb
  let P : ℝ≥0 := 1 + (5 * Real.pi).toNNReal
  refine ⟨A * ((fun α => (Fintype.card (ι α) : ℝ≥0)) * (algebraMap _ _ P * C)),
    D.mul_mem hA (D.mul_mem h.card_mem (D.mul_mem (D.algebraMap_mem P) hC)), fun α => ?_⟩
  have hc : 4 * Real.pi + (S α).width ≤ 5 * Real.pi := by linarith [(S α).width_le]
  obtain ⟨y, hy, hyb, hle⟩ := (h₂ α).2 (K := closedBall 0 1) fun p hp =>
    mem_closedBall_zero_iff.2 ((S α).norm_lt (hb.mem_core α hp)).le
  obtain ⟨J, hJ, hJ'⟩ := InstantonKnot.exists_loopMajorant (fun j => (h₁ α j).mono_time hc) (b α)
    ((hb.hasCompactSupport α).isCompact.image
      ((S α).contMDiff_loop (k α)).continuous).measurableSet hy hyb (h₂ α).1 hle
  refine ⟨J, hJ.trans_le ?_, hJ'⟩
  show _ ≤ A α * (Fintype.card (ι α) * (P * C α))
  gcongr
  exact max_le le_self_add ((Real.toNNReal_le_toNNReal hc).trans le_add_self)

variable (hχ : ∃ C ∈ D, ∀ α, ∀ p ∈ tsupport (χ α), 1 ≤ C α * (1 - ‖p.2‖))
include hχ

omit h [∀ α, Fintype (ι α)] [∀ α, DecidableEq (ι α)] [T2Space N] in
/-- The parameters that are used lie in discs whose distances to the unit circle are bounded
below. -/
private theorem exists_radius : ∃ B ∈ D, ∀ α, ∃ r : ℝ, 1 / 2 ≤ r ∧ 1 ≤ B α * (1 - r) ∧
    ∀ p ∈ tsupport (χ α), ‖p.2‖ ≤ r := by
  obtain ⟨C, hC, h₁⟩ := hχ
  refine ⟨C + 2, D.add_mem hC (D.natCast_mem 2), fun α => ?_⟩
  have h2 : (2 : ℝ) ≤ (C α + 2 : ℝ≥0) := by simp
  have h0 : (0 : ℝ) < (C α + 2 : ℝ≥0) := two_pos.trans_le h2
  refine ⟨1 - ((C α + 2 : ℝ≥0) : ℝ)⁻¹, ?_, ?_, fun p hp => ?_⟩
  · have := inv_anti₀ two_pos h2
    linarith
  · rw [sub_sub_cancel]
    exact (mul_inv_cancel₀ h0.ne').ge
  · rw [le_sub_comm, inv_le_iff_one_le_mul₀' h0]
    refine (h₁ α p hp).trans (mul_le_mul_of_nonneg_right (by simp) ?_)
    exact (sub_pos.2 ((S α).norm_lt (hb.mem_core α hp))).le

variable [BoundarylessManifold I N] [SigmaCompactSpace N] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (B : MetricBundle T.cylinder V)

/-- **The averages over the loops gain integrability.** -/
theorem exists_eLpNorm_six_le : ∃ C ∈ D, ∀ (α : Λ) (a : ℝ × N → V), B.IsSmooth a →
    eLpNorm (fun p : ℝ × N => (S α).average (b α) (χ α) (fun y => ‖a (p.1, y)‖ₑ) p.2) 6
        T.cylinder.volume ≤
      C α * (eLpNorm a 2 T.cylinder.volume + ∑ i, eLpNorm (B.deriv i a) 2 T.cylinder.volume) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  obtain ⟨C, hC, h₁⟩ := h.exists_hasLoopBound
  obtain ⟨A, hA, h₂⟩ := exists_parameter hb
  obtain ⟨R, hR, h₃⟩ := exists_radius hb hχ
  obtain ⟨M, hM⟩ := exists_eLpNorm_six_section_le (5 * Real.pi) B
  refine ⟨A * ((fun α => (Fintype.card (ι α) : ℝ≥0)) * (algebraMap _ _ M * (R + C) * C)),
    D.mul_mem hA (D.mul_mem h.card_mem (D.mul_mem (D.mul_mem (D.algebraMap_mem M)
      (D.add_mem hR hC)) hC)), fun α a ha => ?_⟩
  have hc : 4 * Real.pi + (S α).width ≤ 5 * Real.pi := by linarith [(S α).width_le]
  obtain ⟨r, hr0, hr, hrK⟩ := h₃ α
  obtain ⟨y, hy, hyb, hle⟩ := (h₂ α).2 (K := closedBall 0 r) fun p hp =>
    mem_closedBall_zero_iff.2 (hrK p hp)
  refine (eLpNorm_six_average_le (fun j => ((S α).contMDiff_loop j).continuous) (b α)
    ((hb.hasCompactSupport α).isCompact.image
      ((S α).contMDiff_loop (k α)).continuous).measurableSet hy hyb (h₂ α).1 hle ha
    fun j => (eLpNorm_mono_enorm fun z => ?_).trans
      (hM (h₁ α j) (one_half_pos.le.trans hr0) hr ha)).trans_eq ?_
  · exact lintegral_mono_set (Icc_subset_Icc_right hc)
  · show _ = ((A α * (Fintype.card (ι α) * (M * (R α + C α) * C α)) : ℝ≥0) : ℝ≥0∞) * _
    push_cast
    ring

/-- **The averages over the loops are bounded** by the derivatives of a section up to the second
order in the square mean. -/
theorem exists_loop_average_le : ∃ C ∈ D, ∀ (α : Λ) (a : ℝ × N → V), B.IsSmooth a →
    ∀ p : ℝ × N, (S α).average (b α) (χ α) (fun y => ‖a (p.1, y)‖ₑ) p.2 ≤
      C α * eLpNorm (B.orderSize 2 a) 2 T.cylinder.volume := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  obtain ⟨C, hC, h₁⟩ := h.exists_hasLoopBound
  obtain ⟨R, hR, h₃⟩ := exists_radius hb hχ
  obtain ⟨M, hM⟩ := exists_loop_section_le (5 * Real.pi) B
  refine ⟨(fun α => (Fintype.card (ι α) : ℝ≥0)) * (algebraMap _ _ M * (R + C) * C ^ 2),
    D.mul_mem h.card_mem (D.mul_mem (D.mul_mem (D.algebraMap_mem M) (D.add_mem hR hC))
      (D.pow_mem hC 2)), fun α a ha p => ?_⟩
  have hc : 4 * Real.pi + (S α).width ≤ 5 * Real.pi := by linarith [(S α).width_le]
  obtain ⟨r, hr0, hr, hrK⟩ := h₃ α
  refine (average_le (b α) (hb.tsupport_subset α) hrK
    (fun j y hy => (lintegral_mono_set (Icc_subset_Icc_right hc)).trans
      (hM (h₁ α j) hr0 hr ha y hy)) p).trans_eq ?_
  show _ = ((Fintype.card (ι α) * (M * (R α + C α) * C α ^ 2) : ℝ≥0) : ℝ≥0∞) * _
  push_cast
  ring

end FurtherProofs.InstantonKnot.LoopSystem.IsEstimated
