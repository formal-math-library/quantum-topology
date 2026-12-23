/-
Tame holonomy perturbations as functions of slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Growth
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceCoefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.TemperedTerm
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderTerm
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.LoopSystem
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Tempered

/-!
# Tame perturbations as functions of slice terms

A tame holonomy perturbation of singular connections is a convergent sum of infinitely many cylinder
functions.  It is the function of one smooth slice term over the three-sphere as an orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_sliceTerms_of_isTameSpace`: the cylinder functions.
* `FurtherProofs.Orbifold.IsSphere.exists_sliceTerm_of_isTame`: the sum.
-/

open scoped Manifold ContDiff Quaternion NNReal
open SingularInstanton Set MeasureTheory Metric
open FurtherProofs.InstantonKnot (Plane growthBelow LoopSystem)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]}
  {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]} {f : Form → ℝ} {Φ : ℕ → Form → ℝ} {C : ℕ → ℝ}

/-- The weights of tame perturbations are bounded below, and grow faster than the index. -/
theorem weights_of_isTameSpace (hΦ : IsTameSpace V G A₀ Φ C) :
    (∃ c > 0, ∀ i, c ≤ C i) ∧
      (fun i : ℕ => (i : ℝ≥0)) ∈ growthBelow fun i => (C i).toNNReal := by
  obtain ⟨hC, l, q, g, μ, -, hs⟩ := hΦ
  obtain ⟨s, hs1, hs2⟩ := hs 0
  have h0 (i) : 0 ≤ s i := (l i).cast_nonneg.trans (hs1 i).1
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨K, hK⟩ := hs2 0
    have h1 (i) : 1 ≤ K * C i := by simpa using hK i
    have hK0 : 0 < K := pos_of_mul_pos_left (one_pos.trans_le (h1 0)) (hC 0).le
    exact ⟨K⁻¹, inv_pos.2 hK0, fun i => (inv_le_iff_one_le_mul₀' hK0).2 (h1 i)⟩
  · obtain ⟨K, hK⟩ := hs2 n
    refine ⟨K.toNNReal, fun i => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (hC i).le]
    have h1 : (i : ℝ) ^ n ≤ K * C i :=
      (pow_le_pow_left₀ i.cast_nonneg (le_add_of_nonneg_right (h0 i)) n).trans (hK i)
    nlinarith [hC i, Real.le_coe_toNNReal K, K.toNNReal.2]

/-- The cylinder functions of a **Banach space of tame perturbations** are functions of slice terms,
and the weights grow faster than all powers of the constants of the terms. -/
theorem exists_sliceTerms_of_isTameSpace (h : IsSphere V G A₀ R F r)
    (hr : ∀ y : Cover I X, r (proj y) ∈ V → y ∈ regular) (hΦ : IsTameSpace V G A₀ Φ C) :
    ∃ P : ℕ → SliceTerm F, (∀ i, (P i).IsSmoothTerm) ∧
      (∀ i, ∀ B ∈ configurationSpace V G A₀, (P i).function (toForm V R r F (B - A₀)) = Φ i B) ∧
        ∀ m, ∃ d ∈ growthBelow fun i => (C i).toNNReal, ∀ i, (P i).IsBound m (d i) := by
  obtain ⟨hC, l, q, g, μ, hq, hs⟩ := hΦ
  choose s hs1 hs2 using hs
  have hR := h.isReading_onRegular
  -- the sizes are positive
  have hpos (m i) : 0 < s m i := by
    by_contra h1
    have h2 (y) : μ i y = 0 := by
      have h3 := (hs1 m i).density 0 (Nat.zero_le m) y (mem_univ y)
      rw [norm_iteratedFDeriv_zero] at h3
      exact norm_le_zero_iff.1 (h3.trans (not_lt.1 h1))
    have h3 : ∫ y, μ i y = 1 := (hq i).1.2.2.2.2.2.2.2.2.2
    simp [h2] at h3
  -- the growth class of the weights
  set D := growthBelow fun i => (C i).toNNReal
  have hD (m : ℕ) {d : ℕ → ℝ≥0} (hd : ∀ i, (d i : ℝ) ≤ i + s m i) : d ∈ D := fun n => by
    obtain ⟨K, hK⟩ := hs2 m n
    refine ⟨K.toNNReal, fun i => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (hC i).le]
    have h1 : (d i : ℝ) ^ n ≤ K * C i := (pow_le_pow_left₀ (d i).2 (hd i) n).trans (hK i)
    have h2 := Real.le_coe_toNNReal K
    nlinarith [hC i, K.toNNReal.2]
  set t : ℕ → ℕ → ℝ≥0 := fun m i => (s m i).toNNReal + 1
  have hst (m i) : s m i ≤ t m i := by
    show s m i ≤ ((s m i).toNNReal : ℝ) + 1
    rw [Real.coe_toNNReal _ (hpos m i).le]
    linarith
  have ht (m) : t m ∈ D := D.add_mem (hD m fun i => by
    rw [Real.coe_toNNReal _ (hpos m i).le]
    linarith [i.cast_nonneg (α := ℝ)]) D.one_mem
  have ht1 (m i) : 1 ≤ t m i := le_add_self
  have ht0 (i) : 0 < ((t 0 i : ℝ≥0) : ℝ) := one_pos.trans_le (ht1 0 i)
  -- the systems of loops
  have h1 (i) := (hs1 0 i).mono (hpos 0 i) (hst 0 i)
  have hr0 (i) : 0 < ((t 0 i : ℝ≥0) : ℝ)⁻¹ := inv_pos.2 (ht0 i)
  have hr1 (i) : ((t 0 i : ℝ≥0) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ht1 0 i)
  have hS (i) := hR.exists_isStandard (fun x _ y _ hxy => Subtype.ext (h.injective hxy))
    (fun x hx => by
      obtain ⟨y, rfl⟩ := h.subset_range hx
      exact ⟨⟨y, hr _ (by rwa [proj_lift])⟩, rfl⟩) h.smoothOn (fun a x hx => h.re_eq_zero a hx)
    (hq i).1.1 (hq i).1.2.1 (hq i).1.2.2.1 (hr0 i) (hr1 i) fun j k τ y => (h1 i).curve_eq j k τ y
  choose S hS1 hS2 using hS
  have hSs (m) : ∃ s ∈ D, ∀ i, (S i).HasSize V G A₀ (r ∘ val) m (s i) :=
    ⟨t m + t 0, D.add_mem (ht m) (ht 0), fun i => (hS1 i).hasSize (hS2 i)
      ((ht1 m i).trans le_self_add) (hr1 i) (by
        rw [Pi.add_apply, NNReal.coe_add, add_mul, mul_inv_cancel₀ (ht0 i).ne']
        exact le_add_of_nonneg_left (mul_nonneg (t m i).2 (hr0 i).le))
      ((hs1 m i).mono (hpos m i) ((hst m i).trans (by
        rw [Pi.add_apply, NNReal.coe_add]
        exact le_add_of_nonneg_right (t 0 i).2)))⟩
  have hμD (m) : ∃ C ∈ D, ∀ i y, ‖iteratedFDeriv ℝ m (μ i) y‖₊ ≤ C i :=
    ⟨t m, ht m, fun i y => ((hs1 m i).density m le_rfl y (mem_univ y)).trans (hst m i)⟩
  have hμS (i) : tsupport (μ i) ⊆ (S i).core := by
    rw [(hS1 i).core_eq]
    refine closure_minimal (fun y hy => mem_closedBall_zero_iff.2 ?_) isClosed_closedBall
    by_contra h2
    exact hy ((h1 i).density_eq_zero y (not_le.1 h2).le)
  have hL := LoopSystem.isTempered_of_hasSize hR h.smoothOn (fun a x hx => h.re_eq_zero a hx) hSs
    (f := g) (fun i => (hq i).1.2.2.2.2.1) (fun i u hu x => (hq i).1.2.2.2.2.2.1 u x hu)
    (fun m => ⟨t m, ht m, fun i x hx => ((hs1 m i).function m le_rfl x
      (mem_closedBall_zero_iff.2 hx)).trans (hst m i)⟩) (hD 0 fun i => by
        have h2 := (hs1 0 i).natCast_le
        simp only [Fintype.card_fin, NNReal.coe_natCast]
        linarith [i.cast_nonneg (α := ℝ)])
  obtain ⟨κ, _, b, χ, hκ, hb, hχ⟩ := LoopSystem.exists_isTemperedBox hR h.smoothOn
    (fun a x hx => h.re_eq_zero a hx) hSs (fun i => (hq i).1.2.2.2.2.2.2.1) hμS hμD
  have hμc (i) : HasCompactSupport (μ i) := .of_isClosed_subset (by
    rw [(hS1 i).core_eq]
    exact isCompact_closedBall _ _) (isClosed_tsupport _) (hμS i)
  obtain ⟨P, hP1, hP2⟩ := (F.toMetricBundle.isWindow_onRegular).exists_sliceTerm_of_isTempered hL
    (fun i => (hq i).1.2.2.2.2.2.2.1) hμc hμS ⟨1, D.one_mem, fun i => by
      simp only [abs_of_nonneg ((hq i).1.2.2.2.2.2.2.2.1 _)]
      exact (hq i).1.2.2.2.2.2.2.2.2.2.le⟩ hκ hb hχ
  refine ⟨P, fun i => (hP1 i).1, fun i B hB => ?_, hP2⟩
  rw [(hP1 i).2.2, (hq i).2, cylinderFunctional]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ (S i).core
  · have h3 := funext fun j => (hS1 i).holonomy_eq (hS2 i) hR h.smoothOn
      (fun a x hx => h.re_eq_zero a hx) (hr0 i)
      (a := toForm V R r F (B - A₀) ∘ val) (b := B - A₀) hB.2.1
      (fun a x hx => (hB.2.2.1 x hx).2 a) (fun x hx => toForm_apply _ hx) hy j
    rw [add_sub_cancel] at h3
    exact (congrArg (fun w => μ i y * g i w) h3).trans (mul_comm _ _)
  · have h3 : μ i y = 0 := image_eq_zero_of_notMem_tsupport fun h4 => hy (hμS i h4)
    simp only [h3, zero_mul, mul_zero]

variable [CompactSpace X] [CompactSpace (Cover I X)]

/-- **Tame perturbations** are functions of slice terms. -/
theorem exists_sliceTerm_of_isTame (h : IsSphere V G A₀ R F r)
    (hr : ∀ y : Cover I X, r (proj y) ∈ V → y ∈ regular) (hf : IsTame V G A₀ f) :
    ∃ P : SliceTerm F, P.IsSmoothTerm ∧ ∀ B ∈ configurationSpace V G A₀,
      P.function (toForm V R r F (B - A₀)) = f B := by
  obtain ⟨-, Φ, C, hΦ, π, hπ, hf⟩ := hf
  obtain ⟨P, hP, hP1, hP2⟩ := h.exists_sliceTerms_of_isTameSpace hr hΦ
  obtain ⟨⟨c, hc, hcC⟩, hD⟩ := weights_of_isTameSpace hΦ
  have hπC : Summable fun i => ‖π i‖₊ * (1 + (C i).toNNReal) := by
    refine NNReal.summable_coe.1 (.of_nonneg_of_le (fun i => NNReal.coe_nonneg _) (fun i => ?_)
      (Summable.mul_left (c⁻¹ + 1) hπ))
    have h2 : 1 ≤ c⁻¹ * C i := (one_le_inv_mul₀ hc).2 (hcC i)
    push_cast
    rw [Real.coe_toNNReal _ (hc.trans_le (hcC i)).le, Real.norm_eq_abs]
    nlinarith [abs_nonneg (π i)]
  obtain ⟨W, hW, -, hW1⟩ := SliceTerm.exists_tsum_of_mem hP hD hP2 (c := π) fun d hd =>
    InstantonKnot.summable_mul_of_mem_growthBelow hπC hd
  refine ⟨W, hW, fun B hB => ?_⟩
  have h2 := (hW1 _ (h.isConnection_toForm hB)).1
  exact (h2.tsum_eq.symm.trans (tsum_congr fun i => by rw [hP1 i B hB])).trans (hf B hB).symm

end FurtherProofs.Orbifold.IsSphere
