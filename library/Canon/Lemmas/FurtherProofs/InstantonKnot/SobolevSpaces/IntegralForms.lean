/-
The forms that integrate sections over the cylinder against test functions, on the completions of
the smooth sections with compact support.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Completion
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Test functions on the weighted Sobolev spaces

The sections of a completion of the smooth sections with compact support are square integrable over
the compact parts of the charts.  So the forms that integrate against test functions are bounded on
it, and they separate its members.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsCompletion.exists_form`: the forms are bounded.
* `FurtherProofs.InstantonKnot.Official.IsCompletion.eq_zero_of_forms`: they separate sections.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

/-- The inner product of the values of two pairs of a section and a 1-form. -/
def valueProduct : End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun a b : End3 × (Fin 3 → End3) =>
      innerEnd a.1 b.1 + ∑ μ, innerEnd (a.2 μ) (b.2 μ))
    (fun a a' b => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, innerEnd_add_left,
        Finset.sum_add_distrib]
      ring)
    (fun c a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, innerEnd_smul_left, smul_eq_mul,
        mul_add, Finset.mul_sum])
    (fun a b b' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, innerEnd_comm a.1, innerEnd_comm (a.2 _),
        innerEnd_add_left, Finset.sum_add_distrib]
      ring)
    (fun c a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, innerEnd_smul_right, smul_eq_mul,
        mul_add, Finset.mul_sum])).toContinuousBilinearMap

theorem valueProduct_apply (a b : End3 × (Fin 3 → End3)) :
    valueProduct a b = innerEnd a.1 b.1 + ∑ μ, innerEnd (a.2 μ) (b.2 μ) := rfl

theorem valueProduct_self_eq_zero {a : End3 × (Fin 3 → End3)} (h : valueProduct a a = 0) :
    a = 0 := by
  rw [valueProduct_apply, add_eq_zero_iff_of_nonneg (innerEnd_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => innerEnd_self_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => innerEnd_self_nonneg _] at h
  exact Prod.ext (innerEnd_self_eq_zero h.1) (funext fun μ =>
    innerEnd_self_eq_zero (h.2 μ (Finset.mem_univ _)))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sections of one class agree almost everywhere. -/
theorem valueAt_ae_eq {v w : ℝ → FramePair A}
    (h : (Submodule.Quotient.mk v : SectionClass A) = Submodule.Quotient.mk w) (i : A.Index) :
    valueAt v i =ᵐ[volume] valueAt w i := by
  filter_upwards [(Submodule.Quotient.eq _).1 h i] with p hp
  exact sub_eq_zero.1 hp

namespace IsCompletion

variable {c : E →ₗ[ℝ] SectionClass A} {J : testSubmodule P →ₗ[ℝ] E} (h : IsCompletion P ε k c J)

include h

/-- The sections of the completion are limits of smooth sections. -/
theorem exists_seq (y : E) : ∃ φ : ℕ → testSubmodule P, Tendsto (fun n => J (φ n)) atTop (𝓝 y) ∧
    ∀ v : ℝ → FramePair A, Submodule.Quotient.mk v = c y → ∀ i, ∀ᵐ p,
      Tendsto (fun n => valueAt (φ n : ℝ → FramePair A) i p) atTop (𝓝 (valueAt v i p)) := by
  obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.1 (h.denseRange y)
  choose φ hφ using hz
  have h1 : Tendsto (fun n => J (φ n)) atTop (𝓝 y) := by simpa only [hφ] using hzy
  obtain ⟨ns, hns, hc⟩ := h.exists_subseq h1
  exact ⟨fun n => φ (ns n), h1.comp hns.tendsto_atTop, fun v hv => (hc v).1 hv⟩

/-- The sections of the completion are measurable over the charts. -/
theorem aestronglyMeasurable {y : E} {v : ℝ → FramePair A} (hv : Submodule.Quotient.mk v = c y)
    (i : A.Index) : AEStronglyMeasurable (valueAt v i) (volume.restrict (univ ×ˢ A.domain i)) := by
  obtain ⟨φ, -, hφ⟩ := h.exists_seq y
  have ho := (isOpen_univ (X := ℝ)).prod (A.isOpen_domain i)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((φ n).2.2.1 i).continuousOn.aestronglyMeasurable ho.measurableSet)
    (ae_restrict_of_ae (hφ v hv i))

/-- The sections of the completion vanish outside the charts. -/
theorem ae_eq_zero {y : E} {v : ℝ → FramePair A} (hv : Submodule.Quotient.mk v = c y)
    (i : A.Index) : ∀ᵐ p, p ∉ univ ×ˢ A.domain i → valueAt v i p = 0 := by
  obtain ⟨φ, -, hφ⟩ := h.exists_seq y
  filter_upwards [hφ v hv i] with p hp hpi
  have hpi' : p.2 ∉ A.domain i := fun h => hpi ⟨trivial, h⟩
  refine tendsto_nhds_unique hp (tendsto_const_nhds.congr fun n => ?_)
  have h1 := (φ n).2.1 p.1
  exact (Prod.ext (h1.1.2.1 i p.2 hpi') (h1.2.2.1 i p.2 hpi')).symm

/-- The sections of the completion are square integrable over the charts. -/
theorem exists_lintegral_le {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) : ∃ K : ℝ≥0, ∀ (y : E) (v : ℝ → FramePair A),
      Submodule.Quotient.mk v = c y →
        ∫⁻ p in univ ×ˢ C, ‖Real.exp (ε * p.1) • valueAt v i p‖ₑ ^ 2 ≤ K * ‖y‖ₑ ^ 2 := by
  obtain ⟨K, hK⟩ := h.normSq_le i C hC hCi
  refine ⟨K, fun y v hv => ?_⟩
  obtain ⟨φ, hy, hφ⟩ := h.exists_seq y
  have h0 (u : ℝ → FramePair A) (p : ℝ × Coord 3) : ‖iteratedFDeriv ℝ 0
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ =
        ‖Real.exp (ε * p.1) • valueAt u i p‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
  have h1 (n : ℕ) : AEMeasurable (fun p : ℝ × Coord 3 => ‖Real.exp (ε * p.1) •
      valueAt (φ n : ℝ → FramePair A) i p‖ₑ ^ 2) (volume.restrict (univ ×ˢ C)) := by
    have h2 := aemeasurable_derivs (ε := ε) ((φ n).2.2.1 i) hC hCi 0
    simpa only [h0] using h2
  have h2 (n : ℕ) : ∫⁻ p in univ ×ˢ C, ‖Real.exp (ε * p.1) •
      valueAt (φ n : ℝ → FramePair A) i p‖ₑ ^ 2 ≤ K * ‖J (φ n)‖ₑ ^ 2 := by
    refine le_trans (le_trans (le_of_eq ?_) (normSq_mono (ε := ε) (i := i) (C := C)
      (u := (φ n : ℝ → FramePair A)) (Nat.zero_le k))) (hK (φ n))
    simp only [normSq, zero_add, Finset.sum_range_one, h0]
  have h3 : Tendsto (fun n => K * ‖J (φ n)‖ₑ ^ 2) atTop (𝓝 (K * ‖y‖ₑ ^ 2)) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow hy.enorm) (Or.inr ENNReal.coe_ne_top)
  refine le_trans (le_of_eq ?_) ((lintegral_liminf_le' h1).trans
    ((liminf_le_liminf (Eventually.of_forall h2)).trans_eq h3.liminf_eq))
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hφ v hv i] with p hp
  exact (ENNReal.Tendsto.pow (hp.const_smul (Real.exp (ε * p.1))).enorm).liminf_eq.symm

/-- The sections of the completion are integrable over the compact parts of the charts. -/
theorem exists_integrableOn {i : A.Index} {C : Set (ℝ × Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ univ ×ˢ A.domain i) : ∃ N : ℝ≥0, ∀ (y : E) (v : ℝ → FramePair A),
      Submodule.Quotient.mk v = c y → IntegrableOn (valueAt v i) C ∧
        ∫⁻ p in C, ‖valueAt v i p‖ₑ ≤ N * (1 + ‖y‖ₑ ^ 2) := by
  obtain ⟨K, hK⟩ := h.exists_lintegral_le (hC.image continuous_snd)
    (image_subset_iff.2 fun p hp => (hCi hp).2)
  have hsub : C ⊆ univ ×ˢ (Prod.snd '' C) := fun p hp => ⟨trivial, p, hp, rfl⟩
  obtain ⟨m, hm⟩ := hC.exists_bound_of_continuousOn (f := fun p : ℝ × Coord 3 =>
    Real.exp (-(ε * p.1))) (by fun_prop)
  have hm' (p : ℝ × Coord 3) (hp : p ∈ C) (z : End3 × (Fin 3 → End3)) :
      ‖z‖ₑ ≤ ‖m‖₊ * (1 + ‖Real.exp (ε * p.1) • z‖ₑ ^ 2) := by
    have h1 : z = Real.exp (-(ε * p.1)) • Real.exp (ε * p.1) • z := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    have h2 (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
      rcases le_total a 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
    have h3 : ‖Real.exp (-(ε * p.1))‖₊ ≤ ‖m‖₊ := (hm p hp).trans (le_abs_self m)
    calc ‖z‖ₑ = ‖Real.exp (-(ε * p.1))‖ₑ * ‖Real.exp (ε * p.1) • z‖ₑ := by
          rw [← enorm_smul, ← h1]
      _ ≤ ‖m‖₊ * (1 + ‖Real.exp (ε * p.1) • z‖ₑ ^ 2) :=
          mul_le_mul' (ENNReal.coe_le_coe.2 h3) (h2 _)
  refine ⟨‖m‖₊ * max (volume C).toNNReal K, fun y v hv => ?_⟩
  have h1 : ∫⁻ p in C, ‖valueAt v i p‖ₑ ≤
      (‖m‖₊ * max (volume C).toNNReal K : ℝ≥0) * (1 + ‖y‖ₑ ^ 2) := by
    calc ∫⁻ p in C, ‖valueAt v i p‖ₑ
        ≤ ∫⁻ p in C, ‖m‖₊ * (1 + ‖Real.exp (ε * p.1) • valueAt v i p‖ₑ ^ 2) :=
          setLIntegral_mono' hC.measurableSet fun p hp => hm' p hp _
      _ = ‖m‖₊ * (volume C + ∫⁻ p in C, ‖Real.exp (ε * p.1) • valueAt v i p‖ₑ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
            setLIntegral_const, one_mul]
      _ ≤ ‖m‖₊ * ((max (volume C).toNNReal K : ℝ≥0) * 1 +
          (max (volume C).toNNReal K : ℝ≥0) * ‖y‖ₑ ^ 2) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · rw [mul_one, ← ENNReal.coe_toNNReal hC.measure_ne_top]
            exact ENNReal.coe_le_coe.2 (le_max_left _ _)
          · exact (lintegral_mono_set hsub).trans ((hK y v hv).trans
              (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_rfl))
      _ = _ := by rw [← mul_add, ← mul_assoc, ENNReal.coe_mul]
  refine ⟨⟨(h.aestronglyMeasurable hv i).mono_set hCi, h1.trans_lt ?_⟩, h1⟩
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.pow_lt_top enorm_lt_top⟩)

/-- The inner products of the sections of the completion with a section with compact support. -/
theorem exists_integrable_valueProduct {i : A.Index} {η : ℝ × Coord 3 → End3 × (Fin 3 → End3)}
    (hη : Continuous η) (hηc : HasCompactSupport η) (hηi : tsupport η ⊆ univ ×ˢ A.domain i) :
    ∃ N : ℝ≥0, ∀ (y : E) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
      Integrable (fun p => valueProduct (valueAt v i p) (η p)) ∧
        ‖∫ p, valueProduct (valueAt v i p) (η p)‖ₑ ≤ N * (1 + ‖y‖ₑ ^ 2) := by
  obtain ⟨N, hN⟩ := h.exists_integrableOn hηc hηi
  obtain ⟨m, hm⟩ := hηc.exists_bound_of_continuous hη
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hb (a : End3 × (Fin 3 → End3)) (p : ℝ × Coord 3) :
      ‖valueProduct a (η p)‖ ≤ ‖valueProduct‖ * m * ‖a‖ := by
    refine (valueProduct.le_opNorm₂ a (η p)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm p) (norm_nonneg _))
      (norm_nonneg _)
  refine ⟨(‖valueProduct‖₊ * m.toNNReal) * N, fun y v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hN y v hv
  have h0 (p : ℝ × Coord 3) (hp : p ∉ tsupport η) : valueProduct (valueAt v i p) (η p) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hp, map_zero]
  have h3 : IntegrableOn (fun p => valueProduct (valueAt v i p) (η p)) (tsupport η) :=
    Integrable.mono' (h1.norm.const_mul (‖valueProduct‖ * m))
      (valueProduct.aestronglyMeasurable_comp₂ h1.1 hη.aestronglyMeasurable)
      (.of_forall fun p => hb _ p)
  refine ⟨h3.integrable_of_forall_notMem_eq_zero h0, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  calc ‖∫ p in tsupport η, valueProduct (valueAt v i p) (η p)‖ₑ
      ≤ ∫⁻ p in tsupport η, ‖valueProduct (valueAt v i p) (η p)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ p in tsupport η, (‖valueProduct‖₊ * m.toNNReal : ℝ≥0) * ‖valueAt v i p‖ₑ := by
        refine lintegral_mono fun p => ?_
        have h4 := hb (valueAt v i p) p
        rw [← Real.coe_toNNReal m hm0] at h4
        exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 h4)
    _ ≤ (‖valueProduct‖₊ * m.toNNReal : ℝ≥0) * (N * (1 + ‖y‖ₑ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact mul_le_mul' le_rfl h2
    _ = _ := by rw [← mul_assoc, ← ENNReal.coe_mul]

/-- **The forms that integrate against test functions** are bounded on the completion. -/
theorem exists_form {r : (ℝ → FramePair A) → ℝ} (hr : r ∈ testForms A) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ (y : E) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
      r v = ℓ y := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, η, hη, hηc, hηi, rfl⟩ := hr
    obtain ⟨N, hN⟩ := h.exists_integrable_valueProduct hη.continuous hηc hηi
    let f (y : E) : ℝ := ∫ p, valueProduct (valueAt (c y).out i p) (η p)
    have hf (y : E) (v : ℝ → FramePair A) (hv : Submodule.Quotient.mk v = c y) :
        ∫ p, valueProduct (valueAt v i p) (η p) = f y := by
      refine integral_congr_ae ?_
      filter_upwards [valueAt_ae_eq (hv.trans (c y).out_eq.symm) i] with p hp
      rw [hp]
    have ho (y : E) : Submodule.Quotient.mk (c y).out = c y := (c y).out_eq
    let F : E →ₗ[ℝ] ℝ :=
      { toFun := f
        map_add' := fun y y' => by
          refine (hf (y + y') ((c y).out + (c y').out) ?_).symm.trans ?_
          · rw [Submodule.Quotient.mk_add, ho, ho, map_add]
          · refine (integral_congr_ae (.of_forall fun p => ?_)).trans
              (integral_add (hN y _ (ho y)).1 (hN y' _ (ho y')).1)
            exact congrArg (fun L => L (η p)) (valueProduct.map_add (valueAt (c y).out i p)
              (valueAt (c y').out i p))
        map_smul' := fun a y => by
          refine (hf (a • y) (a • (c y).out) ?_).symm.trans ?_
          · rw [Submodule.Quotient.mk_smul, ho, map_smul]
          · refine (integral_congr_ae (.of_forall fun p => ?_)).trans (integral_const_mul a _)
            exact congrArg (fun L => L (η p)) (valueProduct.map_smul a (valueAt (c y).out i p)) }
    have hF (y : E) (hy : y ∈ Metric.closedBall (0 : E) 1) : ‖F y‖ ≤ N * 2 := by
      have h1 : ‖y‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ENNReal.ofReal_le_one]
        exact mem_closedBall_zero_iff.1 hy
      have h2 : ‖F y‖ₑ ≤ (N * 2 : ℝ≥0) := by
        have h3 : 1 + ‖y‖ₑ ^ 2 ≤ 2 :=
          (add_le_add le_rfl (pow_le_one' h1 2)).trans_eq one_add_one_eq_two
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
        exact (hN y _ (ho y)).2.trans (mul_le_mul' le_rfl h3)
      exact NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h2)
    exact ⟨F.mkContinuous (N * 2 / 1) (F.bound_of_ball_bound' one_pos _ hF), hf⟩
  | zero => exact ⟨0, fun _ _ _ => rfl⟩
  | add r s _ _ hr hs =>
    obtain ⟨ℓ, hℓ⟩ := hr
    obtain ⟨ℓ', hℓ'⟩ := hs
    exact ⟨ℓ + ℓ', fun y v hv => congrArg₂ (· + ·) (hℓ y v hv) (hℓ' y v hv)⟩
  | smul a r _ hr =>
    obtain ⟨ℓ, hℓ⟩ := hr
    exact ⟨a • ℓ, fun y v hv => congrArg (a * ·) (hℓ y v hv)⟩

/-- **The forms that integrate against test functions** separate the sections of the completion. -/
theorem eq_zero_of_forms {y : E} {v : ℝ → FramePair A} (hv : Submodule.Quotient.mk v = c y)
    (h0 : ∀ r ∈ testForms A, r v = 0) : y = 0 := by
  refine h.injective ?_
  rw [map_zero, ← hv]
  refine (Submodule.Quotient.mk_eq_zero _).2 fun i => ?_
  have ho := (isOpen_univ (X := ℝ)).prod (A.isOpen_domain i)
  have h1 : LocallyIntegrableOn (valueAt v i) (univ ×ˢ A.domain i) := by
    refine (locallyIntegrableOn_iff ho.isLocallyClosed).2 fun C hCi hC => ?_
    obtain ⟨N, hN⟩ := h.exists_integrableOn hC hCi
    exact (hN y v hv).1
  have h2 := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun ψ hψ hψc hψi => by
    set X := ∫ p, ψ p • valueAt v i p with hX
    have hη : ContDiff ℝ ∞ fun p => ψ p • X := hψ.smul contDiff_const
    have hηc : HasCompactSupport fun p => ψ p • X := hψc.smul_right
    have hηi : tsupport (fun p => ψ p • X) ⊆ univ ×ˢ A.domain i :=
      (tsupport_smul_subset_left ψ fun _ => X).trans hψi
    have h3 : ∫ p, valueProduct (valueAt v i p) (ψ p • X) = 0 :=
      h0 _ (Submodule.subset_span ⟨i, _, hη, hηc, hηi, rfl⟩)
    by_cases hi : Integrable fun p => ψ p • valueAt v i p
    · refine valueProduct_self_eq_zero (Eq.trans ?_ h3)
      refine ((valueProduct.flip X).integral_comp_comm hi).symm.trans
        (integral_congr_ae (.of_forall fun p => ?_))
      change valueProduct (ψ p • valueAt v i p) X = valueProduct (valueAt v i p) (ψ p • X)
      rw [map_smul, map_smul, smul_apply]
    · exact hX.trans (integral_undef hi)
  filter_upwards [h2, h.ae_eq_zero hv i] with p hp hp'
  by_cases hpi : p ∈ univ ×ˢ A.domain i
  exacts [hp hpi, hp' hpi]

end IsCompletion

end FurtherProofs.InstantonKnot.Official
