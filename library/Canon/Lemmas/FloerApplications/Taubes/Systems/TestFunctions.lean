/-
Smooth functions with compact support on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions

/-!
# Test functions on the cylinder

The smooth functions with compact support are dense in the square integrable functions on the
cylinder, which have infinite dimension.

## Main definitions

* `FarFloer.Taubes.testFunctions`: the smooth functions with compact support on the cylinder.
* `FarFloer.Taubes.testVector`: they are square integrable.

## Main results

* `FarFloer.Taubes.denseRange_testVector`: they are dense.
* `FarFloer.Taubes.not_finiteDimensional_cylinderSquare`
-/

open Complex Function Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- The smooth functions with compact support on the cylinder, as periodic functions. -/
def testFunctions : Submodule ℝ (ℝ × ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧
    ∃ R : ℝ, ∀ s t, R ≤ |s| → f (s, t) = 0}
  add_mem' := fun ⟨h1, h2, R, h3⟩ ⟨h1', h2', R', h3'⟩ => ⟨h1.add h1', fun s t =>
    congrArg₂ (· + ·) (h2 s t) (h2' s t), max R R', fun s t h => (congrArg₂ (· + ·)
      (h3 s t ((le_max_left _ _).trans h)) (h3' s t ((le_max_right _ _).trans h))).trans
        (add_zero 0)⟩
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, 0, fun _ _ _ => rfl⟩
  smul_mem' := fun c _ ⟨h1, h2, R, h3⟩ => ⟨h1.const_smul c, fun s t =>
    congrArg (c • ·) (h2 s t), R, fun s t h => (congrArg (c • ·) (h3 s t h)).trans (smul_zero c)⟩

/-- Test functions are square integrable. -/
theorem memLp_onCylinder {f : ℝ × ℝ → ℂ} (hf : f ∈ testFunctions) :
    MemLp (onCylinder f) 2 circleMetric.cylinder.volume := by
  obtain ⟨h1, h2, R, h3⟩ := hf
  refine (contMDiff_onCylinder h1 h2).continuous.memLp_of_hasCompactSupport (.intro
    ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => h3 _ _ ?_)
  by_contra! h
  exact hp ⟨⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, mem_univ _⟩

/-- Test functions as square integrable functions. -/
def testVector : testFunctions →ₗ[ℝ] CylinderSquare :=
  toLpL (LinearMap.funLeft ℝ ℂ (fun p : ℝ × Circle => (p.1, arg p.2 / (2 * Real.pi))) ∘ₗ
    testFunctions.subtype) fun f => memLp_onCylinder f.2

theorem cylinderVector_eq (f : testFunctions) : cylinderVector f = testVector f :=
  dif_pos (memLp_onCylinder f.2)

/-- Smooth functions of class `L²_1` with compact support are test functions. -/
private theorem exists_testVector_eq {J : CylinderSobolev} {w : ℝ × Circle → ℂ}
    (hc : HasCompactSupport w)
    (hJ : (MetricBundle.trivial circleMetric.cylinder ℂ).IsJet J.1 w) :
    ∃ f, testVector f = (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue J := by
  have hw := isPeriodicField_comp_exp (MetricBundle.isSmooth_trivial.1 hJ.isSmooth)
  obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_fst).isBounded.exists_norm_le
  have hf : (fun q : ℝ × ℝ => w (q.1, Circle.exp (2 * Real.pi * q.2))) ∈ testFunctions := by
    refine ⟨hw.smooth, hw.periodic, R + 1, fun s t hs =>
      image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have h1 := hR s ⟨_, h, rfl⟩
    rw [Real.norm_eq_abs] at h1
    linarith
  refine ⟨⟨_, hf⟩, Lp.ext ?_⟩
  filter_upwards [(memLp_onCylinder hf).coeFn_toLp, hJ.fst_ae_eq] with p h1 h2
  refine h1.trans (Eq.trans (congrArg (fun z => w (p.1, z)) ?_) h2.symm)
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- **Test functions are dense** in the square integrable functions. -/
theorem denseRange_testVector : DenseRange testVector := by
  set F := MetricBundle.trivial circleMetric.cylinder ℂ
  refine fun f => closure_minimal ?_ isClosed_closure (F.denseRange_jetValue f)
  rintro _ ⟨J, rfl⟩
  exact MetricBundle.jets_induction (P := fun J : CylinderSobolev =>
    F.jetValue J ∈ closure (range testVector)) (isClosed_closure.preimage F.jetValue.continuous)
      (fun J w hc hJ => subset_closure (exists_testVector_eq hc hJ)) J

/-- The square integrable functions on the cylinder have infinite dimension. -/
theorem not_finiteDimensional_cylinderSquare : ¬FiniteDimensional ℝ CylinderSquare := fun _ => by
  let S (k : ℕ) : Set (ℝ × Circle) := Ioo (k : ℝ) (k + 1) ×ˢ univ
  have hS (k : ℕ) : IsOpen (S k) := isOpen_Ioo.prod isOpen_univ
  have hS' (k : ℕ) : circleMetric.cylinder.volume (S k) ≠ ⊤ :=
    ((measure_mono (prod_mono_left Ioo_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_univ).measure_lt_top).ne
  have h1 (k : ℕ) : 0 < circleMetric.cylinder.volume (S k) :=
    (hS k).measure_pos _ ⟨(k + 1 / 2, 1), ⟨⟨by simp, by simp; norm_num⟩, mem_univ _⟩⟩
  have h2 (j k : ℕ) := L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) (hS j).measurableSet
    (hS k).measurableSet (hS' j) (hS' k) (1 : ℂ) 1
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (M := CylinderSquare)
    (fun k : ℕ => indicatorConstLp 2 (hS k).measurableSet (hS' k) (1 : ℂ))
      (linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun k h => ?_) fun j k hjk => ?_)
  · have h3 := h2 k k
    rw [h, inner_zero_left, inter_self, smul_eq_mul] at h3
    exact (ENNReal.toReal_pos (h1 k).ne' (hS' k)).ne' (show circleMetric.cylinder.volume.real
      (S k) = 0 by simpa using h3.symm)
  · have h3 : S j ∩ S k = ∅ := by
      refine eq_empty_of_forall_notMem fun p ⟨⟨h3, _⟩, h4, _⟩ => hjk ?_
      have h5 : (j : ℝ) < k + 1 := h3.1.trans h4.2
      have h6 : (k : ℝ) < j + 1 := h4.1.trans h3.2
      norm_cast at h5 h6
      lia
    exact (h2 j k).trans (by rw [h3, measureReal_empty, zero_smul])

end FarFloer.Taubes
