/-
Smooth sections in the weighted Sobolev spaces over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CompactCovers

/-!
# Smooth sections in the weighted Sobolev spaces

The smooth sections over the cylinder with compact support map to the weighted Sobolev spaces, and
these become smaller with the number of derivatives.

## Main definitions and results

* `FurtherProofs.InstantonKnot.Official.testClass`: the class of a smooth section.
* `FurtherProofs.InstantonKnot.Official.sobolevSubmodule_anti`: more derivatives, fewer sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

section Derivatives

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure E} {s U : Set E} {f g : E → V}

/-- The derivatives of a smooth function are measurable. -/
theorem aemeasurable_iteratedFDeriv (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (j : ℕ) :
    AEMeasurable (fun p => ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2) (μ.restrict s) :=
  ((((hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hp => (iteratedFDerivWithin_of_isOpen j hU hp).symm).mono hsU).enorm.aemeasurable
      hs).pow_const 2

private theorem lintegral_add_le (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (hs : MeasurableSet s) (hsU : s ⊆ U) (j : ℕ) :
    ∫⁻ p in s, ‖iteratedFDeriv ℝ j (f + g) p‖ₑ ^ 2 ∂μ ≤ 2 *
      (∫⁻ p in s, ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2 ∂μ +
        ∫⁻ p in s, ‖iteratedFDeriv ℝ j g p‖ₑ ^ 2 ∂μ) := by
  have hf' := aemeasurable_iteratedFDeriv (μ := μ) hf hU hs hsU j
  refine le_of_le_of_eq ?_ ((lintegral_const_mul'' 2 (hf'.add
    (aemeasurable_iteratedFDeriv hg hU hs hsU j))).trans (congrArg _ (lintegral_add_left' hf' _)))
  refine setLIntegral_mono' hs fun p hp => ?_
  have hp' := hU.mem_nhds (hsU hp)
  rw [iteratedFDeriv_add_apply ((hf.contDiffAt hp').of_le (mod_cast le_top))
    ((hg.contDiffAt hp').of_le (mod_cast le_top))]
  refine (pow_le_pow_left' (enorm_add_le _ _) 2).trans ?_
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖iteratedFDeriv ℝ j f p‖ₑ
    ‖iteratedFDeriv ℝ j g p‖ₑ one_le_two
  norm_num at this
  exact this

private theorem lintegral_const_smul (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (c : ℝ) (j : ℕ) :
    ∫⁻ p in s, ‖iteratedFDeriv ℝ j (c • f) p‖ₑ ^ 2 ∂μ =
      ‖c‖ₑ ^ 2 * ∫⁻ p in s, ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_const_mul'' _ (aemeasurable_iteratedFDeriv hf hU hs hsU j)]
  refine setLIntegral_congr_fun hs fun p hp => ?_
  simp only [iteratedFDeriv_const_smul_apply ((hf.contDiffAt (hU.mem_nhds (hsU hp))).of_le
    (mod_cast le_top)), enorm_smul, mul_pow]

omit [BorelSpace E] in
private theorem lintegral_zero_eq (j : ℕ) :
    ∫⁻ p in s, ‖iteratedFDeriv ℝ j (0 : E → V) p‖ₑ ^ 2 ∂μ = 0 := by
  simp

end Derivatives

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {ε : ℝ} {k l : ℕ} {i : A.Index} {C : Set (Coord 3)} {u v : ℝ → FramePair A}

/-- The smooth sections with compact support. -/
def testSubmodule (P : BifoldBundle A) : Submodule ℝ (ℝ → FramePair A) where
  carrier := testSections P
  zero_mem' := ⟨fun _ => (pairForms P).zero_mem, fun _ =>
    contDiffOn_const (c := (0 : End3 × (Fin 3 → End3))), 0, fun _ _ => rfl⟩
  add_mem' := fun ⟨h, h', R, hR⟩ ⟨g, g', T, hT⟩ =>
    ⟨fun t => (pairForms P).add_mem (h t) (g t), fun i => (h' i).add (g' i), max R T, fun t ht => by
      rw [Pi.add_apply, hR t ((le_max_left _ _).trans_lt ht), hT t ((le_max_right _ _).trans_lt ht),
        add_zero]⟩
  smul_mem' := fun c _ ⟨h, h', R, hR⟩ =>
    ⟨fun t => (pairForms P).smul_mem c (h t), fun i => (h' i).const_smul c, R, fun t ht => by
      rw [Pi.smul_apply, hR t ht, smul_zero]⟩

/-- A section that is smooth over a chart, after the weight. -/
theorem contDiffOn_weighted (hu : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q)
      (univ ×ˢ A.domain i) :=
  (contDiff_const.mul contDiff_fst).exp.contDiffOn.smul hu

/-- The derivatives of a smooth section are measurable. -/
theorem aemeasurable_derivs (hu : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i))
    (hC : IsCompact C) (hCi : C ⊆ A.domain i) (j : ℕ) :
    AEMeasurable (fun p => ‖iteratedFDeriv ℝ j
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2)
        (volume.restrict (univ ×ˢ C)) :=
  aemeasurable_iteratedFDeriv (contDiffOn_weighted hu) (isOpen_univ.prod (A.isOpen_domain i))
    (MeasurableSet.univ.prod hC.measurableSet) (prod_mono_right hCi) j

/-- The norms of sums. -/
theorem normSq_add_le (hu : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i))
    (hv : ContDiffOn ℝ ∞ (valueAt v i) (univ ×ˢ A.domain i)) (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) :
    normSq ε k i C (u + v) ≤ 2 * (normSq ε k i C u + normSq ε k i C v) := by
  have h : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (u + v) i q) =
      (fun q => Real.exp (ε * q.1) • valueAt u i q) + fun q => Real.exp (ε * q.1) • valueAt v i q :=
    funext fun q => smul_add _ (valueAt u i q) (valueAt v i q)
  simp only [normSq, ← Finset.sum_add_distrib, Finset.mul_sum, h]
  exact Finset.sum_le_sum fun j _ => lintegral_add_le (contDiffOn_weighted hu)
    (contDiffOn_weighted hv) (isOpen_univ.prod (A.isOpen_domain i))
      (MeasurableSet.univ.prod hC.measurableSet) (prod_mono_right hCi) j

/-- The norms of multiples. -/
theorem normSq_smul (hu : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i)) (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) (c : ℝ) :
    normSq ε k i C (c • u) = ‖c‖ₑ ^ 2 * normSq ε k i C u := by
  have h : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (c • u) i q) =
      c • fun q => Real.exp (ε * q.1) • valueAt u i q :=
    funext fun q => smul_comm _ c (valueAt u i q)
  simp only [normSq, Finset.mul_sum, h]
  exact Finset.sum_congr rfl fun j _ => lintegral_const_smul (contDiffOn_weighted hu)
    (isOpen_univ.prod (A.isOpen_domain i)) (MeasurableSet.univ.prod hC.measurableSet)
      (prod_mono_right hCi) c j

/-- The norm of zero. -/
theorem normSq_zero : normSq ε k i C 0 = 0 := by
  have h : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (0 : ℝ → FramePair A) i q) = 0 :=
    funext fun q => smul_zero _
  rw [normSq, h]
  exact Finset.sum_eq_zero fun j _ => lintegral_zero_eq j

/-- Fewer derivatives give a smaller norm. -/
theorem normSq_mono (h : k ≤ l) : normSq ε k i C u ≤ normSq ε l i C u :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

variable [CompactSpace M]

/-- The weighted Sobolev spaces. -/
def sobolevSubmodule (P : BifoldBundle A) (ε : ℝ) (k : ℕ) : Submodule ℝ (SectionClass A) where
  carrier := sobolevSpace P ε k
  zero_mem' := ⟨0, fun _ => 0, rfl, fun _ => (testSubmodule P).zero_mem', tendsToIn_iff.2
    ⟨fun i => .of_forall fun _ => tendsto_const_nhds, fun i C _ _ => by
      simp only [sub_self, normSq_zero, tendsto_const_nhds]⟩⟩
  add_mem' := by
    rintro _ _ ⟨v, φ, rfl, hφ, h⟩ ⟨w, ψ, rfl, hψ, g⟩
    refine ⟨v + w, φ + ψ, rfl, fun n => (testSubmodule P).add_mem' (hφ n) (hψ n), tendsToIn_iff.2
      ⟨fun i => ?_, fun i C hC hCi => ?_⟩⟩
    · filter_upwards [h.1 i, g.1 i] with p h g using h.add g
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n =>
        2 * (normSq ε k i C (φ n.1 - φ n.2) + normSq ε k i C (ψ n.1 - ψ n.2))) ?_
          (fun _ => zero_le) fun n => ?_
      · have := ENNReal.Tendsto.const_mul (a := 2)
          ((h.tendsto_normSq hC hCi).add (g.tendsto_normSq hC hCi)) (.inr (by simp))
        simpa using this
      · have := normSq_add_le (ε := ε) (k := k)
          (((testSubmodule P).sub_mem (hφ n.1) (hφ n.2)).2.1 i)
          (((testSubmodule P).sub_mem (hψ n.1) (hψ n.2)).2.1 i) hC hCi
        rwa [← add_sub_add_comm] at this
  smul_mem' := by
    rintro c _ ⟨v, φ, rfl, hφ, h⟩
    refine ⟨c • v, c • φ, rfl, fun n => (testSubmodule P).smul_mem' c (hφ n), tendsToIn_iff.2
      ⟨fun i => ?_, fun i C hC hCi => ?_⟩⟩
    · filter_upwards [h.1 i] with p h using h.const_smul c
    · have := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ ^ 2) (h.tendsto_normSq hC hCi)
        (.inr (by simp))
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [← normSq_smul (((testSubmodule P).sub_mem (hφ n.1) (hφ n.2)).2.1 i) hC hCi, smul_sub]
      rfl

/-- The class of a smooth section with compact support. -/
def testClass (P : BifoldBundle A) (ε : ℝ) (k : ℕ) : testSubmodule P →ₗ[ℝ] sobolevSubmodule P ε k :=
  ((nullPaths A).mkQ ∘ₗ (testSubmodule P).subtype).codRestrict _ fun φ =>
    ⟨φ, fun _ => φ, rfl, fun _ => φ.2, tendsToIn_iff.2 ⟨fun i => .of_forall fun _ =>
      tendsto_const_nhds, fun i C _ _ => by simp only [sub_self, normSq_zero, tendsto_const_nhds]⟩⟩

/-- Sections with more derivatives are sections with fewer. -/
theorem sobolevSubmodule_anti (P : BifoldBundle A) (ε : ℝ) : Antitone (sobolevSubmodule P ε) := by
  rintro k l hkl _ ⟨v, φ, rfl, hφ, h, h0, h'⟩
  exact ⟨v, φ, rfl, hφ, h, h0, fun K hK => tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (h' K hK) (fun _ => zero_le) fun _ => Finset.sum_le_sum fun _ _ =>
      normSq_mono hkl⟩

end FurtherProofs.InstantonKnot.Official
