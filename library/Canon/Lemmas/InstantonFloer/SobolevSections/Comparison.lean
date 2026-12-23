/-
Weighted spaces of sections over the cylinder on the 3-sphere for equivalent pointwise norms.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Spaces

/-!
# Equivalent norms give the same weighted spaces

Two data over one open part of the cylinder whose pointwise norms are equivalent give the same
spaces, and operators that agree on the smooth sections with compact support have the same closure
on them.  So they have the same framings with the same relative signs.

## Main results

* `SingularInstanton.SobolevData.IsEquivalent`: data with equivalent norms.
* `SingularInstanton.SobolevData.IsEquivalent.extend_eq`: the closures of an operator agree.
* `SingularInstanton.SobolevData.IsEquivalent.isFraming_iff`: the framings agree.
-/

open scoped Quaternion Topology NNReal ENNReal
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace SobolevData

variable {S S' : SobolevData} {N N' : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

/-- A bound for the pointwise norms gives one for the weighted norms of the sections that vanish off
the open part. -/
theorem normSq_le_of_energy_le {C : ℝ≥0}
    (h : ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)),
      toQuaternion p.2 ∈ S.slice p.1 ∨ valueAt u p = 0 → S.energy N u p ≤ C * S'.energy N' u p)
    {u : SectionClass} (hu : S.IsSupported u) (ε : ℝ) :
    S.normSq N ε u ≤ C * S'.normSq N' ε u := by
  rw [normSq_eq, normSq_eq, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae (hu.mono fun p hp => ?_)
  have h1 := h (ofClass u) p (by
    rw [valueAt_ofClass]
    exact or_iff_not_imp_left.2 hp)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- The zero section is smooth with compact support. -/
theorem zero_mem_testSections : (0 : PairPath) ∈ S.testSections :=
  ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅,
    isCompact_empty, fun _ h => h.elim, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem zero_mem_testForms : (fun _ => 0) ∈ S.testForms :=
  ⟨0, zero_mem_testSections, funext fun u => by simp [integralAgainst, valueAt]⟩

theorem zero_mem_forms : (fun _ => 0) ∈ S.forms := ⟨_, zero_mem_testForms, rfl⟩

/-- The data `S` and `S'` have the same open part and equivalent pointwise norms there. -/
structure IsEquivalent (S S' : SobolevData) : Prop where
  slice_eq : S.slice = S'.slice
  norm_le : ∃ C : ℝ≥0, ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)),
    toQuaternion p.2 ∈ S.slice p.1 ∨ valueAt u p = 0 →
      S.energy S.norm u p ≤ C * S'.energy S'.norm u p ∧
        S'.energy S'.norm u p ≤ C * S.energy S.norm u p
  valueNorm_le : ∃ C : ℝ≥0, ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)),
    toQuaternion p.2 ∈ S.slice p.1 ∨ valueAt u p = 0 →
      S.energy S.valueNorm u p ≤ C * S'.energy S'.valueNorm u p ∧
        S'.energy S'.valueNorm u p ≤ C * S.energy S.valueNorm u p

/-- The class of a path that vanishes off the open part does. -/
theorem isSupported_toClass_of_eq_zero {u : PairPath}
    (h0 : ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt u p = 0) : S.IsSupported (toClass u) := by
  by_cases hu : AEStronglyMeasurable (valueAt u) cylinderMeasure
  · exact isSupported_toClass hu h0
  · rw [toClass, dif_neg hu]
    exact isSupported_zero

namespace IsEquivalent

variable (h : S.IsEquivalent S')
include h

theorem symm : S'.IsEquivalent S where
  slice_eq := h.slice_eq.symm
  norm_le := h.norm_le.imp fun _ hC u p hp => (hC u p (h.slice_eq ▸ hp)).symm
  valueNorm_le := h.valueNorm_le.imp fun _ hC u p hp => (hC u p (h.slice_eq ▸ hp)).symm

theorem testSections_eq : S.testSections = S'.testSections := by
  simp only [testSections, h.slice_eq]

theorem testForms_eq : S.testForms = S'.testForms := by
  rw [testForms, testForms, h.testSections_eq]

theorem forms_eq : S.forms = S'.forms := by
  rw [forms, forms, h.testForms_eq]

/-- Equivalent norms have the same square integrable sections. -/
theorem squareIntegrable_subset {C : ℝ≥0}
    (hC : ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)),
      toQuaternion p.2 ∈ S.slice p.1 ∨ valueAt u p = 0 → S'.energy N' u p ≤ C * S.energy N u p) :
    S.squareIntegrable N ε ⊆ S'.squareIntegrable N' ε := fun u hu => by
  refine ⟨by rw [← h.slice_eq]; exact hu.1, ?_⟩
  have hs : S'.IsSupported u := by
    rw [IsSupported, ← h.slice_eq]
    exact hu.1.mono fun _ hp => hp.2.2
  exact (normSq_le_of_energy_le (fun u p hp => hC u p (h.slice_eq ▸ hp)) hs ε).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2)

theorem values_eq (ε : ℝ) : S.values ε = S'.values ε := by
  obtain ⟨C, hC⟩ := h.valueNorm_le
  obtain ⟨C', hC'⟩ := h.symm.valueNorm_le
  exact (h.squareIntegrable_subset fun u p hp => (hC u p hp).2).antisymm
    (h.symm.squareIntegrable_subset fun u p hp => (hC' u p hp).2)

/-- Limits for one norm are limits for an equivalent norm. -/
theorem tendsto_normSq {C : ℝ≥0}
    (hC : ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)),
      toQuaternion p.2 ∈ S.slice p.1 ∨ valueAt u p = 0 → S'.energy N' u p ≤ C * S.energy N u p)
    {a : ℕ → SectionClass} (ha : ∀ n, S.IsSupported (a n))
    (h1 : Tendsto (fun n => S.normSq N ε (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => S'.normSq N' ε (a n)) atTop (𝓝 0) := by
  have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun n => ?_
  refine normSq_le_of_energy_le (fun u p hp => hC u p (h.slice_eq ▸ hp)) ?_ ε
  rw [IsSupported, ← h.slice_eq]
  exact ha n

variable {D D' : PairPath → PairPath} (hD : ∀ φ ∈ S.testSections, D φ = D' φ)
  (h0 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0)
include hD h0

theorem isImage_imp {u w : SectionClass} (hu : S.IsImage D ε u w) : S'.IsImage D' ε u w := by
  obtain ⟨h1, h2, φ, hφ, h3, h4⟩ := hu
  obtain ⟨C, hC⟩ := h.norm_le
  obtain ⟨C', hC'⟩ := h.valueNorm_le
  refine ⟨h.squareIntegrable_subset (fun u p hp => (hC u p hp).2) h1, h.values_eq ε ▸ h2, φ,
    fun n => h.testSections_eq ▸ hφ n, h.tendsto_normSq (fun u p hp => (hC u p hp).2)
      (fun n => ?_) h3, ?_⟩
  · exact (isSupported_toClass (aestronglyMeasurable_of_test (hφ n))
      fun p => valueAt_eq_zero_of_test (hφ n)).sub (isSupported_of_mem h1)
  · simp only [← hD _ (hφ _)]
    exact h.tendsto_normSq (fun u p hp => (hC' u p hp).2) (fun n =>
      (isSupported_toClass_of_eq_zero (h0 _ (hφ n))).sub (isSupported_of_mem h2)) h4

theorem isImage_iff {u w : SectionClass} : S.IsImage D ε u w ↔ S'.IsImage D' ε u w := by
  refine ⟨h.isImage_imp hD h0, h.symm.isImage_imp (fun φ hφ => (hD φ ?_).symm) fun φ hφ p hp => ?_⟩
  · rwa [h.testSections_eq]
  · rw [← h.testSections_eq] at hφ
    rw [← hD φ hφ]
    exact h0 φ hφ p (h.slice_eq ▸ hp)

theorem domain_eq (ε : ℝ) : S.domain D ε = S'.domain D' ε := by
  simp only [domain, h.isImage_iff hD h0]

/-- Operators that agree on the smooth sections with compact support have one closure. -/
theorem extend_eq (ε : ℝ) : S.extend D ε = S'.extend D' ε := by
  classical
  exact funext fun u => congrArg
    (fun P : SectionClass → Prop => if h : ∃! w, P w then h.choose else 0)
    (funext fun w => propext (h.isImage_iff hD h0 (u := u) (w := w)))

/-- They have the same framings. -/
theorem isFraming_iff (b : Border PairPath PairPath) : S.IsFraming D b ↔ S'.IsFraming D' b := by
  simp only [IsFraming, IsTestBorder, h.testSections_eq, h.testForms_eq, h.extend_eq hD h0,
    h.domain_eq hD h0, h.values_eq, h.forms_eq]

/-- Their framings have the same relative signs. -/
theorem hasRelSign_iff (b b' : Border PairPath PairPath) (s : ℤ) :
    S.HasRelSign D b b' s ↔ S'.HasRelSign D' b b' s := by
  simp only [HasRelSign, h.extend_eq hD h0, h.domain_eq hD h0, h.values_eq, h.forms_eq]

end IsEquivalent

end SobolevData

end SingularInstanton
