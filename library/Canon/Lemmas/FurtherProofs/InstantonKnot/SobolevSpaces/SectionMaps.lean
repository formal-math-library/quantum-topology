/-
Maps of the values and changes of time act on the weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestSections
import Mathlib.Algebra.Order.Chebyshev

/-!
# Maps of sections over a cylinder

A map of the sections over the cylinder on a closed 3-manifold which acts linearly on the values at
each point is continuous for the weighted Sobolev norms.  So is a change of time.

## Main results

* `FurtherProofs.InstantonKnot.Official.ActsOnValues.isSectionMap`: maps of the values.
* `FurtherProofs.InstantonKnot.Official.isSectionChange_shift`: changes of time.
-/

open scoped ContDiff Topology NNReal
open Set Filter MeasureTheory InstantonWeb InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

section BoundedMaps

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {U C : Set (Coord 3)} {T : ℝ × Coord 3 → F →L[ℝ] G}

/-- The derivatives of a linear map applied to a function are bounded by those of the function. -/
private theorem exists_norm_iteratedFDeriv_clm_le (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hT : AreBoundedMaps U T) (k : ℕ) :
    ∃ c : ℝ≥0, ∀ f : ℝ × Coord 3 → F, ContDiffOn ℝ ∞ f (univ ×ˢ U) → ∀ j ≤ k,
      ∀ p ∈ (univ : Set ℝ) ×ˢ C, ‖iteratedFDeriv ℝ j (fun q => T q (f q)) p‖ₑ ^ 2 ≤
        c * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l f p‖ₑ ^ 2 := by
  choose B hB using hT.exists_norm_le hC hCU
  let K : ℝ := ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1), (j.choose i : ℝ) * |B i|
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = K ^ 2 * (k + 1) := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨c, fun f hf j hj p hp => ?_⟩
  have ho := (isOpen_univ (X := ℝ)).prod hU
  have hp' : p ∈ (univ : Set ℝ) ×ˢ U := prod_mono_right hCU hp
  have h1 := norm_iteratedFDerivWithin_clm_apply (n := j) hT.contDiffOn hf ho.uniqueDiffOn hp'
    (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hp'] at h1
  have h2 : ‖iteratedFDeriv ℝ j (fun q => T q (f q)) p‖ ≤
      K * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l f p‖ := by
    refine h1.trans ?_
    have h3 := Finset.sum_range_reflect (fun l => ‖iteratedFDeriv ℝ l f p‖) (j + 1)
    rw [Nat.add_sub_cancel] at h3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hj)) fun _ _ _ => norm_nonneg _) (by positivity))
    rw [← h3, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((hB i p hp).trans (le_abs_self _))
      (Nat.cast_nonneg _)).trans ?_
    exact (Finset.single_le_sum (f := fun i => (j.choose i : ℝ) * |B i|)
      (fun _ _ => by positivity) (Finset.range_mono (Nat.succ_le_succ hj) hi)).trans
        (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (k + 1), (j.choose i : ℝ) * |B i|)
          (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  have h3 : ‖iteratedFDeriv ℝ j (fun q => T q (f q)) p‖ ^ 2 ≤
      c * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l f p‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [mul_pow, hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans_eq ?_) (by positivity)
    simp
  simp only [enorm_eq_nnnorm, ← ENNReal.coe_pow, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  exact NNReal.coe_le_coe.1 (by push_cast; exact h3)

private theorem enorm_iteratedFDeriv_zero (f : ℝ × Coord 3 → F) (p : ℝ × Coord 3) :
    ‖iteratedFDeriv ℝ 0 f p‖ₑ = ‖f p‖ₑ :=
  enorm_eq_iff_norm_eq.2 norm_iteratedFDeriv_zero

/-- The integrals of the squared derivatives of a linear map applied to a function are bounded by
those of the function. -/
private theorem exists_lintegral_clm_le (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hT : AreBoundedMaps U T) (k : ℕ) : ∃ c : ℝ≥0, ∀ f : ℝ × Coord 3 → F,
      k = 0 ∨ ContDiffOn ℝ ∞ f (univ ×ˢ U) → ∑ j ∈ Finset.range (k + 1), ∫⁻ p in univ ×ˢ C,
        ‖iteratedFDeriv ℝ j (fun q => T q (f q)) p‖ₑ ^ 2 ≤
          c * ∑ j ∈ Finset.range (k + 1), ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2 := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ C) := MeasurableSet.univ.prod hC.measurableSet
  rcases eq_or_ne k 0 with rfl | hk
  · obtain ⟨b, hb⟩ := hT.exists_norm_le hC hCU 0
    refine ⟨b.toNNReal ^ 2, fun f _ => ?_⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, enorm_iteratedFDeriv_zero]
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' hs fun p hp => ?_
    rw [ENNReal.coe_pow, ← mul_pow]
    refine pow_le_pow_left' (((T p).le_opENorm _).trans (mul_le_mul_left ?_ _)) 2
    rw [← enorm_iteratedFDeriv_zero T, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb p hp)
  obtain ⟨c, hc⟩ := exists_norm_iteratedFDeriv_clm_le hU hC hCU hT k
  refine ⟨(k + 1) * c, fun f hf => ?_⟩
  replace hf := hf.resolve_left hk
  have h2 (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ j (fun q => T q (f q)) p‖ₑ ^ 2 ≤
        c * ∑ j ∈ Finset.range (k + 1), ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum' _ fun j _ => aemeasurable_iteratedFDeriv hf (isOpen_univ.prod hU) hs
      (prod_mono_right hCU) j, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' hs fun p hp =>
      hc _ hf j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) p hp
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans_eq ?_
  simp [mul_assoc]

end BoundedMaps

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P Q : BifoldBundle A}

/-- **Maps of the values** are continuous for the weighted Sobolev norms. -/
theorem ActsOnValues.isSectionMap {F : FramePairPath A →ₗ[ℝ] FramePairPath A} (hF : ActsOnValues F)
    (h : ∀ u ∈ testSections P, F u ∈ testSections Q) : IsSectionMap P Q F where
  mem_testSections {u} := h u
  comp_mem_testForms := hF.comp_mem_testForms
  ae_tendsto {φ u} hu i := by
    obtain ⟨T, -, hT⟩ := hF
    filter_upwards [hu i] with p hp
    simp only [hT]
    exact ((T i p).continuous.tendsto _).comp hp
  exists_normSq_le ε k {i C} hC hCi := by
    obtain ⟨T, hT, hF⟩ := hF
    obtain ⟨c, hc⟩ := exists_lintegral_clm_le (A.isOpen_domain i) hC hCi (hT i) k
    refine ⟨c, fun u hu => ?_⟩
    have h1 : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (F u) i q) =
        fun q => T i q (Real.exp (ε * q.1) • valueAt u i q) :=
      funext fun q => by rw [hF, map_smul]
    rw [normSq, h1]
    exact hc _ (hu.imp_right fun hu => contDiffOn_weighted (hu.2.1 i))

/-- Maps of the values act on sections up to null sets. -/
theorem ActsOnValues.sub_mem_nullPaths {F : FramePairPath A → FramePairPath A}
    (hF : ActsOnValues F) {u v : FramePairPath A} (h : u - v ∈ nullPaths A) :
    F u - F v ∈ nullPaths A := fun i => by
  obtain ⟨T, -, hT⟩ := hF
  filter_upwards [h i] with p hp
  change valueAt (F u) i p - valueAt (F v) i p = 0
  rw [hT, hT, ← map_sub]
  exact (congrArg (T i p) hp).trans (map_zero _)

/-- The change of the time by `c`. -/
def shiftEquiv (c : ℝ) : FramePairPath A ≃ₗ[ℝ] FramePairPath A where
  toFun := shift c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := shift (-c)
  left_inv u := funext fun t => congrArg u (by ring)
  right_inv u := funext fun t => congrArg u (by ring)

private theorem isSectionMap_shift (c : ℝ) {F : FramePairPath A →ₗ[ℝ] FramePairPath A}
    (hF : ∀ u, F u = shift c u) : IsSectionMap P P F := by
  have : (volume : Measure (ℝ × Coord 3)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hv (u : FramePairPath A) (i : A.Index) (p : ℝ × Coord 3) :
      valueAt (F u) i p = valueAt u i (p - (c, 0)) := by
    rw [hF]
    simp [valueAt, shift]
  refine ⟨fun hu => hF _ ▸ shift_mem_testSections hu c, fun hq => ?_, fun hu i => ?_,
    fun ε k i C hC hCi => ⟨‖Real.exp (ε * c)‖₊ ^ 2, fun u _ => ?_⟩⟩
  · simp only [hF]
    exact comp_shift_mem_testForms hq c
  · simp only [hv]
    exact (measurePreserving_sub_right volume ((c, 0) : ℝ × Coord 3)).quasiMeasurePreserving.ae
      (hu i)
  · set g : ℝ × Coord 3 → End3 × (Fin 3 → End3) := fun q => Real.exp (ε * q.1) • valueAt u i q
    have h1 : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (F u) i q) =
        fun q => Real.exp (ε * c) • g (q - (c, 0)) := funext fun q => by
      rw [hv, smul_smul, ← Real.exp_add]
      simp only [Prod.fst_sub]
      ring_nf
    simp only [normSq, Finset.mul_sum, h1]
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    have h2 (p : ℝ × Coord 3) :
        ‖iteratedFDeriv ℝ j (fun q => Real.exp (ε * c) • g (q - (c, 0))) p‖ₑ =
          ‖Real.exp (ε * c)‖ₑ * ‖iteratedFDeriv ℝ j g (p - (c, 0))‖ₑ := by
      rw [← iteratedFDeriv_comp_sub, ← enorm_smul]
      exact congrArg _ ((ContinuousLinearEquiv.smulLeft (Units.mk0 _ (Real.exp_ne_zero
        (ε * c)))).iteratedFDeriv_comp_left (f := fun q => g (q - (c, 0))))
    simp only [h2]
    rw [ENNReal.coe_pow, ← enorm_eq_nnnorm, ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_indicator (MeasurableSet.univ.prod hC.measurableSet),
      ← lintegral_indicator (MeasurableSet.univ.prod hC.measurableSet)]
    refine (lintegral_congr fun p => ?_).trans
      (lintegral_sub_right_eq_self _ ((c, 0) : ℝ × Coord 3))
    by_cases hp : p ∈ (univ : Set ℝ) ×ˢ C
    · have hp' : p - (c, 0) ∈ (univ : Set ℝ) ×ˢ C := ⟨mem_univ _, by simpa using hp.2⟩
      rw [indicator_of_mem hp, indicator_of_mem hp', mul_pow]
    · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp ⟨mem_univ _, by simpa using h.2⟩]

/-- **Changes of time** are continuous for the weighted Sobolev norms. -/
theorem isSectionChange_shift (P : BifoldBundle A) (c : ℝ) : IsSectionChange P P (shiftEquiv c) :=
  ⟨isSectionMap_shift c fun _ => rfl, isSectionMap_shift (-c) fun _ => rfl⟩

end FurtherProofs.InstantonKnot.Official
