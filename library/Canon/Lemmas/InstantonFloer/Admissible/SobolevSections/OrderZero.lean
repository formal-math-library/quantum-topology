/-
Operators of order zero on the sections over the cylinder on a closed bifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CylinderOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Operators of order zero over the cylinder

An operator on the sections over the cylinder on a closed bifold has order zero if it commutes with
the functions of the time and does not lose derivatives.  Linear maps of the values at each point
have order zero, and so does the derivative of a holonomy perturbation, which is not local.

## Main definition and results

* `InstantonFloer.Admissible.IsOrderZero`: operators of order zero.
* `InstantonFloer.Admissible.IsOrderZero.add`, `InstantonFloer.Admissible.IsOrderZero.comp`: sums
  and compositions.
* `InstantonFloer.Admissible.isOrderZero_of_valueAt_eq`: linear maps of the values.
* `InstantonFloer.Admissible.IsOrderZero.complexPart`: complex linear parts.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter MeasureTheory
open InstantonWeb
open FurtherProofs.InstantonKnot.Official (aemeasurable_derivs testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {Z Z' : (ℝ → FramePair A) → ℝ → FramePair A}

/-- **The operators of order zero over the cylinder**: linear maps of the smooth sections with
compact support which commute with the functions of the time and which are bounded in the norm of
`L²_k` for each `k`, on the sections that vanish outside of a bounded time. -/
structure IsOrderZero (P : BifoldBundle A) (Z : (ℝ → FramePair A) → ℝ → FramePair A) : Prop where
  mem_testSections : ∀ φ ∈ testSections P, Z φ ∈ testSections P
  isLinearMap : IsLinearMap ℝ fun φ : testSubmodule P => Z φ
  timeMul_eq : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ φ ∈ testSections P,
    Z (timeMul θ φ) = timeMul θ (Z φ)
  exists_le : ∀ K ∈ compactCovers A, ∀ (R : ℝ) (k : ℕ), ∃ c : ℝ≥0, ∀ φ ∈ testSections P,
    (∀ t, R < |t| → φ t = 0) → totalNormSq K 0 k (Z φ) ≤ c * totalNormSq K 0 k φ

namespace IsOrderZero

/-- The support in time is kept. -/
theorem eq_zero (h : IsOrderZero P Z) {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) {R : ℝ}
    (hR : ∀ t, R < |t| → φ t = 0) {t : ℝ} (ht : R < |t|) : Z φ t = 0 := by
  let θ : ContDiffBump t := ⟨(|t| - R) / 2, |t| - R, half_pos (sub_pos.2 ht),
    half_lt_self (sub_pos.2 ht)⟩
  have h1 : timeMul θ φ = 0 := funext fun s => by
    by_cases hs : R < |s|
    · exact (congrArg (θ s • ·) (hR s hs)).trans (smul_zero _)
    · have h2 : |t| - |s| ≤ dist s t := by
        rw [dist_comm]
        exact abs_sub_abs_le_abs_sub t s
      exact (congrArg (· • φ s) (θ.zero_of_le_dist (by linarith))).trans (zero_smul ℝ _)
  have h3 := congrFun (h.timeMul_eq θ θ.contDiff φ hφ) t
  rw [h1] at h3
  have h4 : timeMul θ (Z φ) t = Z φ t :=
    (congrArg (· • Z φ t) (θ.one_of_mem_closedBall (Metric.mem_closedBall_self θ.rIn_pos.le))).trans
      (one_smul ℝ _)
  exact h4.symm.trans (h3.symm.trans (congrFun h.isLinearMap.map_zero t))

/-- **Compositions** of operators of order zero. -/
theorem comp (h : IsOrderZero P Z) (h' : IsOrderZero P Z') : IsOrderZero P (Z ∘ Z') where
  mem_testSections φ hφ := h.mem_testSections _ (h'.mem_testSections φ hφ)
  isLinearMap := ⟨fun φ ψ => by
    have h1 := h.isLinearMap.map_add ⟨_, h'.mem_testSections _ φ.2⟩ ⟨_, h'.mem_testSections _ ψ.2⟩
    exact (congrArg Z (h'.isLinearMap.map_add φ ψ)).trans h1, fun c φ => by
    have h1 := h.isLinearMap.map_smul c ⟨_, h'.mem_testSections _ φ.2⟩
    exact (congrArg Z (h'.isLinearMap.map_smul c φ)).trans h1⟩
  timeMul_eq θ hθ φ hφ := (congrArg Z (h'.timeMul_eq θ hθ φ hφ)).trans
    (h.timeMul_eq θ hθ _ (h'.mem_testSections φ hφ))
  exists_le K hK R k := by
    obtain ⟨c, hc⟩ := h.exists_le K hK R k
    obtain ⟨c', hc'⟩ := h'.exists_le K hK R k
    refine ⟨c * c', fun φ hφ hR => (hc _ (h'.mem_testSections φ hφ) fun t ht =>
      h'.eq_zero hφ hR ht).trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hc' φ hφ hR)

/-- **Sums** of operators of order zero. -/
theorem add (h : IsOrderZero P Z) (h' : IsOrderZero P Z') : IsOrderZero P (Z + Z') where
  mem_testSections φ hφ :=
    (testSubmodule P).add_mem (h.mem_testSections φ hφ) (h'.mem_testSections φ hφ)
  isLinearMap := (h.isLinearMap.mk' _ + h'.isLinearMap.mk' _).isLinear
  timeMul_eq θ hθ φ hφ := by
    rw [Pi.add_apply, Pi.add_apply, map_add, h.timeMul_eq θ hθ φ hφ, h'.timeMul_eq θ hθ φ hφ]
  exists_le K hK R k := by
    obtain ⟨c, hc⟩ := h.exists_le K hK R k
    obtain ⟨c', hc'⟩ := h'.exists_le K hK R k
    refine ⟨2 * (c + c'), fun φ hφ hR => (totalNormSq_add_le hK (h.mem_testSections φ hφ)
      (h'.mem_testSections φ hφ)).trans ?_⟩
    push_cast
    rw [mul_assoc, add_mul]
    exact mul_le_mul' le_rfl (add_le_add (hc φ hφ hR) (hc' φ hφ hR))

end IsOrderZero

section Values

private theorem enorm_sq_eq_ofReal {G : Type*} [NormedAddCommGroup G] (x : G) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The derivatives of the values of a smooth family of linear maps. -/
private theorem exists_enorm_iteratedFDeriv_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {O C : Set E} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    {b : E → F →L[ℝ] G} (hb : ContDiffOn ℝ ∞ b O) (k : ℕ) : ∃ c : ℝ≥0, ∀ f : E → F,
      ContDiffOn ℝ ∞ f O → ∀ p ∈ C, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => b y (f y)) p‖ₑ ^ 2 ≤
          c * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2 := by
  have h1 (i : ℕ) : ∃ B : ℝ, ∀ p ∈ C, ‖iteratedFDerivWithin ℝ i b O p‖ ≤ B :=
    hC.exists_bound_of_continuousOn
      ((hb.continuousOn_iteratedFDerivWithin (mod_cast le_top) hO.uniqueDiffOn).mono hCO)
  choose B hB using h1
  let D : ℝ := 2 ^ k * ∑ i ∈ Finset.range (k + 1), |B i|
  refine ⟨Real.toNNReal (D ^ 2 * (k + 1 : ℕ)), fun f hf p hp j hj => ?_⟩
  let N (i : ℕ) : ℝ := ‖iteratedFDeriv ℝ i f p‖
  have h2 : ‖iteratedFDeriv ℝ j (fun y => b y (f y)) p‖ ≤ D * ∑ i ∈ Finset.range (k + 1), N i := by
    rw [← iteratedFDerivWithin_of_isOpen _ hO (hCO hp)]
    refine (norm_iteratedFDerivWithin_clm_apply hb hf hO.uniqueDiffOn (hCO hp)
      (mod_cast le_top)).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), D * N (j - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [iteratedFDerivWithin_of_isOpen (j - i) hO (hCO hp)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ((hB i p hp).trans ((le_abs_self _).trans
            (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
              (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le (by omega))))))
                (norm_nonneg _) (by positivity)) (norm_nonneg _)
          exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
      _ = D * ∑ i ∈ Finset.range (j + 1), N i := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_range_reflect N (j + 1))
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _) (by positivity)
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1)) (f := N)
  rw [Finset.card_range] at h4
  simp only [enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_)
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (sq_nonneg D)

/-- Sections are given by their values on the charts. -/
private theorem eq_of_valueAt {u v : ℝ → FramePair A}
    (hu : ∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2)
    (hv : ∀ t, P.IsZeroForm (v t).1 ∧ P.IsOneForm (v t).2) {t : ℝ}
    (h : ∀ i, ∀ x ∈ A.domain i, valueAt u i (t, x) = valueAt v i (t, x)) : u t = v t := by
  have key (i x) : valueAt u i (t, x) = valueAt v i (t, x) := by
    by_cases hx : x ∈ A.domain i
    · exact h i x hx
    · exact Prod.ext (((hu t).1.2.1 i x hx).trans ((hv t).1.2.1 i x hx).symm)
        (((hu t).2.2.1 i x hx).trans ((hv t).2.2.1 i x hx).symm)
  exact Prod.ext (funext fun i => funext fun x => congrArg Prod.fst (key i x))
    (funext fun i => funext fun x => congrArg Prod.snd (key i x))

/-- **Linear maps of the values** that depend smoothly on the point have order zero. -/
theorem isOrderZero_of_valueAt_eq {b : A.Index → ℝ × Coord 3 →
      End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3)}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (univ ×ˢ A.domain i))
    (hZ : ∀ φ ∈ testSections P, ∀ t, P.IsZeroForm (Z φ t).1 ∧ P.IsOneForm (Z φ t).2)
    (h : ∀ φ ∈ testSections P, ∀ i (p : ℝ × Coord 3), p.2 ∈ A.domain i →
      valueAt (Z φ) i p = b i p (valueAt φ i p)) : IsOrderZero P Z := by
  have h0 {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) {t : ℝ} (ht : φ t = 0) : Z φ t = 0 :=
    eq_of_valueAt (v := 0) (hZ φ hφ) (fun _ => (GaugeAnalysis.pairForms P).zero_mem) fun i x hx => by
      have h1 : valueAt φ i (t, x) = 0 := by
        rw [valueAt, ht]
        rfl
      rw [h φ hφ i (t, x) hx, h1, map_zero]
      rfl
  have hm (φ) (hφ : φ ∈ testSections P) : Z φ ∈ testSections P := by
    refine ⟨hZ φ hφ, fun i => ?_, hφ.2.2.imp fun R hR t ht => h0 hφ (hR t ht)⟩
    exact ((hb i).clm_apply (hφ.2.1 i)).congr fun p hp => h φ hφ i p hp.2
  refine ⟨hm, ⟨fun φ ψ => ?_, fun c φ => ?_⟩, fun θ hθ φ hφ => ?_, fun K hK R k => ?_⟩
  · refine funext fun t => eq_of_valueAt (hZ _ (φ + ψ).2) (fun t => (GaugeAnalysis.pairForms P).add_mem
      (hZ _ φ.2 t) (hZ _ ψ.2 t)) fun i x hx => ?_
    exact (h _ (φ + ψ).2 i (t, x) hx).trans ((map_add (b i (t, x)) (valueAt φ.1 i (t, x))
      (valueAt ψ.1 i (t, x))).trans (congrArg₂ (· + ·) (h _ φ.2 i (t, x) hx).symm
        (h _ ψ.2 i (t, x) hx).symm))
  · refine funext fun t => eq_of_valueAt (hZ _ (c • φ).2) (fun t => (GaugeAnalysis.pairForms P).smul_mem
      c (hZ _ φ.2 t)) fun i x hx => ?_
    exact (h _ (c • φ).2 i (t, x) hx).trans ((map_smul (b i (t, x)) c (valueAt φ.1 i (t, x))).trans
      (congrArg (c • ·) (h _ φ.2 i (t, x) hx).symm))
  · refine funext fun t => eq_of_valueAt (hZ _ (timeMul_mem_testSections hθ hφ))
      (timeMul_mem_testSections hθ (hm φ hφ)).1 fun i x hx => ?_
    exact (h _ (timeMul_mem_testSections hθ hφ) i (t, x) hx).trans ((map_smul (b i (t, x)) (θ t)
      (valueAt φ i (t, x))).trans (congrArg (θ t • ·) (h _ hφ i (t, x) hx).symm))
  · have key (i) (hi : i ∈ K.1) : ∃ c : ℝ≥0, ∀ φ ∈ testSections P, (∀ t, R < |t| → φ t = 0) →
        normSq 0 k i (K.2 i) (Z φ) ≤ c * normSq 0 k i (K.2 i) φ := by
      obtain ⟨hC, hCi⟩ := hK.1 i hi
      obtain ⟨c, hc⟩ := exists_enorm_iteratedFDeriv_le (isOpen_univ.prod (A.isOpen_domain i))
        ((isCompact_Icc (a := -R) (b := R)).prod hC) (prod_mono (subset_univ _) hCi) (hb i) k
      refine ⟨(k + 1 : ℕ) * c, fun φ hφ hR => ?_⟩
      have h1 (p : ℝ × Coord 3) (hp : p ∈ (univ : Set ℝ) ×ˢ K.2 i) (j) (hj : j ≤ k) :
          ‖iteratedFDeriv ℝ j (valueAt (Z φ) i) p‖ₑ ^ 2 ≤
            c * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (valueAt φ i) p‖ₑ ^ 2 := by
        by_cases ht : |p.1| ≤ R
        · have h2 : valueAt (Z φ) i =ᶠ[𝓝 p] fun q => b i q (valueAt φ i q) := by
            filter_upwards [(isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
              (⟨mem_univ p.1, hCi hp.2⟩ : p ∈ (univ : Set ℝ) ×ˢ A.domain i)] with q hq
            exact h φ hφ i q hq.2
          rw [(h2.iteratedFDeriv ℝ j).self_of_nhds]
          exact hc _ (hφ.2.1 i) p ⟨abs_le.1 ht, hp.2⟩ j hj
        · have h2 : valueAt (Z φ) i =ᶠ[𝓝 p] 0 := by
            filter_upwards [continuousAt_fst.preimage_mem_nhds
              ((isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 ht))] with q hq
            have h3 := h0 hφ (hR q.1 hq)
            rw [valueAt, h3]
            rfl
          rw [(h2.iteratedFDeriv ℝ j).self_of_nhds]
          simp
      simp only [normSq, zero_mul, Real.exp_zero, one_smul]
      have h2 := fun j => aemeasurable_derivs (ε := 0) (hφ.2.1 i) hC hCi j
      simp only [zero_mul, Real.exp_zero, one_smul] at h2
      refine (Finset.sum_le_card_nsmul _ _ (c * ∑ j ∈ Finset.range (k + 1), ∫⁻ p in univ ×ˢ K.2 i,
        ‖iteratedFDeriv ℝ j (valueAt φ i) p‖ₑ ^ 2) fun j hj => ?_).trans_eq ?_
      · rw [← lintegral_finsetSum' _ fun j _ => h2 j, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet) fun p hp =>
          h1 p hp j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      · rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        push_cast
        rfl
    choose! c hc using key
    refine ⟨∑ i ∈ K.1, c i, fun φ hφ hR => ?_⟩
    rw [totalNormSq, totalNormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hc i hi φ hφ hR).trans (mul_le_mul'
      (mod_cast Finset.single_le_sum (f := c) (fun _ _ => zero_le) hi) le_rfl)

end Values

/-- **Multiples** of operators of order zero. -/
theorem IsOrderZero.smul (c : ℝ) (h : IsOrderZero P Z) : IsOrderZero P (c • Z) :=
  (isOrderZero_of_valueAt_eq (Z := (c • ·)) (b := fun _ _ => c • .id ℝ _)
    (fun _ => contDiffOn_const) (fun _ hφ t => (GaugeAnalysis.pairForms P).smul_mem c (hφ.1 t))
      fun _ _ _ _ _ => rfl).comp h

/-- **The complex linear part** of an operator of order zero. -/
theorem IsOrderZero.complexPart (h : IsOrderZero P Z) (h' : IsOrderZero P Z') :
    IsOrderZero P ((2 : ℝ)⁻¹ • (Z - Z' ∘ Z ∘ Z')) := by
  have h1 : Z - Z' ∘ Z ∘ Z' = Z + (-1 : ℝ) • (Z' ∘ Z ∘ Z') := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h1]
  exact (h.add ((h'.comp (h.comp h')).smul (-1))).smul 2⁻¹

end InstantonFloer.Admissible
