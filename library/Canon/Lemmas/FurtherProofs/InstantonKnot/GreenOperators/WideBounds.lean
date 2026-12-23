/-
Bounds for functions on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths

/-!
# Bounds for functions on a wide strip

Let `D` be an operator on a wide strip, with walls in the thin layers off `[0, 1] × ℝ` which move
slowly. For smooth functions `a` that are real on the edges we bound the derivative in the time, the
weight of the walls and the part of `a` in the layers by the energy `‖D a‖² + ‖a‖²`. The bounds do
not depend on the walls.

## Main results

* `FloerAnalysis.exists_integral_timeDeriv_le`: derivatives in the time, and the layers.
* `FloerAnalysis.exists_integral_wall_le`: the weight of the walls.
-/

open MeasureTheory Set Complex
open scoped BoundedContinuousFunction RealInnerProductSpace ContDiff
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ} {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {a f : ℂ → EuclideanSpace ℂ (Fin d)}
  {u : SquarePaths (IntervalFunctions d α β)}

/-- The norm of a path given by a function on the plane. -/
theorem IsPlanePath.norm_sq_eq (hu : IsPlanePath f u) (hf : AEStronglyMeasurable f) :
    ‖u‖ ^ 2 = ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖f z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hu.inner_eq hu hf hf]
  simp only [real_inner_self_eq_norm_sq]

/-- The operator on the wide strip gives measurable functions. -/
theorem aestronglyMeasurable_wideOperator (S m c) (ha : ContDiff ℝ ∞ a) :
    AEStronglyMeasurable (wideOperator (d := d) S m c a) := by
  have h1 : Continuous fun z => fderiv ℝ a z := ha.continuous_fderiv (by simp)
  have h2 : StronglyMeasurable fun z : ℂ => wideField S m c z :=
    ((Continuous.stronglyMeasurable (by fun_prop)).indicator
      (measurableSet_Icc.preimage measurable_re)).add (Continuous.stronglyMeasurable (by fun_prop))
  exact ((h1.clm_apply continuous_const).sub
    ((h1.clm_apply continuous_const).const_smul I)).aestronglyMeasurable.add
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
        ).aestronglyMeasurable_comp₂ h2.aestronglyMeasurable ha.continuous.aestronglyMeasurable)

/-- The squares of the values of the operator on the wide strip are integrable. -/
theorem integrable_norm_wideOperator_sq (S m c) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    Integrable fun z => ‖wideOperator (d := d) S m c a z‖ ^ 2 := by
  have h1 : Continuous fun z => fderiv ℝ a z := ha.continuous_fderiv (by simp)
  let g (z : ℂ) : ℝ := 2 * ‖fderiv ℝ a z‖ + (‖S‖ + ‖wallField m c‖) * ‖a z‖
  have h2 : Integrable fun z => g z ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact (hac.fderiv ℝ |>.union hac) fun z hz => ?_
    by_contra h3
    rw [mem_union, not_or] at h3
    exact hz (by simp [g, image_eq_zero_of_notMem_tsupport h3.1,
      image_eq_zero_of_notMem_tsupport h3.2])
  refine h2.mono' ((aestronglyMeasurable_wideOperator S m c ha).norm.pow 2) (.of_forall fun z => ?_)
  rw [norm_pow, norm_norm]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) 2
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_I, one_mul, two_mul]
    exact add_le_add ((fderiv ℝ a z).le_of_opNorm_le_of_le le_rfl norm_I.le |>.trans_eq (mul_one _))
      ((fderiv ℝ a z).le_of_opNorm_le_of_le le_rfl norm_one.le |>.trans_eq (mul_one _))
  · refine ContinuousLinearMap.le_of_opNorm_le _ ((norm_add_le _ _).trans (add_le_add ?_ ?_)) _
    · exact (norm_indicator_le_norm_self _ z).trans (S.norm_coe_le_norm _)
    · exact (wallField m c).norm_coe_le_norm _

/-- The potential on the wide strip is bounded. -/
theorem norm_pageStripTerm_le (hαβ : 1 ≤ β - α) (t : ℝ) : ‖pageStripTerm α β S t‖ ≤ ‖S‖ + 2 := by
  refine (BoundedContinuousFunction.norm_coe_le_norm _ t).trans
    ((BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans ?_)
  refine add_le_add_right ?_ _
  rw [intervalMass, abs_of_nonneg (div_nonneg Real.pi_pos.le (by linarith)),
    div_le_iff₀ (by linarith)]
  linarith [Real.pi_le_four]

private theorem le_add_of_sq_add_sq_le {p q x z C D f v : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : 0 ≤ f) (hv : 0 ≤ v) (hq : 0 ≤ q) (hx : x = C * v) (hqf : q ≤ f + D * v)
    (h : 2 * p ^ 2 + z ^ 2 ≤ 2 * q ^ 2 + x ^ 2) :
    p ≤ f + (2 * D + C + 2) * v ∧ z ≤ (2 * D + C + 2) * (f + v) := by
  have hx0 : 0 ≤ x := hx ▸ mul_nonneg hC hv
  have h1 := mul_nonneg hq hx0
  have h2 : p ≤ q + x :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg z, sq_nonneg x]) (add_nonneg hq hx0)
  have h3 : z ≤ 2 * q + x :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg p, sq_nonneg q]) (by positivity)
  have h4 := mul_nonneg hD hv
  have h5 := mul_nonneg hD hf
  have h6 := mul_nonneg hC hf
  exact ⟨by linarith, by linarith⟩

/-- **The energy** of the equation on a wide strip. -/
private theorem exists_energy_le (d : ℕ) {K κ : ℝ} (A : ℝ) (hK : 0 < K) (hκ : 0 < κ) :
    ∃ C > 0, ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {u u' y f : SquarePaths (IntervalFunctions d α β)}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A →
      IsTimeDeriv u u' → (intervalInverse α β).compLpL 2 volume y = u →
        u' + (y + fibreMul volume 2
          (sliceTerm α β (wallField m c) + pageStripTerm α β S) u) = f →
        ‖u'‖ ≤ ‖f‖ + C * ‖u‖ ∧
          ‖y + fibreMul volume 2 (sliceTerm α β (wallField m c)) u‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC, h⟩ := exists_isSlowTerm d hK hκ
  obtain ⟨L₀, hL₀, h⟩ := h 1 one_pos
  refine ⟨2 * (|A| + 2) + C + 2, by positivity, L₀, hL₀,
    fun {r L α β B m m' c c' S u u' y f} hr hL hα hβ hw hS hd hy hf => ?_⟩
  have h1 := h hr hL hα hβ hw 1 (by simp)
  rw [one_smul, one_smul] at h1
  have h2 := h1.norm_sq_add_le
    (isSymmetric_intervalInverse (show α < β by linarith [hα.2, hβ.1]) subset_rfl) hd hy (one_mul 1)
  rw [one_smul] at h2
  refine le_add_of_sq_add_sq_le hC.le (by positivity) (norm_nonneg f) (norm_nonneg u)
    (norm_nonneg _) rfl ?_ h2
  have h4 : u' + (y + fibreMul volume 2 (sliceTerm α β (wallField m c)) u) =
      f - fibreMul volume 2 (pageStripTerm α β S) u := by
    rw [← hf, map_add, add_apply]
    abel
  rw [h4]
  refine (norm_sub_le _ _).trans (add_le_add_right (norm_fibreMul_le (fun t => ?_) u) _)
  exact (norm_pageStripTerm_le (by linarith [hα.2, hβ.1]) t).trans
    (add_le_add_left (hS.trans (le_abs_self A)) 2)

/-- The energy of a function on the wide strip, in terms of paths. -/
private theorem integral_add_eq {v : SquarePaths (IntervalFunctions d α β)}
    (ha : IsStripTest α β a) (hu : IsPlanePath a u) (hv : IsPlanePath (wideOperator S m c a) v) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) =
      ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
  have h1 : Integrable fun z => ‖a z‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (ha.contDiff.continuous.norm.pow 2) ?_
    exact ha.hasCompactSupport.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)
  rw [integral_add (integrable_norm_wideOperator_sq S m c ha.contDiff
      ha.hasCompactSupport).integrableOn h1.integrableOn,
    hu.norm_sq_eq ha.contDiff.continuous.aestronglyMeasurable,
    hv.norm_sq_eq (aestronglyMeasurable_wideOperator S m c ha.contDiff)]

/-- The part of a path off the unit interval. -/
private theorem IsPlanePath.sub_changeInterval (hu : IsPlanePath f u) :
    IsPlanePath ({z : ℂ | z.re ∈ Icc 0 1}ᶜ.indicator f)
      (u - (changeInterval 0 1 α β).compLpL 2 volume
        ((changeInterval α β 0 1).compLpL 2 volume u)) := by
  filter_upwards [hu, Lp.coeFn_sub u ((changeInterval 0 1 α β).compLpL 2 volume
    ((changeInterval α β 0 1).compLpL 2 volume u)),
    (changeInterval 0 1 α β).coeFn_compLpL (p := 2) ((changeInterval α β 0 1).compLpL 2 volume u),
    (changeInterval α β 0 1).coeFn_compLpL (p := 2) u] with t h1 h2 h3 h4
  rw [h2, Pi.sub_apply, h3, h4]
  filter_upwards [h1, Lp.coeFn_sub (u t) (changeInterval 0 1 α β (changeInterval α β 0 1 (u t))),
    coeFn_changeInterval (α := α) (β := β) (changeInterval α β 0 1 (u t)),
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).1
      (coeFn_changeInterval (α := 0) (β := 1) (u t))), ae_restrict_mem measurableSet_Icc]
    with s h5 h6 h7 h8 hs
  rw [h6, Pi.sub_apply, h7]
  by_cases h9 : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem h9, h8 h9, indicator_of_mem hs, sub_self, indicator_of_notMem]
    simpa using h9
  · rw [indicator_of_notMem h9, sub_zero, h5, indicator_of_mem]
    simpa using h9

/-- **Derivatives in the time** on a wide strip, and functions in its layers. -/
theorem exists_integral_timeDeriv_le (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ C, 0 ≤ C ∧ ∀ ε > 0, ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ}
      {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {a : ℂ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A → IsStripTest α β a →
        √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ a z I‖ ^ 2) ≤
          √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖wideOperator S m c a z‖ ^ 2) +
            C * √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z‖ ^ 2) ∧
        ∫ z in {z : ℂ | z.re ∈ Icc α β \ Icc 0 1}, ‖a z‖ ^ 2 ≤
          ε * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) := by
  obtain ⟨C, hC, L₁, hL₁, h⟩ := exists_energy_le d A hK hκ
  obtain ⟨_, h'⟩ := exists_norm_timeDeriv_le d hK hκ (show 0 ≤ A + 2 by positivity)
  refine ⟨C, hC.le, fun ε hε => ?_⟩
  obtain ⟨L₂, hL₂, h'⟩ := h' (√(ε / 2)) (by positivity)
  refine ⟨min L₁ L₂, lt_min hL₁ hL₂, fun {r L α β B m m' c c' S a} hr hL hα hβ hw hS ha => ?_⟩
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  obtain ⟨u, u', y, hu, hu', hy, hd, hG⟩ := ha.exists_path hαβ
  have hf := isPlanePath_wideOperator hα.2 hβ.1 hu hu' hy (S := S) (m := m) (c := c)
  have h1 := (h hr (hL.trans (min_le_left _ _)) hα hβ hw hS hd hG rfl).1
  have h2 := (h' hr (hL.trans (min_le_right _ _)) hα hβ hw (fun t =>
    (norm_pageStripTerm_le (by linarith [hα.2, hβ.1]) t).trans (add_le_add_left hS 2)) hd hG
      (one_mul 1)).2
  rw [one_smul] at h2
  have h3 := hf.norm_sq_eq (aestronglyMeasurable_wideOperator S m c ha.contDiff)
  have h4 := hu.norm_sq_eq ha.contDiff.continuous.aestronglyMeasurable
  have h5 := hu'.norm_sq_eq ((ha.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const).aestronglyMeasurable
  have hm : MeasurableSet {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} := measurableSet_Icc.preimage measurable_re
  have h6 := hu.sub_changeInterval.norm_sq_eq
    (ha.contDiff.continuous.aestronglyMeasurable.indicator hm.compl)
  have h7 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖{z : ℂ | z.re ∈ Icc 0 1}ᶜ.indicator a z‖ ^ 2 =
      ∫ z in {z : ℂ | z.re ∈ Icc α β \ Icc 0 1}, ‖a z‖ ^ 2 := by
    have h8 (z : ℂ) : ‖{z : ℂ | z.re ∈ Icc 0 1}ᶜ.indicator a z‖ ^ 2 =
        {z : ℂ | z.re ∈ Icc 0 1}ᶜ.indicator (fun z => ‖a z‖ ^ 2) z := by
      by_cases h9 : z ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1}ᶜ
      · rw [indicator_of_mem h9, indicator_of_mem h9]
      · rw [indicator_of_notMem h9, indicator_of_notMem h9, norm_zero, zero_pow two_ne_zero]
    simp only [h8]
    exact setIntegral_indicator hm.compl
  rw [integral_add_eq ha hu hf, ← h5, ← h3, ← h4, ← h7, ← h6, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine ⟨h1, (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (add_sq_le (a := ‖_‖)) (by positivity)).trans_eq (by ring)

/-- The linear maps with the sizes of the coefficients of walls on the diagonal. -/
private def wallWeight (m : Fin d → ℝ × ℝ →ᵇ ℝ) :
    ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  .ofNormedAddCommGroup (fun p => ∑ j, |m j p| • (((EuclideanSpace.proj j :
      EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).smulRight (EuclideanSpace.single j 1)).restrictScalars ℝ))
    (by fun_prop) (∑ j, ‖m j‖ * ‖((EuclideanSpace.proj j :
      EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).smulRight (EuclideanSpace.single j 1)).restrictScalars ℝ‖)
    fun p => norm_sum_le_of_le _ fun j _ => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_norm _).trans_le ((m j).norm_coe_le_norm p))
        (norm_nonneg _))

private theorem wallWeight_eq_zero {p : ℝ × ℝ} (h : ∀ j, m j p = 0) : wallWeight m p = 0 := by
  simp [wallWeight, h]

private theorem inner_wallWeight (m : Fin d → ℝ × ℝ →ᵇ ℝ) (p : ℝ × ℝ)
    (a : EuclideanSpace ℂ (Fin d)) : ⟪a, wallWeight m p a⟫ = ∑ j, |m j p| * ‖a j‖ ^ 2 := by
  have h1 : wallWeight m p a = ∑ j, |m j p| • a j • EuclideanSpace.single j (1 : ℂ) := by
    simp [wallWeight]
  rw [h1, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, PiLp.inner_apply, Finset.sum_eq_single j]
  · rw [PiLp.smul_apply, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one,
      real_inner_self_eq_norm_sq]
  · intro i _ hi
    simp [hi]
  · simp

private theorem isPlanePath_wallWeight (m : Fin d → ℝ × ℝ →ᵇ ℝ) (hu : IsPlanePath f u) :
    IsPlanePath (fun z => wallWeight m (z.re, z.im) (f z))
      (fibreMul volume 2 (sliceTerm α β (wallWeight m)) u) := by
  filter_upwards [hu, coeFn_fibreMul (sliceTerm α β (wallWeight m)) u] with t h1 h2
  rw [h2, sliceTerm_apply]
  filter_upwards [h1, coeFn_fibreMul (timeSlice (wallWeight m) t) (u t)] with s h3 h4
  rw [h4, h3, timeSlice_apply]

/-- **The weight of the walls** on a wide strip is bounded by the energy. -/
theorem exists_integral_wall_le (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    ∃ C, ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {a : ℂ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A → IsStripTest α β a →
        ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, |m j (z.re, z.im)| * ‖a z j‖ ^ 2 ≤
          C * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) := by
  obtain ⟨C, hC, L₁, hL₁, h⟩ := exists_energy_le d A hK hκ
  obtain ⟨C', hC', h'⟩ := exists_wall_le d hK
  refine ⟨C' * (4 * C ^ 2 + 1), min L₁ 1, lt_min hL₁ one_pos,
    fun {r L α β B m m' c c' S a} hr hL hα hβ hw hS ha => ?_⟩
  obtain ⟨u, u', y, hu, hu', hy, hd, hG⟩ := ha.exists_path (by linarith [hα.2, hβ.1])
  have hf := isPlanePath_wideOperator hα.2 hβ.1 hu hu' hy (S := S) (m := m) (c := c)
  have h1 := (h hr (hL.trans (min_le_left _ _)) hα hβ hw hS hd hG rfl).2
  have h2 := hu.inner_eq (isPlanePath_wallWeight m hu)
    ha.contDiff.continuous.aestronglyMeasurable (((wallWeight m).continuous.comp
      (by fun_prop)).clm_apply ha.contDiff.continuous).aestronglyMeasurable
  simp only [inner_wallWeight] at h2
  rw [integral_add_eq ha hu hf, ← h2, L2.inner_def]
  set x := u' + (y + fibreMul volume 2 (sliceTerm α β (wallField m c) + pageStripTerm α β S) u)
  set z := y + fibreMul volume 2 (sliceTerm α β (wallField m c)) u with hz
  have h3 : ∀ᵐ t, ⟪u t, fibreMul volume 2 (sliceTerm α β (wallWeight m)) u t⟫ ≤
      C' * (2 * ‖z t‖ ^ 2 + ‖u t‖ ^ 2) := by
    filter_upwards [coeFn_fibreMul (sliceTerm α β (wallWeight m)) u,
      coeFn_fibreMul (sliceTerm α β (wallField m c)) u,
      Lp.coeFn_add y (fibreMul volume 2 (sliceTerm α β (wallField m c)) u),
      (hG ▸ (intervalInverse α β).coeFn_compLpL (p := 2) y : u =ᵐ[volume] _)] with t h3 h4 h5 h6
    have h7 := (h' (W := timeSlice (wallField m c) t) hr (hL.trans (min_le_right _ _)) hα hβ
      (fun j => (hw j).isThinWall t) (fun _ _ => rfl) (y t)).2 1 ⟨one_pos, le_rfl⟩
        (timeSlice (wallWeight m) t) (fun s hs => ?_) fun s hs a => ?_
    · rw [h3, h5, Pi.add_apply, h4, h6]
      refine (le_abs_self _).trans (h7.trans (mul_le_mul_of_nonneg_left ?_ hC'.le))
      rw [inv_one, one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (by linarith [hL.trans (min_le_right _ _)]) (sq_nonneg _)) _
    · exact wallWeight_eq_zero fun j => (((hw j).isThinWall t).page hs).1
    · have h8 (j : Fin d) : 0 ≤ (B j).indicator (fun _ => K / r) s :=
        indicator_nonneg (fun _ _ => by positivity) s
      rw [timeSlice_apply, inner_wallWeight,
        abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (h8 j)) (sq_nonneg _)
  have h4 (v : SquarePaths (IntervalFunctions d α β)) : Integrable fun t => ‖v t‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
  have h5 (v : SquarePaths (IntervalFunctions d α β)) : ∫ t, ‖v t‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  refine (integral_mono_ae (L2.integrable_inner _ _)
    ((((h4 z).const_mul 2).add (h4 u)).const_mul C') h3).trans ?_
  rw [integral_const_mul, integral_add' ((h4 z).const_mul 2) (h4 u), integral_const_mul, h5, h5,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC'.le
  have h6 := (pow_le_pow_left₀ (norm_nonneg z) h1 2).trans_eq (mul_pow _ _ _)
  have h7 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖x‖) (b := ‖u‖)) (sq_nonneg C)
  nlinarith [sq_nonneg ‖x‖]

end FloerAnalysis
