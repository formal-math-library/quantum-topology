/-
The sign of the scalar part of an evolution equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ScalarPart
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# The sign of the scalar part of an evolution equation

Let `σ` be a path of unit sections over the slice of a cylinder, and let an evolution equation for
sections over the cylinder be a scalar equation `ν' + l ν = η` for their parts `ν` in the direction
of `σ`.  If `l` is positive at early times and `η` is not negative, then `ν` is not negative.  So
`ν` is zero if `η` is.

## Main results

* `FurtherProofs.InstantonKnot.inner_jetValue_nonneg`: the products of `ν` with non-negative
  functions.
* `FurtherProofs.InstantonKnot.evolution_add_eq_zero`: solutions without right side solve the
  equations with other coefficients `l`.
-/

open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace
open Filter MeasureTheory Set UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Scalar

variable {a l χ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hl : ∀ᶠ t in atBot, ε ≤ l t)

include hε hl

/-- Solutions of `a' = l a` decay at early times if `l` is positive there. -/
private theorem memLp_of_hasDerivAt (ha : ∀ t, HasDerivAt a (l t * a t - χ t) t)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ᶠ t in atTop, a t = 0) (hχ : ∀ᶠ t in atBot, χ t = 0) :
    MemLp a 2 volume := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  rw [memLp_two_iff_integrable_sq hac.aestronglyMeasurable]
  obtain ⟨R, hR⟩ := eventually_atBot.1 (hχ.and hl)
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.exp (-(ε * t)) * a t)
      (Real.exp (-(ε * t)) * ((l t - ε) * a t - χ t)) t := by
    refine ((hasDerivAt_const_mul ε).neg.exp.mul (ha t)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have h2 : MonotoneOn (fun t => Real.exp (-(ε * t)) * a t) (Iic R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic R)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt)
      (fun t _ => (h1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    obtain ⟨h3, h4⟩ := hR t (interior_subset (s := Iic R) ht)
    rw [(h1 t).deriv, h3, sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 h4) (ha0 t))
  refine (hac.pow 2).locallyIntegrable.integrable_of_isBigO_atBot_atTop
    (g := fun t => Real.exp (2 * ε * t)) (g' := fun _ => 0) ?_ ?_ ?_ ?_
  · refine .of_bound ((Real.exp (-(ε * R)) * a R) ^ 2) ?_
    filter_upwards [Iic_mem_atBot R] with t ht
    have h3 := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (ha0 t)) (h2 ht self_mem_Iic ht) 2
    have h4 : a t ^ 2 = (Real.exp (-(ε * t)) * a t) ^ 2 * Real.exp (2 * ε * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
      ring_nf
      simp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg (sq_nonneg (a t)), h4]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  · exact ⟨Iic 0, Iic_mem_atBot 0, integrableOn_exp_mul_Iic (by positivity) 0⟩
  · refine (Asymptotics.isBigO_zero _ _).congr' (ha1.mono fun t ht => ?_) .rfl
    simp [ht]
  · exact ⟨univ, univ_mem, integrableOn_zero⟩

/-- Non-negative solutions of the adjoint equation `l a - a' = χ`. -/
private theorem exists_hasDerivAt (hlc : Continuous l) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) :
    ∃ a : ℝ → ℝ, (∀ t, HasDerivAt a (l t * a t - χ t) t) ∧ (∀ t, 0 ≤ a t) ∧ MemLp a 2 volume := by
  obtain ⟨C, hC⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  have h0 (t : ℝ) (ht : |C| < |t|) : χ t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have h1 := mem_closedBall_zero_iff.1 (hC h)
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans (le_abs_self C)).not_gt ht
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, l s
  have hA (t : ℝ) : HasDerivAt A (l t) t :=
    intervalIntegral.integral_hasDerivAt_right (hlc.intervalIntegrable _ _)
      hlc.aestronglyMeasurable.stronglyMeasurableAtFilter hlc.continuousAt
  set g : ℝ → ℝ := fun t => ∫ s in t..(|C| + 1), Real.exp (-A s) * χ s
  have hA' : Continuous fun t => Real.exp (-A t) * χ t :=
    (continuous_iff_continuousAt.2 fun t => (hA t).continuousAt).neg.rexp.mul hχ
  have hg (t : ℝ) : HasDerivAt g (-(Real.exp (-A t) * χ t)) t :=
    intervalIntegral.integral_hasDerivAt_left (hA'.intervalIntegrable _ _)
      hA'.aestronglyMeasurable.stronglyMeasurableAtFilter hA'.continuousAt
  have hg0 (t : ℝ) (ht : |C| + 1 ≤ t) : g t = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => by
      rw [uIcc_of_ge ht] at hs
      simp only [h0 s ((lt_add_one _).trans_le (hs.1.trans (le_abs_self s))), mul_zero]).trans
        intervalIntegral.integral_zero
  have ha (t : ℝ) : HasDerivAt (fun t => Real.exp (A t) * g t)
      (l t * (Real.exp (A t) * g t) - χ t) t := by
    refine ((hA t).exp.mul (hg t)).congr_deriv ?_
    rw [mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  have ha0 (t : ℝ) : 0 ≤ Real.exp (A t) * g t := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    rcases le_total t (|C| + 1) with h | h
    · exact intervalIntegral.integral_nonneg h fun s _ =>
        mul_nonneg (Real.exp_pos _).le (hχ0 s)
    · exact (hg0 t h).ge
  refine ⟨_, ha, ha0, memLp_of_hasDerivAt hε hl ha ha0 ?_ ?_⟩
  · filter_upwards [Ici_mem_atTop (|C| + 1)] with t ht
    rw [hg0 t ht, mul_zero]
  · filter_upwards [Iic_mem_atBot (-(|C| + 1))] with t ht
    exact h0 t (by linarith [neg_le_abs t, mem_Iic.1 ht])

end Scalar

/-- Multiples of the projection to a vector, on the completion. -/
private theorem apply_eq_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {w : S}
    {P : Completion S →L[ℝ] Completion S} {m : ℝ}
    (hP : ∀ v : S, P v = (m * ⟪w, v⟫) • (w : Completion S)) (x : Completion S) :
    P x = (m * ⟪(w : Completion S), x⟫) • (w : Completion S) := by
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [hP, Completion.inner_coe]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {σ : ℝ × N → V}
  (hσ : F.cylinder.IsSmooth σ) {l : ℝ → ℝ}
  (hB : ∀ t (v : SmoothSection F), ⟪(hσ.path t : Completion (SmoothSection F)),
    h.operator v + B t v⟫ = l t * ⟪hσ.path t, v⟫ + ⟪hσ.cylinder_deriv_zero.path t, v⟫)
  (hl : Continuous l)

include hs hcl hB hl

section Product

variable {χ : ℝ → ℝ} (hχ : Continuous χ) {f : Lp V 2 T.cylinder.volume}
  (hf : F.sliceEquiv f =ᵐ[volume] fun t => χ t • (hσ.path t : Completion (SmoothSection F)))

include hχ hf

/-- Solutions of the adjoint equation, as multiples of `σ`. -/
private theorem inner_evolution_eq {a : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (l t * a t - χ t) t)
    {g : Lp V 2 T.cylinder.volume}
    (hg : F.sliceEquiv g =ᵐ[volume] fun t => a t • (hσ.path t : Completion (SmoothSection F)))
    (J : F.cylinder.jets) : ⟪g, F.evolution β B J⟫ = ⟪f, F.cylinder.jetValue J⟫ := by
  refine MetricBundle.jets_induction (P := fun J => ⟪g, F.evolution β B J⟫ =
    ⟪f, F.cylinder.jetValue J⟫) (isClosed_eq (by fun_prop) (by fun_prop)) (fun J u hu hJ => ?_) J
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have h1 (t : ℝ) := (hσ.hasDerivAt_path t).inner ℝ (hJ.isSmooth.hasDerivAt_path t)
  set ν : ℝ → ℝ := fun t => ⟪hσ.path t, hJ.isSmooth.path t⟫
  set ν' : ℝ → ℝ := fun t => ⟪hσ.path t, hJ.isSmooth.cylinder_deriv_zero.path t⟫ +
    ⟪hσ.cylinder_deriv_zero.path t, hJ.isSmooth.path t⟫
  have hν : Continuous ν := hσ.continuous_path.inner hJ.isSmooth.continuous_path
  have hν' : Continuous ν' :=
    (hσ.continuous_path.inner hJ.isSmooth.cylinder_deriv_zero.continuous_path).add
      (hσ.cylinder_deriv_zero.continuous_path.inner hJ.isSmooth.continuous_path)
  have hνc : HasCompactSupport ν := (hJ.isSmooth.hasCompactSupport_path hu).mono fun t ht h0 =>
    ht (by simp [ν, show hJ.isSmooth.path t = 0 from h0])
  have i1 : Integrable fun t => a t * ν' t := (hac.mul hν').integrable_of_hasCompactSupport
    ((funext fun t => (h1 t).deriv : deriv ν = ν') ▸ hνc.deriv).mul_left
  have i2 : Integrable fun t => (l t * a t - χ t) * ν t :=
    (((hl.mul hac).sub hχ).mul hν).integrable_of_hasCompactSupport hνc.mul_left
  have i3 : Integrable fun t => χ t * ν t :=
    (hχ.mul hν).integrable_of_hasCompactSupport hνc.mul_left
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => ha t) (fun t _ => h1 t)
    i1 i2 ((hac.mul hν).integrable_of_hasCompactSupport hνc.mul_left)
  have h3 : ⟪g, F.evolution β B J⟫ =
      ∫ t, a t * ν' t + ((l t * a t - χ t) * ν t + χ t * ν t) := by
    rw [← F.sliceEquiv.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg, h.coeFn_sliceEquiv_evolution (B := B) hs hcl hJ] with t h3 h4
    have h5 := hB t (hJ.isSmooth.path t)
    rw [inner_add_right, Completion.inner_coe] at h5
    rw [h3, h4, real_inner_smul_left, inner_add_right, Completion.inner_coe, inner_add_right]
    linear_combination a t * h5
  have h4 : F.sliceEquiv (F.cylinder.jetValue J) =ᵐ[volume] fun t =>
      (hJ.isSmooth.path t : Completion (SmoothSection F)) :=
    hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq
  have h5 : ⟪f, F.cylinder.jetValue J⟫ = ∫ t, χ t * ν t := by
    rw [← F.sliceEquiv.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf, h4] with t h5 h6
    rw [h5, h6, real_inner_smul_left, Completion.inner_coe]
  rw [h3, h5, integral_add i1, integral_add i2 i3, h2, neg_add_cancel_left]
  exact i2.add i3

/-- **The part of a section in the direction of `σ` is not negative** if the right side of its
scalar equation is not, and if the coefficient is positive at early times. -/
theorem inner_jetValue_nonneg (hσ1 : ∀ t, ‖hσ.path t‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hl' : ∀ᶠ t in atBot, ε ≤ l t) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    {J : F.cylinder.jets} {η : ℝ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hJ : F.sliceEquiv (F.evolution β B J) =ᵐ[volume] fun t =>
      η t • (hσ.path t : Completion (SmoothSection F))) : 0 ≤ ⟪f, F.cylinder.jetValue J⟫ := by
  obtain ⟨a, ha, ha0, haL⟩ := exists_hasDerivAt hε hl' hl hχ hχc hχ0
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have h1 : MemLp (fun t => a t • (hσ.path t : Completion (SmoothSection F))) 2 volume := by
    refine haL.of_le (hac.smul ((Completion.continuous_coe _).comp
      hσ.continuous_path)).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_smul, Completion.norm_coe, hσ1, mul_one]
  have h2 := inner_evolution_eq h hs hcl hσ hB hl hχ hf ha (g := F.sliceEquiv.symm (h1.toLp _))
    (by rw [F.sliceEquiv.apply_symm_apply]; exact h1.coeFn_toLp) J
  rw [← h2, ← F.sliceEquiv.inner_map_map, F.sliceEquiv.apply_symm_apply, L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h1.coeFn_toLp, hJ] with t h3 h4
  rw [h3, h4, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_nonneg (ha0 t) (mul_nonneg (hη t) (sq_nonneg _))

end Product

/-- The part of a solution without right side has no product with non-negative functions. -/
private theorem integral_mul_eq_zero (hσ1 : ∀ t, ‖hσ.path t‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hl' : ∀ᶠ t in atBot, ε ≤ l t) {J : F.cylinder.jets} (hJ : F.evolution β B J = 0) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) :
    ∫ t, χ t * ⟪(hσ.path t : Completion (SmoothSection F)),
      F.sliceEquiv (F.cylinder.jetValue J) t⟫ = 0 := by
  have h1 : MemLp (fun t => χ t • (hσ.path t : Completion (SmoothSection F))) 2 volume :=
    (hχ.smul ((Completion.continuous_coe _).comp
      hσ.continuous_path)).memLp_of_hasCompactSupport hχc.smul_right
  have h2 := F.sliceEquiv.apply_symm_apply (h1.toLp _)
  have h3 (v : F.cylinder.jets) (hv : F.evolution β B v = 0) :=
    inner_jetValue_nonneg h hs hcl hσ hB hl hχ (f := F.sliceEquiv.symm (h1.toLp _))
      (by rw [h2]; exact h1.coeFn_toLp) hσ1 hε hl' hχc hχ0 (J := v) (η := fun _ => 0)
      (fun _ => le_rfl) (by
        rw [hv, map_zero]
        filter_upwards [Lp.coeFn_zero (Completion (SmoothSection F)) 2 (volume : Measure ℝ)]
          with t ht
        rw [ht, zero_smul]
        rfl)
  have h4 := h3 J hJ
  have h5 := h3 (-J) (by rw [map_neg, hJ, neg_zero])
  rw [map_neg, inner_neg_right, neg_nonneg] at h5
  have h6 := h5.antisymm h4
  rw [← F.sliceEquiv.inner_map_map, h2, L2.inner_def] at h6
  rw [← h6]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with t ht
  rw [ht, real_inner_smul_left]

/-- Solutions without right side have no part in the direction of `σ`, if the coefficient of their
scalar equation is positive at early times. -/
private theorem inner_sliceEquiv_jetValue_eq_zero (hσ1 : ∀ t, ‖hσ.path t‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hl' : ∀ᶠ t in atBot, ε ≤ l t) {J : F.cylinder.jets} (hJ : F.evolution β B J = 0) :
    ∀ᵐ t, ⟪(hσ.path t : Completion (SmoothSection F)),
      F.sliceEquiv (F.cylinder.jetValue J) t⟫ = 0 := by
  have h1 (χ : ℝ → ℝ) := integral_mul_eq_zero h hs hcl hσ hB hl hσ1 hε hl' hJ (χ := χ)
  have h2 : LocallyIntegrable (fun t => ⟪(hσ.path t : Completion (SmoothSection F)),
      F.sliceEquiv (F.cylinder.jetValue J) t⟫) volume := by
    have h3 := Lp.memLp (F.sliceEquiv (F.cylinder.jetValue J))
    have h4 := ((Completion.continuous_coe (SmoothSection F)).comp
      hσ.continuous_path).aestronglyMeasurable (μ := volume)
    refine (h3.of_le (h4.inner h3.1) (.of_forall fun t => ?_)).locallyIntegrable one_le_two
    exact (norm_inner_le_norm _ _).trans_eq (by rw [Completion.norm_coe, hσ1, one_mul])
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero h2 fun g hg hgc => ?_
  have h3 : HasCompactSupport fun t => max (g t) 0 :=
    hgc.comp_left (g := fun x => max x 0) (by simp)
  have h4 : HasCompactSupport fun t => max (-g t) 0 :=
    hgc.comp_left (g := fun x => max (-x) 0) (by simp)
  have h5 : Continuous fun t => max (g t) 0 := hg.continuous.max continuous_const
  have h6 : Continuous fun t => max (-g t) 0 := hg.continuous.neg.max continuous_const
  have h7 := integral_sub (h2.integrable_smul_left_of_hasCompactSupport h5 h3)
    (h2.integrable_smul_left_of_hasCompactSupport h6 h4)
  simp only [smul_eq_mul] at h7 ⊢
  rw [h1 _ h5 h3 fun t => le_max_right _ _, h1 _ h6 h4 fun t => le_max_right _ _, sub_zero] at h7
  rw [← h7]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [← sub_mul]
  congr 1
  rcases le_total (g t) 0 with h | h <;> simp [h]

/-- **Solutions without right side** solve the equations with other coefficients in the direction of
`σ`, if the coefficient is positive at early times. -/
theorem evolution_add_eq_zero (hσ1 : ∀ t, ‖hσ.path t‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hl' : ∀ᶠ t in atBot, ε ≤ l t)
    {P : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {m : ℝ → ℝ}
    (hP : ∀ t (v : SmoothSection F), P t v =
      (m t * ⟪hσ.path t, v⟫) • (hσ.path t : Completion (SmoothSection F)))
    {J : F.cylinder.jets} (hJ : F.evolution β B J = 0) : F.evolution β (B + P) J = 0 := by
  rw [MetricBundle.evolution_add, hJ, zero_add]
  refine F.sliceEquiv.injective (Lp.ext ?_)
  rw [map_zero]
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm P (F.cylinder.jetValue J),
    inner_sliceEquiv_jetValue_eq_zero h hs hcl hσ hB hl hσ1 hε hl' hJ,
    Lp.coeFn_zero (Completion (SmoothSection F)) 2 (volume : Measure ℝ)] with t h1 h2 h3
  rw [h1, h3, apply_eq_smul (hP t), h2, mul_zero, zero_smul]
  rfl

end FurtherProofs.InstantonKnot
