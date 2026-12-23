/-
Evolution equations over a cylinder which move a vector of the kernel of an operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ScalarPart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Evolution equations which move the kernel

Let an operator of Dirac type over the slice of a cylinder be zero in one direction, up to a
multiple of the projection to it.  If the multiple grows from a negative to a positive one with the
time, the evolution equation has one solution for this direction, and no other ones if the constant
equations have none.

## Main result

* `FurtherProofs.InstantonKnot.eq_zero_of_evolution_eq_zero`
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {σ : SmoothSection F} {B₀ P : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- Terms of order zero which vanish where another one does. -/
private theorem sliceTerm_eq_zero_of_forall
    {B' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : ∀ t x, B t x = 0 → B' t x = 0) {f : Lp V 2 T.cylinder.volume} (hf : F.sliceTerm B f = 0) :
    F.sliceTerm B' f = 0 := by
  have h1 : F.sliceEquiv (F.sliceTerm B f) = 0 := (congrArg _ hf).trans (map_zero _)
  refine F.sliceEquiv.map_eq_zero_iff.1 (Lp.ext ?_)
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm B f, F.coeFn_sliceEquiv_sliceTerm B' f,
    Lp.coeFn_zero (Completion (SmoothSection F)) 2 (volume : Measure ℝ)] with t h2 h3 h4
  rw [h1, h4] at h2
  rw [h3, h4]
  exact h t _ h2.symm

include h hs hcl in
/-- **Evolution equations which move the kernel** have no further solutions. -/
theorem eq_zero_of_evolution_eq_zero (h0 : σ ≠ 0)
    (hP : ∀ x, P x = ⟪(σ : Completion (SmoothSection F)), x⟫ • (σ : Completion (SmoothSection F)))
    (hB₀ : ∀ v : SmoothSection F,
      ⟪(σ : Completion (SmoothSection F)), h.operator v + B₀ v⟫ = 0)
    (hi : ∀ J, F.evolution β (.const ℝ (B₀ + P)) J = 0 → J = 0) {l : ℝ → ℝ} (hl : Continuous l)
    {M R ε : ℝ} (hε : 0 < ε) (hM : ∀ t, |l t| ≤ M) (hl₁ : ∀ t, R ≤ t → ε ≤ l t)
    (hl₀ : ∀ t, t ≤ -R → l t ≤ -ε) (hB : ∀ t, B t = B₀ + l t • P) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0) {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => χ t • (σ : Completion (SmoothSection F)))
    {J : F.cylinder.jets} (hJ : F.evolution β B J = 0) (hfJ : ⟪f, F.cylinder.jetValue J⟫ = 0) :
    J = 0 := by
  have hn : 0 < ‖σ‖ := norm_pos_iff.2 h0
  set τ : SmoothSection F := ‖σ‖⁻¹ • σ with hτ
  have hp : F.cylinder.IsSmooth fun p : ℝ × N => τ p.2 := τ.isSmooth.comp_snd
  have h1 (t : ℝ) : hp.path t = τ := DFunLike.ext _ _ fun y => rfl
  have h2 (t : ℝ) : hp.cylinder_deriv_zero.path t = 0 :=
    (hp.hasDerivAt_path t).unique (funext h1 ▸ hasDerivAt_const _ _)
  have h3 : ‖τ‖ = 1 := norm_smul_inv_norm h0
  set Q := (innerSL ℝ (τ : Completion (SmoothSection F))).smulRight
    (τ : Completion (SmoothSection F))
  have h4 (t : ℝ) (v : SmoothSection F) :
      BoundedContinuousFunction.const ℝ Q t v = ⟪hp.path t, v⟫ • (hp.path t : Completion _) := by
    rw [h1, ← Completion.inner_coe]
    rfl
  have h5 (t : ℝ) (v : SmoothSection F) : ⟪(hp.path t : Completion (SmoothSection F)),
      h.operator v + B t v⟫ = ‖σ‖ ^ 2 * l t * ⟪hp.path t, v⟫ +
        ⟪hp.cylinder_deriv_zero.path t, v⟫ := by
    rw [h1, h2, inner_zero_left, add_zero, hB, add_apply, smul_apply, hP, ← add_assoc,
      inner_add_right, hτ, Completion.coe_smul, real_inner_smul_left, hB₀, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Completion.norm_coe, Completion.inner_coe]
    ring
  obtain ⟨K, hK⟩ := exists_norm_sliceTerm_jetValue_le h hs hcl hp
    (fun t => (congrArg norm (h1 t)).trans h3) h4 (χ := fun t => ‖σ‖ * χ t)
    (continuous_const.mul hχ) hχc.mul_left (fun t => mul_nonneg hn.le (hχ0 t))
    (fun h => hχ1 (funext fun t => (mul_eq_zero.1 (congrFun h t)).resolve_left hn.ne')) (f := f)
    (hf.trans (.of_forall fun t => by
      simp only [h1, hτ, Completion.coe_smul, smul_smul]
      rw [mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul])) (mul_pos (pow_pos hn 2) hε)
    (‖σ‖ ^ 2 * M) R
  have h6 := hK (l := fun t => ‖σ‖ ^ 2 * l t) (B := B) (by fun_prop) (fun t => by
    rw [abs_mul, abs_of_pos (pow_pos hn 2)]
    exact mul_le_mul_of_nonneg_left (hM t) (by positivity)) (fun t ht =>
      mul_le_mul_of_nonneg_left (hl₁ t ht) (by positivity)) (fun t ht => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hl₀ t ht) (by positivity)) h5 J
  replace h6 := norm_le_zero_iff.1 (h6.trans_eq (by
    rw [hJ, hfJ, norm_zero, abs_zero, add_zero, mul_zero]))
  have h7 : F.sliceTerm (B - .const ℝ (B₀ + P)) (F.cylinder.jetValue J) = 0 := by
    refine sliceTerm_eq_zero_of_forall (fun t x hx => ?_) h6
    have h12 : ⟪(τ : Completion (SmoothSection F)), x⟫ = 0 := by
      refine (smul_eq_zero.1 (hx : _ • (τ : Completion (SmoothSection F)) = 0)).resolve_right
        fun h => ?_
      have h13 := congrArg norm h
      rw [Completion.norm_coe, h3, norm_zero] at h13
      exact one_ne_zero h13
    have h13 : ⟪(σ : Completion (SmoothSection F)), x⟫ = 0 := by
      rw [hτ, Completion.coe_smul, real_inner_smul_left] at h12
      exact (mul_eq_zero.1 h12).resolve_left (inv_ne_zero hn.ne')
    rw [BoundedContinuousFunction.sub_apply, hB]
    simp [hP, h13]
  exact hi J ((add_zero _).symm.trans ((congrArg _ h7.symm).trans
    ((MetricBundle.evolution_add J).symm.trans
      ((congrArg (F.evolution β · J) (add_sub_cancel _ B)).trans hJ))))

end FurtherProofs.InstantonKnot
