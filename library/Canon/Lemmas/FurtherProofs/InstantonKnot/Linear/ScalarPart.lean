/-
Directions in which an evolution equation is a scalar equation.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ScalarEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm

/-!
# The scalar part of an evolution equation

Let `σ` be a path of unit sections over the slice of a cylinder.  Some evolution equations for
sections over the cylinder are scalar equations `ν' + l ν = g` for their parts `ν` in the direction
of `σ`.  They bound these parts if the coefficient `l` has a sign, also up to the derivative of a
bounded function.  If `l` becomes positive, they bound them up to one number: the product with a
positive multiple of `σ`.

## Main results

* `FurtherProofs.InstantonKnot.norm_sliceTerm_jetValue_le`: coefficients with a sign.
* `FurtherProofs.InstantonKnot.exists_norm_sliceTerm_jetValue_le`: coefficients which become
  positive.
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
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {σ : ℝ × N → V}
  (hσ : F.cylinder.IsSmooth σ) (hσ1 : ∀ t, ‖hσ.path t‖ = 1) {l : ℝ → ℝ}
  (hB : ∀ t (v : SmoothSection F), ⟪(hσ.path t : Completion (SmoothSection F)),
    h.operator v + B t v⟫ = l t * ⟪hσ.path t, v⟫ + ⟪hσ.cylinder_deriv_zero.path t, v⟫)

variable {P : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (hP : ∀ t (v : SmoothSection F), P t v = ⟪hσ.path t, v⟫ • (hσ.path t : Completion _))

/-- Evolution equations with another term of order zero. -/
theorem MetricBundle.evolution_add (J : F.cylinder.jets) :
    F.evolution β (B + P) J = F.evolution β B J + F.sliceTerm P (F.cylinder.jetValue J) := by
  simp [evolution, add_assoc]

include hs hcl hσ1 hB hP in
/-- The part of a section with compact support in the direction of `σ` solves a scalar equation. -/
private theorem exists_scalarPart {J : F.cylinder.jets} {u : ℝ × N → V}
    (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u) : ∃ ν : ℝ → ℝ, ContDiff ℝ 1 ν ∧
      HasCompactSupport ν ∧ ‖F.sliceTerm P (F.cylinder.jetValue J)‖ ^ 2 = ∫ t, ν t ^ 2 ∧
        ∫ t, (deriv ν t + l t * ν t) ^ 2 ≤ ‖F.evolution β B J‖ ^ 2 ∧
          ∀ {f : Lp V 2 T.cylinder.volume} {χ : ℝ → ℝ}, F.sliceEquiv f =ᵐ[volume] (fun t =>
            χ t • (hσ.path t : Completion (SmoothSection F))) →
              ⟪f, F.cylinder.jetValue J⟫ = ∫ t, ν t * χ t := by
  have h1 (t : ℝ) := (hσ.hasDerivAt_path t).inner ℝ (hJ.isSmooth.hasDerivAt_path t)
  have h2 := hJ.isSmooth.hasCompactSupport_path hu
  have h3 := h.coeFn_sliceEquiv_evolution (B := B) hs hcl hJ
  have h4 : F.sliceEquiv (F.cylinder.jetValue J) =ᵐ[volume] fun t =>
      (hJ.isSmooth.path t : Completion (SmoothSection F)) :=
    hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq
  refine ⟨fun t => ⟪hσ.path t, hJ.isSmooth.path t⟫,
    contDiff_one_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, ?_⟩, ?_, ?_, ?_, fun {f χ} hf => ?_⟩
  · rw [funext fun t => (h1 t).deriv]
    exact (hσ.continuous_path.inner hJ.isSmooth.cylinder_deriv_zero.continuous_path).add
      (hσ.cylinder_deriv_zero.continuous_path.inner hJ.isSmooth.continuous_path)
  · exact h2.mono fun t ht h0 => ht (by simp [show hJ.isSmooth.path t = 0 from h0])
  · have h5 : F.sliceEquiv (F.sliceTerm P (F.cylinder.jetValue J)) =ᵐ[volume] fun t =>
        ⟪hσ.path t, hJ.isSmooth.path t⟫ • (hσ.path t : Completion (SmoothSection F)) := by
      filter_upwards [F.coeFn_sliceEquiv_sliceTerm P (F.cylinder.jetValue J), h4] with t h5 h6
      rw [h5, ← hP, h6]
    rw [← F.sliceEquiv.norm_map, PropertyP.norm_sq_eq_integral h5]
    simp only [norm_smul, Completion.norm_coe, hσ1, mul_one, Real.norm_eq_abs, sq_abs]
  · rw [← F.sliceEquiv.norm_map, PropertyP.norm_sq_eq_integral h3]
    refine integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _)
      ((Lp.memLp _).ae_eq h3).norm.integrable_sq (.of_forall fun t => ?_)
    have h4 := hB t (hJ.isSmooth.path t)
    rw [inner_add_right, Completion.inner_coe] at h4
    have h5 := abs_real_inner_le_norm (hσ.path t : Completion (SmoothSection F))
      (((hJ.isSmooth.cylinder_deriv_zero.path t + h.operator (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) + B t (hJ.isSmooth.path t))
    rw [Completion.norm_coe, hσ1, one_mul] at h5
    refine (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
    refine le_of_eq_of_le (congrArg abs ?_) h5
    rw [(h1 t).deriv, inner_add_right, Completion.inner_coe, inner_add_right]
    linarith
  · rw [← F.sliceEquiv.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf, h4] with t h5 h6
    rw [h5, h6, real_inner_smul_left, Completion.inner_coe, mul_comm]

include hs hcl hσ1 hB hP in
/-- **The part of a section in the direction of `σ`** where the scalar equation has a sign. -/
theorem norm_sliceTerm_jetValue_le (hl : Continuous l) {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) {s ε M : ℝ}
    (hs' : s * s = 1) (hε : 0 < ε) (hM : ∀ t, |A t| ≤ M) (hl' : ∀ t, ε ≤ s * (l t + deriv A t))
    (J : F.cylinder.jets) : ‖F.sliceTerm P (F.cylinder.jetValue J)‖ ≤
      Real.exp (2 * M) / ε * ‖F.evolution β B J‖ := by
  refine MetricBundle.jets_induction (P := fun J => ‖F.sliceTerm P (F.cylinder.jetValue J)‖ ≤
    Real.exp (2 * M) / ε * ‖F.evolution β B J‖) (isClosed_le (by fun_prop) (by fun_prop))
      (fun J u hu hJ => ?_) J
  obtain ⟨ν, hν, hνc, h1, h2, -⟩ := exists_scalarPart h hs hcl hσ hσ1 hB hP hJ hu
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [h1, mul_pow]
  exact (SemilinearFlow.integral_sq_le_of_le_mul_add_deriv hν hνc hl hA hs' hε hM hl').trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))

omit l B hB in
include hs hcl hσ1 hP in
/-- **The part of a section in the direction of `σ`** where the scalar equation becomes positive. -/
theorem exists_norm_sliceTerm_jetValue_le {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0) {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => χ t • (hσ.path t : Completion (SmoothSection F)))
    {ε : ℝ} (hε : 0 < ε) (M R : ℝ) :
    ∃ K, ∀ {l : ℝ → ℝ} {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)},
      Continuous l → (∀ t, |l t| ≤ M) → (∀ t, R ≤ t → ε ≤ l t) → (∀ t, t ≤ -R → l t ≤ -ε) →
        (∀ t (v : SmoothSection F), ⟪(hσ.path t : Completion (SmoothSection F)),
          h.operator v + B t v⟫ = l t * ⟪hσ.path t, v⟫ + ⟪hσ.cylinder_deriv_zero.path t, v⟫) →
            ∀ J, ‖F.sliceTerm P (F.cylinder.jetValue J)‖ ≤
              K * (‖F.evolution β B J‖ + |⟪f, F.cylinder.jetValue J⟫|) := by
  obtain ⟨K, hK, key⟩ := SemilinearFlow.exists_integral_sq_le hχ hχc hχ0 hχ1 hε M R
  refine ⟨√K, fun {l B} hl hlM hl₁ hl₂ hB J => ?_⟩
  refine MetricBundle.jets_induction (P := fun J => ‖F.sliceTerm P (F.cylinder.jetValue J)‖ ≤
    √K * (‖F.evolution β B J‖ + |⟪f, F.cylinder.jetValue J⟫|)) (isClosed_le (by fun_prop)
      (by fun_prop)) (fun J u hu hJ => ?_) J
  obtain ⟨ν, hν, hνc, h1, h2, h3⟩ := exists_scalarPart h hs hcl hσ hσ1 hB hP hJ hu
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [h1, mul_pow, Real.sq_sqrt hK, h3 hf]
  refine (key hl hlM hl₁ hl₂ hν hνc).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [add_sq, sq_abs]
  have h4 : 0 ≤ 2 * ‖F.evolution β B J‖ * |∫ t, ν t * χ t| := by positivity
  linarith

end FurtherProofs.InstantonKnot
