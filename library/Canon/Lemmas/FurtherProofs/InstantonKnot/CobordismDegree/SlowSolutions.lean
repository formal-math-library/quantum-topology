/-
Solutions of the deformation equation with slow growth on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Alternative
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Exponential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedIndex

/-!
# Solutions with slow growth

On a four-manifold with cylindrical ends the operator `(d*, d⁺)` on real one-forms is Fredholm for
the weights which grow or decay slowly on all ends.  Its kernel consists of the smooth solutions
which are square integrable for the weight, and its cokernel of those of the adjoint equation for
the opposite weight.

## Main definitions

* `FurtherProofs.InstantonKnot.slowForms T τ δ`: the solutions of the equation.
* `FurtherProofs.InstantonKnot.slowValues T τ δ`: the solutions of the adjoint equation.
* `FurtherProofs.InstantonKnot.HasAlternative T τ δ`: the equations have solutions for all right
  sides which are orthogonal to the solutions of the other one.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasAlternative`: the alternative and the index
  for small slopes.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- The smooth one-forms `a` with `(d*, d⁺) a = 0` whose products with the weight `decay τ δ` are
square integrable. -/
def slowForms (T : MetricFrame I M 4) (τ : M → ℝ) (δ : ℝ) :
    Submodule ℝ (M → PiLp 2 fun _ : Fin 4 => ℝ) :=
  (trivial T ℝ).forms.solutions (valueSymbol ℝ) fun x => δ * (lateTime (τ x - 1) + 1)

/-- The smooth solutions of the adjoint equation, which are functions with self-dual two-forms,
whose products with the weight `decay τ δ` are square integrable. -/
def slowValues (T : MetricFrame I M 4) (τ : M → ℝ) (δ : ℝ) :
    Submodule ℝ (M → PiLp 2 fun _ : Fin 4 => ℝ) :=
  (trivial T ℝ).values.solutions (fun k => -ContinuousLinearMap.adjoint (valueSymbol ℝ k))
    fun x => δ * (lateTime (τ x - 1) + 1)

variable {T : MetricFrame I M 4} {τ : M → ℝ} {δ : ℝ}

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem decay_eq (τ : M → ℝ) (δ : ℝ) (x : M) :
    Real.exp (-(δ * (lateTime (τ x - 1) + 1))) = decay τ δ x := by
  rw [decay, neg_mul]

theorem mem_slowForms_iff {a} : a ∈ slowForms T τ δ ↔ (trivial T ℝ).forms.IsSmooth a ∧
    (∀ x, ∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k a x) = 0) ∧
      MemLp (fun x => decay τ δ x • a x) 2 T.volume := by
  simp only [← decay_eq]
  rfl

theorem mem_slowValues_iff {b} : b ∈ slowValues T τ δ ↔ (trivial T ℝ).values.IsSmooth b ∧
    (∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
      ((trivial T ℝ).values.deriv k b x) = 0) ∧
      MemLp (fun x => decay τ δ x • b x) 2 T.volume := by
  simp only [← decay_eq]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun x => ?_
  simp

/-- **The alternative of Fredholm**: the equation and the adjoint equation have solutions for the
right sides which are orthogonal to the solutions of the other one with right side zero and the
opposite weight. -/
structure HasAlternative (T : MetricFrame I M 4) (τ : M → ℝ) (δ : ℝ) : Prop where
  finite_forms : FiniteDimensional ℝ (slowForms T τ δ)
  finite_values : FiniteDimensional ℝ (slowValues T τ (-δ))
  exists_form w : (trivial T ℝ).values.IsSmooth w →
    MemLp (fun x => decay τ δ x • w x) 2 T.volume →
    (∀ b ∈ slowValues T τ (-δ), ∫ x, ⟪w x, b x⟫ ∂T.volume = 0) →
    ∃ a, (trivial T ℝ).forms.IsSmooth a ∧
      (∀ x, ∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k a x) = w x) ∧
      MemLp (fun x => decay τ δ x • a x) 2 T.volume ∧
      MemLp (fun x => decay τ δ x • (trivial T ℝ).forms.gradient a x) 2 T.volume
  exists_value θ : (trivial T ℝ).forms.IsSmooth θ →
    MemLp (fun x => decay τ (-δ) x • θ x) 2 T.volume →
    (∀ a ∈ slowForms T τ δ, ∫ x, ⟪θ x, a x⟫ ∂T.volume = 0) →
    ∃ b, (trivial T ℝ).values.IsSmooth b ∧
      (∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
        ((trivial T ℝ).values.deriv k b x) = θ x) ∧
      MemLp (fun x => decay τ (-δ) x • b x) 2 T.volume ∧
      MemLp (fun x => decay τ (-δ) x • (trivial T ℝ).values.gradient b x) 2 T.volume

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {Φ : κ → T.End J}

namespace IsEndSystem

variable (h : IsEndSystem τ Φ)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The exponent of the weights has bounded derivatives. -/
theorem isExponent_lateTime : T.IsExponent fun x => lateTime (τ x - 1) + 1 where
  contMDiff := ((contDiff_lateTime.comp (contDiff_id.sub contDiff_const)).add
    contDiff_const).contMDiff.comp h.contMDiff
  exists_bound := by
    obtain ⟨B, hB⟩ := h.exists_frameDeriv_le
    refine ⟨B, fun x i => ?_⟩
    have h1 : HasDerivAt (fun t => lateTime (t - 1) + 1) (Real.smoothTransition ((τ x - 1) / 2))
        (τ x) := ((hasDerivAt_lateTime _).comp_sub_const _ 1).add_const 1
    rw [frameDeriv_comp_real (p := fun t => lateTime (t - 1) + 1) h1.differentiableAt
      (h.contMDiff.mdifferentiableAt (by simp)), h1.deriv, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hB x i)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of the exponent far out. -/
theorem frameDeriv_lateTime (k : κ) {p : ℝ × (Φ k).Slice} (hp : 3 < (Φ k).sign * p.1)
    (i : Fin 4) : frameDeriv T.frame i (fun x => lateTime (τ x - 1) + 1) ((Φ k).map p) =
      (Pi.single 0 (Φ k).sign : Fin 4 → ℝ) i := by
  have hp' : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (by linarith)
  have h1 : HasDerivAt (fun t => lateTime ((Φ k).sign * t - 1) + 1) (Φ k).sign p.1 := by
    have h2 := ((hasDerivAt_lateTime ((Φ k).sign * p.1 - 1)).comp p.1
      (((hasDerivAt_id p.1).const_mul (Φ k).sign).sub_const 1)).add_const 1
    rwa [Real.smoothTransition.one_of_one_le (by linarith), mul_one, one_mul] at h2
  have h2 := (Φ k).gradient_map (φ := fun x => lateTime (τ x - 1) + 1)
    (fun q hq => by rw [h.apply_map k q hq]) hp'
    (h.isExponent_lateTime.contMDiff.mdifferentiableAt (by simp)) h1
  have h3 := congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) h2
  simp only [gradient_apply, deriv_trivial] at h3
  rw [h3]
  rfl

variable [FiniteDimensional ℝ E'] [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] [Finite κ]

/-- The derivatives of a solution are square integrable for the weight, too. -/
theorem memLp_gradient_of_mem_slowForms {a} (ha : a ∈ slowForms T τ δ) :
    MemLp (fun x => decay τ δ x • (trivial T ℝ).forms.gradient a x) 2 T.volume := by
  obtain ⟨N, hN⟩ := h.exists_isCurvatureBound
    fun k => (Φ k).isSliceBundle_forms ((Φ k).isIdentification_trivial ℝ)
  simpa only [decay_eq] using
    (trivial T ℝ).isParallelSymbol_valueSymbol.memLp_gradient_of_mem_solutions
      isDiracSymbol_valueSymbol h.isExhaustion hN (h.isExponent_lateTime.const_mul δ) ha

variable [MeasurableSpace E'] [BorelSpace E']

omit [SigmaCompactSpace M] [T2Space M] in
/-- **The weights which decay** are square integrable. -/
theorem memLp_decay (hδ : 0 < δ) : MemLp (decay τ δ) 2 T.volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_decay h.contMDiff.continuous).aestronglyMeasurable).2
    (((h.integrable_exp (mul_pos two_pos hδ)).const_mul (Real.exp (4 * δ))).mono'
      ((continuous_decay h.contMDiff.continuous).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_))
  have h1 : -1 ≤ lateTime (2 - (τ x - 1)) := (lateTime_of_nonpos (min_le_right _ 0)).ge.trans
    (monotone_lateTime (min_le_left _ 0))
  have h2 := lateTime_sub (τ x - 1)
  rw [Real.norm_of_nonneg (sq_nonneg _), decay, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith

/-- **The operator is Fredholm** for small slopes. -/
theorem exists_isFredholm_lateTime : ∃ δ₀ > 0, ∀ δ ≠ 0, |δ| < δ₀ →
    IsFredholm ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) (h.isExponent_lateTime.const_mul δ))) := by
  obtain ⟨δ₀, hδ₀, h1⟩ := ((trivial T ℝ).isParallelSymbol_valueSymbol).exists_isFredholm_weightTerm
    isDiracSymbol_valueSymbol h
    (fun k => (Φ k).isSliceBundle_forms ((Φ k).isIdentification_trivial ℝ))
    (fun k => (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial ℝ))
    (fun a => by rw [valueSymbol_zero]; rfl)
    (fun k => isParallelSymbol_hessianSymbol (trivial (Φ k).frame ℝ)) consForm_symm_valueSymbol
    h.isExponent_lateTime three_pos (fun k => left_ne_zero_of_mul_eq_one (Φ k).sign_mul_self)
    fun k P hP => h.frameDeriv_lateTime k hP
  exact ⟨δ₀, hδ₀, fun δ hδ hδ' => (h1 δ hδ hδ').1⟩

/-- **The alternative of Fredholm and the index** for small slopes. -/
theorem exists_hasAlternative (hE : finrank ℝ E = 4) : ∃ δ₀ > 0, ∀ δ ≠ 0, |δ| < δ₀ →
    HasAlternative T τ δ ∧ ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) (h.isExponent_lateTime.const_mul δ))).toLinearMap.index =
        (finrank ℝ (slowForms T τ δ) : ℤ) - finrank ℝ (slowValues T τ (-δ)) := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h.exists_isFredholm_lateTime
  obtain ⟨N, hN⟩ := h.exists_isCurvatureBound
    fun k => (Φ k).isSliceBundle_forms ((Φ k).isIdentification_trivial ℝ)
  obtain ⟨N', hN'⟩ := h.exists_isCurvatureBound
    fun k => (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial ℝ)
  have hγ := (trivial T ℝ).isParallelSymbol_valueSymbol
  have hγ' := isDiracSymbol_valueSymbol (V := ℝ)
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  have hL := h1 δ hδ hδ'
  have e1 (x : M) : -(δ * (lateTime (τ x - 1) + 1)) = -δ * (lateTime (τ x - 1) + 1) :=
    (neg_mul _ _).symm
  obtain ⟨h2, h3, h4⟩ := hγ.index_eq_finrank_sub_finrank hE hγ' h.isExhaustion hN hN' _ hL
  rw [funext e1] at h3 h4
  refine ⟨⟨h2, h3, fun w hw hwφ h0 => ?_, fun θ hθ hθφ h0 => ?_⟩, h4⟩
  · have h5 := hγ.exists_isSmooth_of_orthogonal hE hγ' h.isExhaustion hN' _ hL hw
    simp only [decay_eq] at h5
    rw [funext e1] at h5
    exact h5 hwφ h0
  · have h5 := hγ.adjoint.exists_isSmooth_of_orthogonal hE hγ'.adjoint h.isExhaustion hN _
      (hγ.isFredholm_adjoint hγ' h.isExhaustion hN' _ hL
        (by simpa only [e1] using h.isExponent_lateTime.const_mul (-δ))) hθ.neg
    have e2 : (fun i => -ContinuousLinearMap.adjoint (-ContinuousLinearMap.adjoint
      (valueSymbol ℝ i))) = valueSymbol ℝ := funext fun i => by simp
    have e3 (x : M) : Real.exp (- -(δ * (lateTime (τ x - 1) + 1))) = decay τ (-δ) x := by
      rw [← decay_eq, neg_mul]
    rw [e2] at h5
    simp only [e3] at h5
    simp only [neg_neg, smul_neg, inner_neg_left, integral_neg, neg_eq_zero, neg_apply,
      Finset.sum_neg_distrib, neg_inj] at h5
    exact h5 hθφ.neg h0

end IsEndSystem

end FurtherProofs.InstantonKnot
