/-
Operators on forms whose part of order zero commutes with functions of the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation

/-!
# Operators over a function

The linearised equation on the forms over a four-orbifold has a part of order zero.  If this part
commutes with the functions of `τ`, then the same holds for the complex linear part of the operator,
for the operator `∂̄ + ∂̄*` and for operators which change from one to another.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsDiracOver`: operators whose part of order zero
  commutes with functions of `τ`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsDiracOver.complexPart`: complex linear parts.
* `FurtherProofs.Orbifold.QuaternionBundle.IsDiracOver.switch`: operators which change.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginarySymbol imaginarySymbol_imaginaryProduct)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

omit [I.Boundaryless] in
private theorem lpSmul_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {θ θ' : M → ℝ} (hθ : T.IsBoundedCutoff θ) (hθ' : T.IsBoundedCutoff θ') (f : Lp V 2 T.volume) :
    lpSmul V hθ (lpSmul V hθ' f) = lpSmul V hθ' (lpSmul V hθ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hθ (lpSmul V hθ' f), coeFn_lpSmul hθ' (lpSmul V hθ f),
    coeFn_lpSmul hθ f, coeFn_lpSmul hθ' f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

namespace QuaternionBundle

variable (F : QuaternionBundle T) (τ : M → ℝ)

/-- The operator `L` has the principal part of the linearised equations, and its part of order zero
commutes with functions of `τ`. -/
def IsDiracOver (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop :=
  ∃ B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
    (∀ {θ : ℝ → ℝ} (hθ : T.IsBoundedCutoff fun x => θ (τ x)) f,
      B (lpSmul (ImaginaryForm 4) hθ f) = lpSmul (ImaginaryForm 4) hθ (B f)) ∧
    L = F.imaginaryForms.diracOperator imaginarySymbol B

variable {F τ}

namespace TwoForm

variable (w : F.TwoForm) {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)

omit [I.Boundaryless] in
/-- The complex structures commute with functions. -/
private theorem lpStructure_lpSmul (f : Lp (ImaginaryForm 4) 2 T.volume) :
    w.lpStructure (lpSmul (ImaginaryForm 4) hθ f) =
      lpSmul (ImaginaryForm 4) hθ (w.lpStructure f) := by
  refine Lp.ext ?_
  filter_upwards [w.coeFn_lpStructure (lpSmul (ImaginaryForm 4) hθ f), w.coeFn_lpStructure f,
    coeFn_lpSmul hθ f, coeFn_lpSmul hθ (w.lpStructure f)] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2, map_smul, smul_neg]

private theorem jetStructure_jetSmul (K : F.imaginaryForms.jets) :
    w.jetStructure (F.imaginaryForms.jetSmul hθ K) =
      F.imaginaryForms.jetSmul hθ (w.jetStructure K) :=
  F.imaginaryForms.injective_jetValue <| by
    rw [w.jetValue_jetStructure, MetricBundle.jetValue_jetSmul, MetricBundle.jetValue_jetSmul,
      w.lpStructure_lpSmul, w.jetValue_jetStructure]

omit [I.Boundaryless] in
private theorem lpStructure_lpSymbol (f : Lp (ImaginaryForm 4) 2 T.volume) :
    w.lpStructure (T.lpSymbol imaginarySymbol hθ f) =
      T.lpSymbol imaginarySymbol hθ (w.lpStructure f) := by
  refine Lp.ext ?_
  filter_upwards [w.coeFn_lpStructure (T.lpSymbol imaginarySymbol hθ f), w.coeFn_lpStructure f,
    T.coeFn_lpSymbol (γ := imaginarySymbol) hθ f,
    T.coeFn_lpSymbol (γ := imaginarySymbol) hθ (w.lpStructure f)] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_neg, imaginarySymbol_imaginaryProduct, smul_neg]

/-- The commutator of the complex structures and the linearised equation commutes with
functions. -/
private theorem commutator_lpSmul [T2Space M] (f : Lp (ImaginaryForm 4) 2 T.volume) :
    w.commutator (lpSmul (ImaginaryForm 4) hθ f) =
      lpSmul (ImaginaryForm 4) hθ (w.commutator f) := by
  refine F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
  have h1 (K : F.imaginaryForms.jets) := MetricBundle.diracOperator_jetSmul (γ := imaginarySymbol)
    (B := 0) hθ K (by simp)
  have h2 := w.principalPart_jetStructure (F.imaginaryForms.jetSmul hθ K)
  rw [w.jetStructure_jetSmul, QuaternionBundle.principalPart, h1, h1, map_add, w.lpStructure_lpSmul,
    w.lpStructure_lpSymbol, ← QuaternionBundle.principalPart, w.principalPart_jetStructure,
    w.jetValue_jetStructure, MetricBundle.jetValue_jetSmul, map_add] at h2
  rw [add_right_comm, add_left_cancel_iff] at h2
  exact h2.symm

end TwoForm

namespace IsDiracOver

variable {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : F.IsDiracOver τ L)
  (w : F.TwoForm)
include hL

/-- **Complex linear parts.** -/
theorem complexPart [T2Space M] : F.IsDiracOver τ (w.complexPart L) := by
  obtain ⟨B, hB, rfl⟩ := hL
  refine ⟨(2⁻¹ : ℝ) • (B - w.lpStructure ∘L (w.commutator + B ∘L w.lpStructure)),
    fun hθ f => ?_, ContinuousLinearMap.ext fun K => ?_⟩
  · simp [hB hθ, w.lpStructure_lpSmul hθ, w.commutator_lpSmul hθ]
  · have h1 := w.principalPart_jetStructure K
    rw [QuaternionBundle.principalPart] at h1
    have h2 := DFunLike.congr_fun w.lpStructure_comp_self
      (F.imaginaryForms.diracOperator imaginarySymbol 0 K)
    rw [ContinuousLinearMap.comp_apply] at h2
    rw [MetricBundle.diracOperator_eq_add]
    simp only [TwoForm.complexPart, PropertyP.complexPart, smul_apply, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, MetricBundle.diracOperator_eq_add (B := B),
      w.jetValue_jetStructure, h1, map_add, h2]
    simp only [neg_apply, ContinuousLinearMap.id_apply]
    module

omit [I.Boundaryless] in
/-- **Operators which change** along a function. -/
theorem switch {C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hC : F.IsDiracOver τ C) {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ) :
    F.IsDiracOver τ (F.switch hθ L C) := by
  obtain ⟨B, hB, rfl⟩ := hL
  obtain ⟨B', hB', rfl⟩ := hC
  refine ⟨B - lpSmul (ImaginaryForm 4) hθ ∘L (B - B'), fun hθ' f => ?_,
    ContinuousLinearMap.ext fun K => ?_⟩
  · simp [hB hθ', hB' hθ', lpSmul_comm hθ hθ']
  · rw [MetricBundle.diracOperator_eq_add]
    simp only [QuaternionBundle.switch, sub_apply, ContinuousLinearMap.comp_apply,
      MetricBundle.diracOperator_eq_add (B := B), MetricBundle.diracOperator_eq_add (B := B'),
      add_sub_add_left_eq_sub]
    exact add_sub_assoc _ _ _

/-- Deformations to complex linear parts. -/
theorem deform [T2Space M] {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ) :
    F.IsDiracOver τ (w.deform hθ L) := hL.switch (hL.complexPart w) hθ

end IsDiracOver

end QuaternionBundle

end FurtherProofs.Orbifold
