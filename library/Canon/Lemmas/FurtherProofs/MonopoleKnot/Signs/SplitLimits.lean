/-
Complex linear limits which act on forms and on spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits on forms and on spinors

A complex linear limit on forms and one on spinors are a complex linear limit of the linearised
monopole equations.  The operators over the cylinder are direct sums.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.splitLimit`: the limit which acts on forms and spinors.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.operator_splitLimit`: the operator is a direct sum.
* `FurtherProofs.MonopoleKnot.SliceDatum.prodMap_mem_lines`: direct sums have such limits.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' X X' W W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
  [FiniteDimensional ℝ X'] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame V'}
  {G : MetricBundle Ψ.frame.cylinder X} {G' : MetricBundle Ψ.frame.cylinder X'}
  {γ : Fin (n + 1) → X →L[ℝ] W} {γ' : Fin (n + 1) → X' →L[ℝ] W'} {L : X →L[ℝ] V} {L' : X' →L[ℝ] V'}
  {K : V →L[ℝ] W} {K' : V' →L[ℝ] W'} {L₀ : WithLp 2 (X × X') →L[ℝ] WithLp 2 (V × V')}
  {K₀ : WithLp 2 (V × V') →L[ℝ] WithLp 2 (W × W')}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
  {β₀ : Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}

/-- Operators over a cylinder whose terms are constant and act on both parts. -/
private theorem lineOperator_const_prod (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd)) (hβ : β₀ = MetricBundle.prodTerm F F' (β, β')) :
    (lpProd W W' Ψ.frame.cylinder.volume).toContinuousLinearMap ∘L
      (F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ (.const ℝ β₀) ∘L
        (MetricBundle.prodJets G G').symm.toContinuousLinearMap =
          (F.lineOperator G γ L K (.const ℝ β)).prodMap
            (F'.lineOperator G' γ' L' K' (.const ℝ β')) :=
  MetricBundle.lineOperator_prod h h' fun _ => hβ

/-- Operators over a cylinder with invertible parts. -/
private theorem isInvertible_lineOperator_prod (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd)) (hβ : β₀ = MetricBundle.prodTerm F F' (β, β'))
    (hi : (F.lineOperator G γ L K (.const ℝ β)).IsInvertible)
    (hi' : (F'.lineOperator G' γ' L' K' (.const ℝ β')).IsInvertible) :
    ((F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀ (.const ℝ β₀)).IsInvertible := by
  have h1 := lineOperator_const_prod (G := G) (G' := G') (γ := γ) (γ' := γ') h h' hβ
  have h2 := (congrArg _ h1).mpr (hi.prodMap hi')
  exact (ContinuousLinearMap.isInvertible_comp_equiv (e := (MetricBundle.prodJets G G').symm)).1
    ((ContinuousLinearMap.isInvertible_equiv_comp (e := lpProd W W' _)).1 h2)

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {N : SliceDatum}

/-- **The operator over the cylinder** for terms which act on forms and on spinors. -/
theorem line_prodTerm {β : N.ZeroTerm}
    {a : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
      Completion (SmoothSection N.metric.sliceForms)}
    {c : Completion (SmoothSection N.spinors) →L[ℝ] Completion (SmoothSection N.spinors)}
    (hβ : β = prodTerm N.metric.sliceForms N.spinors (a, c)) :
    (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume).toContinuousLinearMap ∘L
      N.line (.const ℝ β) ∘L
        (prodJets N.metric.lineForms N.spinc.plus).symm.toContinuousLinearMap =
          (N.metric.formLine (.const ℝ a)).prodMap (N.spinorLine (.const ℝ c)) := by
  have h := lineOperator_const_prod (Ψ := N.metric.cylinderEnd 1 (by norm_num))
    (F := N.metric.sliceForms) (F' := N.spinors) (G := N.metric.lineForms) (G' := N.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := .id ℝ ℍ[ℝ]) (K := (consForm 3 ℝ).toContinuousLinearEquiv) (K' := .id ℝ ℍ[ℝ])
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (fun _ => rfl) (fun _ => rfl) hβ
  exact h

variable (a a' : N.metric.FormTerm) (c c' : N.SpinorTerm)

private theorem isComplexTerm_and_isInvertible :
    N.IsComplexTerm (prodTerm N.metric.sliceForms N.spinors (a.1, c.1)) ∧
      (N.line (.const ℝ (prodTerm N.metric.sliceForms N.spinors (a.1, c.1)))).IsInvertible := by
  have h := isInvertible_lineOperator_prod (Ψ := N.metric.cylinderEnd 1 (by norm_num))
    (F := N.metric.sliceForms) (F' := N.spinors) (G := N.metric.lineForms) (G' := N.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := .id ℝ ℍ[ℝ]) (K := (consForm 3 ℝ).toContinuousLinearEquiv) (K' := .id ℝ ℍ[ℝ])
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (β := a.1) (β' := c.1) (fun _ => rfl) (fun _ => rfl) rfl
  exact ⟨a.2.1.elim fun _ ha => IsComplexField.isLinearTerm_prodTerm (F := N.metric.sliceForms)
    (F' := N.spinors) (fun _ => slicePairI_apply) slicePairSymbol_apply ha c.2.1, h a.2.2 c.2.2⟩

/-- **The limit of the linearised equations** which acts as `a` on forms and as `c` on spinors. -/
def splitLimit : N.ComplexTerm :=
  ⟨prodTerm N.metric.sliceForms N.spinors (a.1, c.1), isComplexTerm_and_isInvertible a c⟩

/-- **The operator over the cylinder at a split limit** is a direct sum. -/
theorem operator_splitLimit :
    (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume).toContinuousLinearMap ∘L
      N.line (.const ℝ (splitLimit a c).1) ∘L
        (prodJets N.metric.lineForms N.spinc.plus).symm.toContinuousLinearMap =
          a.operator.prodMap c.operator := line_prodTerm rfl

/-- **Direct sums of operators on forms and on spinors** with any two limits. -/
theorem prodMap_mem_lines_of_mem_pathOperators {ε : ℝ} (hε : ε * ε = 1)
    {b b' : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
      Completion (SmoothSection N.metric.sliceForms)}
    {d d' : Completion (SmoothSection N.spinors) →L[ℝ] Completion (SmoothSection N.spinors)}
    {K₁ : N.metric.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume}
    {K₂ : N.spinc.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume}
    (h₁ : K₁ ∈ N.metric.sliceForms.pathOperators N.metric.lineForms (valueSymbol ℝ)
      (consForm 3 ℝ).symm.toContinuousLinearEquiv (consForm 3 ℝ).toContinuousLinearEquiv ε b b')
    (h₂ : K₂ ∈ N.spinors.pathOperators N.spinc.plus cliffordSymbol (.id ℝ ℍ[ℝ]) (.id ℝ ℍ[ℝ]) ε d d')
    {β₀ β₁ : N.ZeroTerm} (hβ₀ : β₀ = prodTerm N.metric.sliceForms N.spinors (b, d))
    (hβ₁ : β₁ = prodTerm N.metric.sliceForms N.spinors (b', d')) :
    K₁.prodMap K₂ ∈ carriedClass (prodJets N.metric.lineForms N.spinc.plus)
      (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume) (N.lines ε hε β₀ β₁) := by
  subst hβ₀ hβ₁
  have e₁ := (lineOperators_eq (Ψ := N.metric.cylinderEnd ε hε) (F := N.metric.sliceForms)
    (F' := N.metric.lineForms) (γ := valueSymbol ℝ)
    (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := (consForm 3 ℝ).toContinuousLinearEquiv) b b').symm.subset h₁
  have e₂ := (lineOperators_eq (Ψ := N.metric.cylinderEnd ε hε) (F := N.spinors)
    (F' := N.spinc.plus) (γ := cliffordSymbol) (L := .id ℝ ℍ[ℝ]) (L' := .id ℝ ℍ[ℝ]) d
    d').symm.subset h₂
  have h := prodMap_mem_lineOperators
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (fun _ => rfl) (fun _ => rfl) e₁ e₂
  exact h

/-- **Direct sums of operators on forms and on spinors** with two complex linear limits. -/
theorem prodMap_mem_lines {ε : ℝ} (hε : ε * ε = 1)
    {K₁ : N.metric.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume}
    {K₂ : N.spinc.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume}
    (h₁ : K₁ ∈ N.metric.formLines ε a a') (h₂ : K₂ ∈ N.spinorLines ε c c') {β₀ β₁ : N.ZeroTerm}
    (hβ₀ : β₀ = prodTerm N.metric.sliceForms N.spinors (a.1, c.1))
    (hβ₁ : β₁ = prodTerm N.metric.sliceForms N.spinors (a'.1, c'.1)) :
    K₁.prodMap K₂ ∈ carriedClass (prodJets N.metric.lineForms N.spinc.plus)
      (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume) (N.lines ε hε β₀ β₁) :=
  prodMap_mem_lines_of_mem_pathOperators hε h₁ h₂ hβ₀ hβ₁

end FurtherProofs.MonopoleKnot.SliceDatum
