/-
Gauge transformations and limits with different complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SplitCylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SplitLimits

/-!
# Gauge transformations and several complex structures on forms

Limits of the linearised monopole equations may act on forms and on spinors separately, and they may
be complex linear on forms for several structures.  Gauge transformations keep coherent signs which
are the complex signs if the limits on forms agree.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isMultiple_one_of_forms`
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {N : SliceDatum}

variable (N) in
/-- The signs `σ` of the operators over the cylinder multiply if it is cut. -/
abbrev AreCylinderSigns {ε : ℝ} (hε : ε * ε = 1) {𝓛 : Type*} (β : 𝓛 → N.ZeroTerm)
    (σ : 𝓛 → 𝓛 → BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)) :
    Prop :=
  AreLineSigns (Ψ := N.metric.cylinderEnd ε hε) (F := N.pairs) (F' := N.spinc.pairs) pairSymbol
    slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv
    N.isIdentification_pairs β σ

variable {P : Type*} {G : P → N.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : ∀ p, IsComplexField N.pairs slicePairSymbol (structureOf (G p)))
  {b : P → Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
    Completion (SmoothSection N.metric.sliceForms)}

private theorem isLineStructure_forms {ε : ℝ} (hε : ε * ε = 1) {p : P}
    {J : N.metric.lineForms.jets →L[ℝ] N.metric.lineForms.jets}
    {K : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 N.metric.cylinder.volume}
    (h : IsFormStructure (hG p) J K)
    (hb : (isComplexField_forms (hG p)).IsLinearTerm N.metric.isParallelSymbol_sliceForms (b p)) :
    IsLineStructure (Ψ := N.metric.cylinderEnd ε hε) N.metric.sliceForms N.metric.lineForms
      (valueSymbol ℝ) (consForm 3 ℝ).symm.toContinuousLinearEquiv
      (consForm 3 ℝ).toContinuousLinearEquiv (b p) J K :=
  ⟨⟨_, h.coeFn_jetValue⟩, ⟨_, h.coeFn⟩, h.jets_comp_jets, h.lp_comp_lp, h.line_comp hb⟩

private theorem isLineStructure_spinors {ε : ℝ} (hε : ε * ε = 1) (c : N.SpinorTerm) :
    IsLineStructure (Ψ := N.metric.cylinderEnd ε hε) N.spinors N.spinc.plus cliffordSymbol
      (.id ℝ ℍ[ℝ]) (.id ℝ ℍ[ℝ]) c.1 N.spinc.jetsI (spinorI N.metric.cylinder.volume) := by
  have h1 (u : N.spinc.plus.jets) : N.spinc.plus.jetValue (N.spinc.jetsI u)
      =ᵐ[N.metric.cylinder.volume] fun p => phase Complex.I (N.spinc.plus.jetValue u p) := by
    rw [N.spinc.jetValue_jetsI]
    exact ContinuousLinearMap.coeFn_compLpL _ _
  have h2 (f : Lp ℍ[ℝ] 2 N.metric.cylinder.volume) : spinorI N.metric.cylinder.volume f
      =ᵐ[N.metric.cylinder.volume] fun p => phase Complex.I (f p) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  exact ⟨⟨fun _ => (phase Complex.I).toContinuousLinearMap, h1⟩,
    ⟨fun _ => (phase Complex.I).toContinuousLinearMap, h2⟩, N.spinc.jetsI_comp_jetsI,
    spinorI_comp_spinorI _, spinorLine_comp_jetsI c.2.1⟩

/-- Gauge transformations of the slice act on spinors and fix one-forms. -/
private theorem exists_parts_turns (g : N.turns) : ∃ (a : N.spinc.plus.jets ≃L[ℝ] N.spinc.plus.jets)
    (b : Lp ℍ[ℝ] 2 N.metric.cylinder.volume ≃L[ℝ] Lp ℍ[ℝ] 2 N.metric.cylinder.volume),
    (∀ u, a (N.spinc.jetsI u) = N.spinc.jetsI (a u)) ∧
    (∀ f, b (spinorI N.metric.cylinder.volume f) = spinorI N.metric.cylinder.volume (b f)) ∧
    (∀ u, prodJets N.metric.lineForms N.spinc.plus (N.jetTurns g u) =
      ((prodJets N.metric.lineForms N.spinc.plus u).1,
        a (prodJets N.metric.lineForms N.spinc.plus u).2)) ∧
    ∀ f, lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume (N.lpTurns g f) =
      ((lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume f).1,
        b (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume f).2) :=
  exists_turn_parts N.spinc (N.constantTurn g)

/-- **Gauge transformations keep coherent signs** which are the complex signs if the limits on forms
agree. -/
theorem isMultiple_one_of_forms {ε : ℝ} (hε : ε * ε = 1)
    (hb : ∀ p,
      (isComplexField_forms (hG p)).IsLinearTerm N.metric.isParallelSymbol_sliceForms (b p))
    (hi : ∀ p, (N.metric.formLine (.const ℝ (b p))).IsInvertible)
    {β : P × N.SpinorTerm → N.ZeroTerm}
    (hβ : ∀ s, β s = prodTerm N.metric.sliceForms N.spinors (b s.1, s.2.1))
    {σ : P × N.SpinorTerm → P × N.SpinorTerm →
      BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
    (hσ : N.AreCylinderSigns hε β σ)
    (e : ∀ p s t, IsMultiple 1 (N.lines ε hε (β (p, s)) (β (p, t))) (σ (p, s) (p, t))
      (complexSigns (fieldJetsI (hG p)) (fieldLpI (hG p)))) (g : N.turns) {p q : P}
    {s t s' t' : N.SpinorTerm}
    (m : ∀ D ∈ N.lines ε hε (β (p, s)) (β (q, t)),
      (N.lpTurns g).toContinuousLinearMap ∘L D ∘L (N.jetTurns g).symm.toContinuousLinearMap ∈
        N.lines ε hε (β (p, s')) (β (q, t'))) :
    IsMultiple 1 (N.lines ε hε (β (p, s)) (β (q, t))) (σ (p, s) (q, t))
      ((σ (p, s') (q, t')).carried (N.jetTurns g).symm (N.lpTurns g).symm) := by
  have hJ (p) := (exists_isFormStructure (hG p)).choose_spec.choose_spec
  obtain ⟨a₂, a₂', ha₂, ha₂', ha, ha'⟩ := exists_parts_turns g
  have h := AreLineSigns.isMultiple_one_of_parts (Ψ := N.metric.cylinderEnd ε hε)
    (F := N.metric.sliceForms) (F' := N.spinors) (G := N.metric.lineForms) (G' := N.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol) (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := .id ℝ ℍ[ℝ]) (K := (consForm 3 ℝ).toContinuousLinearEquiv) (K' := .id ℝ ℍ[ℝ])
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (c := fun c : N.SpinorTerm => c.1) (β := β) (σ := σ) (A₀ := fun p => fieldJetsI (hG p))
    (A₀' := fun p => fieldLpI (hG p)) hσ hβ (fun _ => rfl) (fun _ => rfl)
    N.metric.isIdentification_lineForms (fun c => N.spinors.isIdentification_translate c) hi
    (fun c => c.2.2) (fun p => isLineStructure_forms hG hε (hJ p) (hb p))
    (isLineStructure_spinors hε) (fun p => (hJ p).prodJets_apply) (fun p => (hJ p).lpProd_apply)
  exact h e ha ha' ha₂ ha₂' m

end FurtherProofs.MonopoleKnot.SliceDatum
