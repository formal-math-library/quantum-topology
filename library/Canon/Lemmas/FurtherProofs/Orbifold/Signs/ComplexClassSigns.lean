/-
The signs of operators whose limits at the ends are complex linear.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RealForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TurnedPairs

/-!
# The signs of operators with complex linear limits

If the limits at all ends of a four-orbifold are complex linear, then the operators with these
limits are complex linear on the ends, and their signs are the complex signs of pairs.  There are
such signs for all complex linear limits at once.  They multiply with the complex signs if operators
over the cylinders are joined to the ends, and gauge transformations keep them.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasComplexSigns`: the signs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasComplexSigns`: **they exist.**
-/

open scoped Manifold ContDiff
open Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (BorderFunction ImaginaryForm IsMultiple IsOperatorClass Multiplies Orients complexSigns
  continuous_metricSymbol corner endClass imaginaryPair imaginaryPair_imaginarySymbol
  imaginaryProduct imaginarySymbol imaginarySymbol_zero isDiracSymbol_imaginarySymbol
  metricSymbol_one pairSigns sub_mem_of_mem_endClass)
open FurtherProofs.PropertyP (IsAlmostComplex)
open FurtherProofs.Orbifold.MetricBundle (jetValue_pairJets pairJets)
open FurtherProofs.Orbifold.SliceDatum (ComplexTerm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {v : N.UnitForm}

/-- The complex structure of a smooth one-form is a product with a self-dual two-form. -/
private theorem UnitForm.IsSmooth.lpStructure_eq (hv : v.IsSmooth) : v.lpStructure =
    -fieldMulL _ _ ((isBounded_fieldForm hv).memLp imaginaryProduct) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [v.coeFn_valueTerm f,
    coeFn_fieldMulL ((isBounded_fieldForm hv).memLp imaginaryProduct) f,
    Lp.coeFn_neg (fieldMulL _ _ ((isBounded_fieldForm hv).memLp imaginaryProduct) f)]
    with p h1 h2 h3
  exact h1.trans ((congrArg Neg.neg h2.symm).trans h3.symm)

private theorem UnitForm.IsSmooth.jetStructure_eq (hv : v.IsSmooth) : v.jetStructure =
    -pairJets N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm hv) := by
  refine ContinuousLinearMap.ext fun K => N.bundle.cylinder.imaginaryForms.injective_jetValue ?_
  refine (v.jetValue_jetStructure K).trans
    ((DFunLike.congr_fun hv.lpStructure_eq _).trans ?_)
  exact (congrArg Neg.neg (jetValue_pairJets _ (isBounded_fieldForm hv) K).symm).trans
    (map_neg _ _).symm

private theorem comp_pairJets (hv : v.IsSmooth)
    {L : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hL : L ∘L v.jetStructure = v.lpStructure ∘L L) :
    L ∘L pairJets N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm hv) =
      fieldMulL _ _ ((isBounded_fieldForm hv).memLp imaginaryProduct) ∘L L := by
  rw [hv.jetStructure_eq, hv.lpStructure_eq] at hL
  exact neg_injective ((ContinuousLinearMap.comp_neg _ _).symm.trans
    (hL.trans (ContinuousLinearMap.neg_comp _ _)))

end SliceDatum

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {v : ∀ k, (N k).UnitForm}

private theorem labelClass_inr (C : ∀ k, ComplexTerm (v k)) :
    W.labelClass (fun k => .inr (C k)) 1 =
      endClass atTop W.pieces (F.imaginaryForms.diracOperator imaginarySymbol 0) fun k =>
        (N k).line (.const ℝ (C k).1) := by
  rw [← MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one]
  rfl

variable [SigmaCompactSpace M]

private theorem isOperatorClass (C : ∀ k, ComplexTerm (v k)) :
    IsOperatorClass (W.labelClass (fun k => .inr (C k)) 1) := by
  have h1 := F.isParallelSymbol_imaginarySymbol.exists_isInvertible_endClass
    (Φ := fun k => (W.toEnd k).toEnd) (F₁ := fun k => (N k).bundle.imaginaryPairs)
    (G := fun k => (N k).bundle.cylinder.imaginaryForms) (b := fun k => (C k).1)
    isDiracSymbol_imaginarySymbol W.isEndSystem
    (fun k => by exact (W.toEnd k).isSliceBundle_imaginaryValues)
    (fun p => congrArg imaginaryPair (imaginarySymbol_zero p))
    (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _)
    (fun k => (N k).bundle.isParallel_imaginaryPair) fun k => by
      have h2 := (C k).2.1
      rw [W.line_eq k] at h2
      exact h2
  rw [labelClass_inr]
  simp only [W.line_eq]
  exact ⟨fun hL hL' => sub_mem_of_mem_endClass (P := W.pieces)
    (fun k => W.isEndSystem.isExhausting_pieces k _ _ _) hL hL', h1⟩

section Signs

variable {w : M → PiLp 2 fun _ : Fin 4 => ℝ} {s : M → ℝ}
  (h : IsEndField (fun k => (W.toEnd k).toEnd) (fun k => (v k).toFun) w s)
  (hv : ∀ k, (v k).IsSmooth)
include hv

omit [SigmaCompactSpace M] in
private theorem labelClass_subset (C : ∀ k, ComplexTerm (v k)) :
    W.labelClass (fun k => .inr (C k)) 1 ⊆ h.operators F := by
  rw [labelClass_inr]
  exact IsEndField.endClass_subset_operators W h (fun k => isBounded_fieldForm (hv k))
    fun k => SliceDatum.comp_pairJets (hv k) (C k).2.2

variable {p q : ℕ}
  {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
  (hS : corner S ∈ h.operators F) (i : S.IsInvertible) (C : ∀ k, ComplexTerm (v k))
include hS i

private theorem orients_pairSigns : Orients (W.labelClass (fun k => .inr (C k)) 1)
    (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
      h.isEndStructure_imaginary.pairLp S) := by
  exact h.orients_pairSigns i hS (W.isOperatorClass C) (W.labelClass_subset h hv C)

private theorem multiplies_pairSigns [DecidableEq κ] (k : κ) (t : ComplexTerm (v k)) :
    Multiplies atTop (W.pieces k) 1 (W.labelClass (fun j => .inr (update C k t j)) 1)
      (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S) (W.labelClass (fun j => .inr (C j)) 1)
      (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S)
      ((N k).lines (ε k) (C k).1 t.1) (complexSigns (v k).jetStructure (v k).lpStructure) := by
  have h1 : complexSigns (v k).jetStructure (v k).lpStructure = complexSigns
      (-pairJets (N k).bundle.cylinder.isParallelPairing_imaginaryProduct
        (isBounded_fieldForm (hv k)))
      (-fieldMulL _ _ ((isBounded_fieldForm (hv k)).memLp imaginaryProduct)) := by
    rw [(hv k).jetStructure_eq, (hv k).lpStructure_eq]
  rw [h1]
  exact IsEndField.multiplies_pairSigns W h (fun k => isBounded_fieldForm (hv k)) i hS k
    (W.labelClass_subset h hv C) (W.labelClass_subset h hv (update C k t)) fun _ hK => by
      have h2 := SliceDatum.isAlmostComplex_of_mem_lines (W.sign_mul_self k) hK
      rwa [(hv k).jetStructure_eq, (hv k).lpStructure_eq] at h2

private theorem isMultiple_pairSigns (g : F.boundedGaugeGroup) :
    IsMultiple 1 (W.labelClass (fun k => .inr (C k)) 1)
      (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S)
      (BorderFunction.carried (pairSigns
        (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S) (conjugateJets g).symm
        (conjugateLp g.1).toContinuousLinearEquiv.symm) := by
  have h1 := h.exists_isInvertible_forms W.isEndSystem (by exact hv)
    (by exact fun k => (v k).norm_eq_one)
  obtain ⟨r, m, R, hR, hR₀, hRc⟩ := h1
  intro p' q' S' hS' i'
  exact (h.pairSigns_carried_conjugate hR hR₀ hRc i hS i' (W.labelClass_subset h hv C hS') g).trans
    (one_mul _).symm

end Signs

variable (v) in
/-- **Common signs of the operators with complex linear limits** at the ends: they multiply with the
complex signs over the cylinders, and gauge transformations keep them. -/
def HasComplexSigns [DecidableEq κ] : Prop :=
  ∃ ρ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
    (∀ C : ∀ k, ComplexTerm (v k), Orients (W.labelClass (fun k => .inr (C k)) 1) ρ) ∧
    (∀ (C : ∀ k, ComplexTerm (v k)) k t, Multiplies atTop (W.pieces k) 1
      (W.labelClass (fun j => .inr (update C k t j)) 1) ρ (W.labelClass (fun j => .inr (C j)) 1) ρ
      ((N k).lines (ε k) (C k).1 t.1) (complexSigns (v k).jetStructure (v k).lpStructure)) ∧
    ∀ (g : F.boundedGaugeGroup) (C : ∀ k, ComplexTerm (v k)),
      IsMultiple 1 (W.labelClass (fun k => .inr (C k)) 1) ρ
        (ρ.carried (conjugateJets g).symm (conjugateLp g.1).toContinuousLinearEquiv.symm)

omit [SigmaCompactSpace M] in
/-- **Common signs exist** if the one-forms at the ends are smooth. -/
theorem hasComplexSigns [DecidableEq κ] (hv : ∀ k, (v k).IsSmooth) : W.HasComplexSigns v := by
  have : SigmaCompactSpace M := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨w, s, h⟩ : ∃ w s, IsEndField (fun k => (W.toEnd k).toEnd) (fun k => (v k).toFun) w s :=
    W.isEndSystem.exists_isEndField (by exact hv)
      (by exact fun k => (v k).norm_eq_one)
  have C₀ (k : κ) : ComplexTerm (v k) := Classical.arbitrary _
  have h1 := (W.isOperatorClass C₀).exists_isInvertible
  obtain ⟨p, q, S, hS, i⟩ := h1
  have hS' := W.labelClass_subset h hv C₀ hS
  exact ⟨_, W.orients_pairSigns h hv hS' i, fun C k t => W.multiplies_pairSigns h hv hS' i C k t,
    fun g C => W.isMultiple_pairSigns h hv hS' i C g⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
