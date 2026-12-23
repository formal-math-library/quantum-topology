/-
The signs over the cylinder over a three-orbifold, up to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexNormal
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineLimits

/-!
# Signs over the cylinder over a three-orbifold

The limits of the linearised equations at an end are critical connections or complex linear
operators.  If the critical connections are regular, all limits are those of isomorphisms.  So there
are coherent signs for the operators over the cylinder which do not change under gauge
transformations, and which are the complex signs if both limits are complex linear.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.Label.isInvertible_line`: **the operators of the limits are
  invertible.**
* `FurtherProofs.Orbifold.SliceDatum.exists_isNormalLine`: **the normal form** of the signs.
-/

open scoped Manifold BoundedContinuousFunction
open Set Filter Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (ImaginaryForm IsNormalLine complexSigns fieldForm imaginary imaginaryPair
  imaginaryProduct imaginarySymbol pairsIn valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}

/-- **The operators of the limits are invertible.** -/
theorem Label.isInvertible_line (hN : N.term.IsRegular) (s : Label v) :
    (N.line (.const ℝ s.term)).IsInvertible :=
  match s with
  | .inl B => N.cylinder.isInvertible_limitOperator (.inr 0) hN B
  | .inr β => β.2.1

private theorem smul_mem_range (g : N.bundle.gaugeGroup) (s : Label v) (hs : s ∈ range Sum.inr) :
    g • s ∈ range Sum.inr := by
  obtain ⟨β, rfl⟩ := hs
  exact ⟨g • β, rfl⟩

private theorem line_term_comp_jetStructure (s : Label v) (hs : s ∈ range Sum.inr) :
    N.line (.const ℝ s.term) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ s.term) := by
  obtain ⟨β, rfl⟩ := hs
  exact β.2.2

private theorem smul_complexTerm_eq {g : N.bundle.gaugeGroup} (h : ∀ y, g.1 y = 1 ∨ g.1 y = -1)
    (β : ComplexTerm v) : g • β = β :=
  Subtype.ext <| (carriesTerm_conjugateTerm g β.1).eq <| by
    rw [conjugatePairs_eq_one h]
    exact .one β.1

/-- Gauge transformations which fix a critical connection act trivially. -/
private theorem eq_of_smul_eq (hN : N.term.IsRegular) {g : N.bundle.gaugeGroup}
    {B : {B // N.term.IsCritical B}} (hg : g • B = B) :
    (∀ y, g.1 y = 1 ∨ g.1 y = -1) ∧ ∀ t : Label v, g • t = t := by
  have h0 : N.bundle.gaugeTransform (g⁻¹).1 B.1 = B.1 := congrArg Subtype.val hg
  have h1 : ∀ y, (g⁻¹).1 y = 1 ∨ (g⁻¹).1 y = -1 :=
    hN.eq_one_or_of_gaugeTransform_eq B.2 (g⁻¹).2 h0
  have h2 (y : N.Slice) : g.1 y = 1 ∨ g.1 y = -1 :=
    (h1 y).imp inv_eq_one.1 fun h => inv_injective (h.trans (by rw [inv_neg, inv_one]))
  exact ⟨h2, Sum.rec
    (fun B' => congrArg Sum.inl (Subtype.ext (QuaternionBundle.gaugeTransform_eq_self (g⁻¹).2 h0 h1 B'.1)))
      fun β => congrArg Sum.inr (smul_complexTerm_eq h2 β)⟩

private theorem eq_one_of_smul_eq (hN : N.term.IsRegular) (s : Label v) (hs : s ∉ range Sum.inr)
    (g : N.bundle.gaugeGroup) (h : g • s = s) :
    N.conjugateJets g = 1 ∧ N.conjugateLp g = 1 ∧ ∀ t : Label v, g • t = t :=
  match s with
  | .inl B =>
    have h1 := eq_of_smul_eq (v := v) hN (B := B) (g := g) (Sum.inl_injective h)
    ⟨conjugateJets_eq_one h1.1, conjugateLp_eq_one h1.1, h1.2⟩
  | .inr β => (hs ⟨β, rfl⟩).elim

private theorem coeFn_jetStructure (v : N.UnitForm) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure K) =ᵐ[N.frame.cylinder.volume]
      fun p => (-imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun p.2)))
        (N.bundle.cylinder.imaginaryForms.jetValue K p) := by
  rw [v.jetValue_jetStructure]
  exact v.coeFn_valueTerm _

private theorem lpStructure_comp_self (v : N.UnitForm) :
    v.lpStructure ∘L v.lpStructure = -.id ℝ _ :=
  ContinuousLinearMap.ext v.valueTerm_valueTerm

private theorem conjugateTerm_term (g : N.bundle.gaugeGroup) (s : Label v) :
    conjugateTerm g s.term = Label.term (g • s) := by
  rcases s with B | β
  exacts [conjugateTerm_limitTerm g B, rfl]

/-- **The normal form of the signs** over the cylinder, at an end of either sign. -/
theorem exists_isNormalLine (hN : N.term.IsRegular) (v : N.UnitForm) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ σ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : Label v => N.lines ε s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ := by
  have h1 := isLineAction_lines hε (β := fun s : Label v => s.term) conjugateTerm_term
  have h2 := Label.isInvertible_line (v := v) hN
  have h3 := line_term_comp_jetStructure (v := v)
  simp only [line_eq hε, lines_eq hε] at h1 h2 h3 ⊢
  exact MetricBundle.exists_isNormalLine (Ψ := N.frame.cylinderEnd ε hε)
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms) (γ := imaginarySymbol)
    (L := (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)))
    (L' := (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4))
    (A := v.jetStructure) (A' := v.lpStructure) (β := fun s : Label v => s.term)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (Y := fun y => -imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun y)))
    (Y' := fun y => -imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun y)))
    (coeFn_jetStructure v) v.coeFn_valueTerm v.jetStructure_comp_self (lpStructure_comp_self v)
    h2 h1 (range_nonempty _) smul_mem_range h3
    (conjugateJets_jetStructure v) (conjugateLp_lpStructure v) (eq_one_of_smul_eq hN)

end FurtherProofs.Orbifold.SliceDatum
