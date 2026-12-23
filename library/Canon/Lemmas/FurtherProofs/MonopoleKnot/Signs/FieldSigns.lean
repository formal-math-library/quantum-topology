/-
Signs over a cylinder for a field of complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueLineSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedTwice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedLimits

/-!
# Signs for a field of complex structures

The signs of the linearised monopole equations over a cylinder come from limits which are complex
linear, for one complex structure of functions and one-forms.  Any other field of such structures
gives the same signs for monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isNormalLine_structureOf`
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Signs of two kinds whose products are one. -/
private theorem mul_eq_one_of_sum {α β : Type*} {κ : α ⊕ β → ℤ} (hκ : ∀ s, κ s * κ s = 1)
    (h₁ : ∀ s t, κ (.inl s) * κ (.inl t) = 1) (h₂ : ∀ s t, κ (.inr s) * κ (.inr t) = 1) {x : α}
    {y : β} (h : κ (.inl x) * κ (.inr y) = 1) (s t : α ⊕ β) : κ s * κ t = 1 := by
  have e {s t} (h1 : κ s * κ t = 1) : κ s = κ t := by
    linear_combination κ t * h1 - κ s * hκ t
  have e1 : ∀ s, κ s = κ (.inl x) := Sum.rec (fun s => e (h₁ s x)) fun s =>
    (e (h₂ s y)).trans (e h).symm
  rw [e1 s, e1 t, hκ]

/-- Signs which are equal to kept signs are kept. -/
private theorem IsMultiple.of_kept {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝒟 𝒟' : Set (E →L[ℝ] F)}
    {σ σ' τ τ' : BorderFunction E F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (h : IsMultiple 1 𝒟 σ τ)
    (h' : IsMultiple 1 𝒟' σ' τ')
    (hτ : IsMultiple 1 𝒟 τ (τ'.carried a.symm b.symm))
    (m : ∀ D ∈ 𝒟, b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈ 𝒟') :
    IsMultiple 1 𝒟 σ (σ'.carried a.symm b.symm) := fun p q S hS i => by
  have h1 := h' (carried a b S) (by rw [corner_carried]; exact m _ hS) (isInvertible_carried i)
  exact (h1.trans (one_mul _)).symm.trans ((hτ S hS i).trans ((one_mul _).trans (h S hS i)))

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle
open PropertyP (IsAlmostComplex)

variable {N : SliceDatum} {G : N.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField N.pairs slicePairSymbol (structureOf G)) {ε : ℝ} (hε : ε * ε = 1) {𝓛 : Type*}
  {β : 𝓛 → N.ZeroTerm}

/-- Coherent signs exist. -/
private theorem exists_areCylinderSigns (hi : ∀ s, (N.line (.const ℝ (β s))).IsInvertible) :
    ∃ σ, N.AreCylinderSigns hε β σ := by
  have h := exists_lineSigns (Ψ := N.metric.cylinderEnd ε hε) (F := N.pairs) (F' := N.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs (β := β) hi
    (χ := fun _ _ => 1) (fun _ _ => one_mul 1)
  exact h.elim fun σ h => ⟨σ, hi, h.1, h.2⟩

/-- Coherent signs of complex linear limits are the complex signs. -/
private theorem exists_isMultiple_fieldSigns
    {σ : 𝓛 → 𝓛 → BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
    (hσ : N.AreCylinderSigns hε β σ)
    (hβ : ∀ s, hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol (β s)) :
    ∃ μ : 𝓛 → ℤ, (∀ s, μ s * μ s = 1) ∧ ∀ s t, IsMultiple (μ s * μ t) (N.lines ε hε (β s) (β t))
      (σ s t) (complexSigns (fieldJetsI hG) (fieldLpI hG)) := by
  have h := MetricBundle.exists_isMultiple_complexSigns (Ψ := N.metric.cylinderEnd ε hε)
    (F := N.pairs) (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs (Y := fieldI G)
    (Y' := fieldI G) (coeFn_jetValue_fieldJetsI hG) (coeFn_fieldLpI hG)
    (fieldJetsI_comp_fieldJetsI hG) (fieldLpI_comp_fieldLpI hG) (β := β) hσ.isInvertible
    (fun s => line_comp_fieldJetsI hG fun _ => hβ s) hσ.orients hσ.multiplies
  exact h

private theorem isAlmostComplex_fieldJetsI {β₀ β₁ : N.ZeroTerm}
    (h₀ : hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol β₀)
    (h₁ : hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol β₁)
    {D : N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume}
    (hD : D ∈ N.lines ε hε β₀ β₁) : IsAlmostComplex (fieldJetsI hG) (fieldLpI hG) D := by
  have h := MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := N.metric.cylinderEnd ε hε)
    (F := N.pairs) (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs (Y := fieldI G)
    (Y' := fieldI G) (coeFn_jetValue_fieldJetsI hG) (coeFn_fieldLpI hG)
    (fieldJetsI_comp_fieldJetsI hG) (fieldLpI_comp_fieldLpI hG)
    (line_comp_fieldJetsI hG fun _ => h₀) (line_comp_fieldJetsI hG fun _ => h₁) (K := D)
  exact h hD

omit hG in
private theorem turnPair_fieldI (z : ℂ) (y : N.Slice) (p : PairSpace) :
    turnPair z (fieldI G y p) = fieldI G y (turnPair z p) := by
  have h (p : PairSpace) : slicePair (fieldI G y p) = structureOf G y (slicePair p) :=
    slicePair.apply_symm_apply _
  refine slicePair.injective ?_
  rw [h, ← turnTriple_slicePair, ← turnTriple_slicePair, h, turnTriple_structureOf]

private theorem lpTurns_fieldLpI (g : N.turns) (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    N.lpTurns g (fieldLpI hG f) = fieldLpI hG (N.lpTurns g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpTurns g (fieldLpI hG f), coeFn_fieldLpI hG (N.lpTurns g f),
    coeFn_fieldLpI hG f, coeFn_lpTurns g f] with p h1 h2 h3 h4
  exact h1.trans ((congrArg (turnPair (g.1 p.2)) h3).trans ((turnPair_fieldI _ _ _).trans
    ((congrArg (fieldI G p.2) h4).symm.trans h2.symm)))

private theorem jetTurns_fieldJetsI (g : N.turns) (K : N.spinc.pairs.jets) :
    N.jetTurns g (fieldJetsI hG K) = fieldJetsI hG (N.jetTurns g K) :=
  N.spinc.pairs.injective_jetValue <| (jetValue_jetTurns g _).trans
    ((congrArg (N.lpTurns g) (jetValue_fieldJetsI hG K)).trans ((lpTurns_fieldLpI hG g _).trans
      ((congrArg (fieldLpI hG) (jetValue_jetTurns g K)).symm.trans
        (jetValue_fieldJetsI hG _).symm)))

/-- Gauge transformations keep the complex signs. -/
private theorem isMultiple_turn_fieldSigns (g : N.turns) {β₀ β₁ : N.ZeroTerm}
    (h₀ : hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol β₀)
    (h₁ : hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol β₁) :
    IsMultiple 1 (N.lines ε hε β₀ β₁) (complexSigns (fieldJetsI hG) (fieldLpI hG))
      ((complexSigns (fieldJetsI hG) (fieldLpI hG)).carried (N.jetTurns g).symm
        (N.lpTurns g).symm) :=
  isMultiple_complexSigns (fieldJetsI_comp_fieldJetsI hG) (fieldLpI_comp_fieldLpI hG)
    (jetTurns_fieldJetsI hG g) (lpTurns_fieldLpI hG g)
    fun _ hD => isAlmostComplex_fieldJetsI hG hε h₀ h₁ hD

section Parts

variable {b : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
    Completion (SmoothSection N.metric.sliceForms)}
  (hb : (isComplexField_forms hG).IsLinearTerm N.metric.isParallelSymbol_sliceForms b)
  (hi : (N.metric.formLine (.const ℝ b)).IsInvertible)

include hi in
omit hG in
private theorem isInvertible_line_parts (c : N.SpinorTerm) :
    (N.line (.const ℝ (prodTerm N.metric.sliceForms N.spinors (b, c.1)))).IsInvertible := by
  have h1 := line_prodTerm (N := N) (a := b) (c := c.1) rfl
  have h2 := (congrArg _ h1).mpr (hi.prodMap c.2.2)
  exact (ContinuousLinearMap.isInvertible_comp_equiv
    (e := (prodJets N.metric.lineForms N.spinc.plus).symm)).1
      ((ContinuousLinearMap.isInvertible_equiv_comp
        (e := lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] N.metric.cylinder.volume)).1 h2)

/-- The limit which acts as `b` on forms and as `c` on spinors. -/
private def joinedTerm (c : N.SpinorTerm) : FieldTerm hG :=
  ⟨prodTerm N.metric.sliceForms N.spinors (b, c.1),
    IsComplexField.isLinearTerm_prodTerm (F := N.metric.sliceForms) (F' := N.spinors)
      (fun _ _ => rfl) slicePairSymbol_apply hb c.2.1, isInvertible_line_parts hi c⟩

omit hb hi in
private theorem isLinearTerm_snd {β : FieldTerm hG}
    {c : Completion (SmoothSection N.spinors) →L[ℝ] Completion (SmoothSection N.spinors)}
    (hβ : β.1 = prodTerm N.metric.sliceForms N.spinors (b, c)) :
    N.isComplexField_spinors.IsLinearTerm N.isParallelSymbol_spinors c := by
  have h1 : CarriesTerm N.isParallelSymbol_slicePairSymbol.operator hG.sections β.1 β.1 := β.2.1
  have h2 := h1.snd (F := N.metric.sliceForms) (F' := N.spinors) (β := hessianSymbol ℝ)
    (h' := N.isParallelSymbol_spinors) (U' := N.isComplexField_spinors.sections)
    slicePairSymbol_apply hβ hβ
  exact h2 fun v => DFunLike.ext _ _ fun y => rfl

omit hb hi in
/-- Gauge transformations keep the part of a limit which acts on forms. -/
private theorem exists_smul_eq {β : FieldTerm hG}
    {c : Completion (SmoothSection N.spinors) →L[ℝ] Completion (SmoothSection N.spinors)}
    (hβ : β.1 = prodTerm N.metric.sliceForms N.spinors (b, c)) (g : N.turns) :
    ∃ c' : N.SpinorTerm, (g • β).1 = prodTerm N.metric.sliceForms N.spinors (b, c'.1) := by
  have h1 := FieldTerm.carriesTerm_smul hG g β
  have h2 := h1.exists_eq_prodTerm (h := N.metric.isParallelSymbol_sliceForms)
    slicePairSymbol_apply hβ (A := fun _ => .id ℝ _)
      (A' := fun y => (phase (g.1 y)).toContinuousLinearMap) fun _ _ => rfl
  exact h2.elim fun b' h => h.elim fun c' h => by
    have h3 := h1.fst (F := N.metric.sliceForms) (F' := N.spinors) (β' := fun i => cliffordSymbol
      i.succ) (h := N.metric.isParallelSymbol_sliceForms) (U := 1) slicePairSymbol_apply hβ h
      fun v => DFunLike.ext _ _ fun y => rfl
    exact ⟨⟨c', isLinearTerm_snd hG h, isInvertible_spinorLine h (g • β).2.2⟩, h.trans (congrArg
      (fun a => prodTerm N.metric.sliceForms N.spinors (a, c')) (h3.eq (.one b)))⟩

end Parts

/-- Coherent signs are unique up to one sign for each limit. -/
private theorem exists_isMultiple_cylinder
    {σ τ : 𝓛 → 𝓛 → BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
    (hσ : N.AreCylinderSigns hε β σ) (hτ : N.AreCylinderSigns hε β τ) :
    ∃ ν : 𝓛 → ℤ, (∀ s, ν s * ν s = 1) ∧
      ∀ s t, IsMultiple (ν s * ν t) (N.lines ε hε (β s) (β t)) (σ s t) (τ s t) :=
  hσ.exists_isMultiple hτ

private theorem areCylinderSigns (hN : N.HasRegularLines) {ρ}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : N.Label => N.lines ε hε s.term t.term) N.jetTurns N.lpTurns (range .inr)
      (fun _ _ => complexSigns N.jetsI N.lpI) ρ) : N.AreCylinderSigns hε Label.term ρ :=
  ⟨isInvertible_line hN, hρ.orients, hρ.multiplies⟩

/-- Coherent signs for monopoles and for both kinds of complex linear limits. -/
private theorem exists_unionSigns (hN : N.HasRegularLines) {ρ}
    (hρ : N.AreCylinderSigns hε Label.term ρ) :
    ∃ σ, N.AreCylinderSigns hε (Sum.elim Label.term Subtype.val : N.Label ⊕ FieldTerm hG → _) σ ∧
      (∀ s t, IsMultiple 1 (N.lines ε hε s.term t.term) (σ (.inl s) (.inl t)) (ρ s t)) ∧
      ∀ s t, IsMultiple 1 (N.lines ε hε s.1 t.1) (σ (.inr s) (.inr t))
        (complexSigns (fieldJetsI hG) (fieldLpI hG)) := by
  obtain ⟨σ, hσ⟩ := exists_areCylinderSigns hε
    (β := (Sum.elim Label.term Subtype.val : N.Label ⊕ FieldTerm hG → _))
    (Sum.rec (isInvertible_line hN) fun s => s.2.2)
  obtain ⟨ν, hν, h1⟩ := exists_isMultiple_cylinder hε
    (hσ.comp (f := .inl) (β' := Label.term) fun _ => rfl) hρ
  obtain ⟨μ, hμ, h2⟩ := exists_isMultiple_fieldSigns hG hε
    (hσ.comp (f := .inr) (β' := Subtype.val) fun _ => rfl) fun s => s.2.1
  exact ⟨twistedSigns (Sum.elim ν μ) σ, hσ.twist (Sum.rec hν hμ),
    fun s t p q S hS i => (h1 s t S hS i).trans (one_mul _).symm,
    fun s t p q S hS i => (h2 s t S hS i).trans (one_mul _).symm⟩

section Turns

variable {σ : N.Label ⊕ FieldTerm hG → N.Label ⊕ FieldTerm hG →
    BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (hσ : N.AreCylinderSigns hε (Sum.elim Label.term Subtype.val) σ)

/-- Gauge transformations act on the limits of both kinds. -/
private theorem isLineAction_union : IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
    (fun s t : N.Label ⊕ FieldTerm hG => N.lines ε hε (Sum.elim Label.term Subtype.val s)
      (Sum.elim Label.term Subtype.val t)) N.jetTurns N.lpTurns :=
  isLineAction ε hε fun g => Sum.rec (carriesTerm_smul g) (FieldTerm.carriesTerm_smul hG g)

include hσ in
/-- Gauge transformations change coherent signs by one sign for each limit. -/
private theorem exists_isMultiple_turn (g : N.turns) :
    ∃ κ : N.Label ⊕ FieldTerm hG → ℤ, (∀ s, κ s * κ s = 1) ∧ ∀ s t, IsMultiple (κ s * κ t)
      (N.lines ε hε (Sum.elim Label.term Subtype.val s) (Sum.elim Label.term Subtype.val t))
      (σ s t) ((σ (g • s) (g • t)).carried (N.jetTurns g).symm (N.lpTurns g).symm) :=
  hσ.exists_isMultiple_carried ((isLineAction_union hG hε).isCarried g)
    fun _ _ _ hK => (isLineAction_union hG hε).mem g hK

variable (G) in
/-- The complex structure of forms which belongs to the first vector of the frame, and `G`. -/
private def twoFields (p : Bool) : N.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) :=
  cond p G fun _ => (formI ℝ).toContinuousLinearMap

include hG in
private theorem isComplexField_twoFields (p : Bool) :
    IsComplexField N.pairs slicePairSymbol (structureOf (twoFields G p)) :=
  match p with
  | true => hG
  | false => N.isComplexField

omit hG in
private theorem complexSigns_twoFields (h : IsComplexField N.pairs slicePairSymbol
    (structureOf fun _ => (formI ℝ).toContinuousLinearMap)) :
    complexSigns (fieldJetsI h) (fieldLpI h) = complexSigns N.jetsI N.lpI := by
  have h1 : fieldLpI h = N.lpI := ContinuousLinearMap.ext fun f =>
    (N.pairLp.symm_apply_eq).2 (lpI_pairLp f)
  rw [h1]
  rfl

variable (a : N.metric.FormTerm) {b : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
    Completion (SmoothSection N.metric.sliceForms)}
  (hb : (isComplexField_forms hG).IsLinearTerm N.metric.isParallelSymbol_sliceForms b)
  (hi : (N.metric.formLine (.const ℝ b)).IsInvertible)

/-- Limits which act as `a` or as `b` on forms. -/
private def twoLabels (s : Bool × N.SpinorTerm) : N.Label ⊕ FieldTerm hG :=
  cond s.1 (.inr (joinedTerm hG hb hi s.2)) (.inl (.inr (splitLimit a s.2)))

private theorem exists_smul_twoLabels (g : N.turns) (p : Bool) (c : N.SpinorTerm) :
    ∃ c', g • twoLabels hG a hb hi (p, c) = twoLabels hG a hb hi (p, c') :=
  match p with
  | true => (exists_smul_eq hG (β := joinedTerm hG hb hi c) rfl g).imp fun _ h =>
    congrArg Sum.inr (Subtype.ext h)
  | false => (exists_smul_eq_prodTerm (β := splitLimit a c) rfl g).imp fun _ h =>
    congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)

/-- The part on forms of the limits. -/
private def twoForms (b : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
    Completion (SmoothSection N.metric.sliceForms)) (p : Bool) :
    Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
      Completion (SmoothSection N.metric.sliceForms) :=
  cond p b a.1

include hb in
private theorem isLinearTerm_twoForms (p : Bool) :
    (isComplexField_forms (isComplexField_twoFields hG p)).IsLinearTerm
      N.metric.isParallelSymbol_sliceForms (twoForms a b p) :=
  match p with
  | true => hb
  | false => a.2.1.elim fun _ h => h

include hi in
omit hG in
private theorem isInvertible_twoForms (p : Bool) :
    (N.metric.formLine (.const ℝ (twoForms a b p))).IsInvertible :=
  match p with
  | true => hi
  | false => a.2.2

private theorem term_twoLabels (s : Bool × N.SpinorTerm) :
    Sum.elim Label.term Subtype.val (twoLabels hG a hb hi s) =
      prodTerm N.metric.sliceForms N.spinors (twoForms a b s.1, s.2.1) :=
  match s with
  | (true, _) => rfl
  | (false, _) => rfl

include hσ in
private theorem areCylinderSigns_twoLabels : N.AreCylinderSigns hε
    (fun s => Sum.elim Label.term Subtype.val (twoLabels hG a hb hi s))
      fun s t => σ (twoLabels hG a hb hi s) (twoLabels hG a hb hi t) :=
  hσ.comp (f := twoLabels hG a hb hi) fun _ => rfl

variable (h₁ : ∀ s t : N.ComplexTerm, IsMultiple 1 (N.lines ε hε s.1 t.1)
    (σ (.inl (.inr s)) (.inl (.inr t))) (complexSigns N.jetsI N.lpI))
  (h₂ : ∀ s t : FieldTerm hG, IsMultiple 1 (N.lines ε hε s.1 t.1) (σ (.inr s) (.inr t))
    (complexSigns (fieldJetsI hG) (fieldLpI hG)))
include h₁ h₂

private theorem isMultiple_twoLabels (p : Bool) (s t : N.SpinorTerm) : IsMultiple 1
    (N.lines ε hε (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (p, s)))
      (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (p, t))))
    (σ (twoLabels hG a hb hi (p, s)) (twoLabels hG a hb hi (p, t)))
    (complexSigns (fieldJetsI (isComplexField_twoFields hG p))
      (fieldLpI (isComplexField_twoFields hG p))) :=
  match p with
  | true => h₂ _ _
  | false => by
    have h := complexSigns_twoFields (isComplexField_twoFields hG false)
    exact (congrArg (IsMultiple 1 _ _) h).mpr (h₁ (splitLimit a s) (splitLimit a t))

omit h₁ h₂ in
private theorem mem_lines_twoLabels {g : N.turns} {p q : Bool} {c s t : N.SpinorTerm}
    (hs : g • twoLabels hG a hb hi (p, c) = twoLabels hG a hb hi (p, s))
    (ht : g • twoLabels hG a hb hi (q, c) = twoLabels hG a hb hi (q, t))
    {D : N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume}
    (hD : D ∈ N.lines ε hε (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (p, c)))
      (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (q, c)))) :
    (N.lpTurns g).toContinuousLinearMap ∘L D ∘L (N.jetTurns g).symm.toContinuousLinearMap ∈
      N.lines ε hε (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (p, s)))
        (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (q, t))) := by
  rw [← hs, ← ht]
  exact (isLineAction_union hG hε).mem g hD

include hσ in
/-- Gauge transformations keep coherent signs at limits which act on forms and on spinors. -/
private theorem isMultiple_one_twoLabels (g : N.turns) (p q : Bool) (c : N.SpinorTerm) :
    IsMultiple 1 (N.lines ε hε (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (p, c)))
        (Sum.elim Label.term Subtype.val (twoLabels hG a hb hi (q, c))))
      (σ (twoLabels hG a hb hi (p, c)) (twoLabels hG a hb hi (q, c)))
      ((σ (g • twoLabels hG a hb hi (p, c)) (g • twoLabels hG a hb hi (q, c))).carried
        (N.jetTurns g).symm (N.lpTurns g).symm) := by
  refine (exists_smul_twoLabels hG a hb hi g p c).elim fun s' hs => ?_
  refine (exists_smul_twoLabels hG a hb hi g q c).elim fun t' ht => ?_
  rw [hs, ht]
  exact isMultiple_one_of_forms (isComplexField_twoFields hG) hε
    (isLinearTerm_twoForms hG a hb) (isInvertible_twoForms a hi) (term_twoLabels hG a hb hi)
    (areCylinderSigns_twoLabels hG hε hσ a hb hi) (isMultiple_twoLabels hG hε a hb hi h₁ h₂) g
    (p := p) (q := q) (s := c) (t := c) (s' := s') (t' := t')
    fun D hD => mem_lines_twoLabels hG hε a hb hi hs ht hD

end Turns

/-- Monopoles and complex linear limits of the second kind, as limits of both kinds. -/
private def FieldLabel.toUnion : FieldLabel hG → N.Label ⊕ FieldTerm hG := Sum.map .inl id

private theorem term_toUnion (s : FieldLabel hG) :
    s.term = Sum.elim Label.term Subtype.val (s.toUnion hG) :=
  match s with
  | .inl _ => rfl
  | .inr _ => rfl

private theorem smul_toUnion (g : N.turns) (s : FieldLabel hG) :
    (g • s).toUnion hG = g • s.toUnion hG :=
  match s with
  | .inl _ => rfl
  | .inr _ => rfl

section Kept

variable {σ : N.Label ⊕ FieldTerm hG → N.Label ⊕ FieldTerm hG →
    BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (hσ : N.AreCylinderSigns hε (Sum.elim Label.term Subtype.val) σ)
  {ρ : N.Label → N.Label →
    BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
    (fun s t : N.Label => N.lines ε hε s.term t.term) N.jetTurns N.lpTurns (range .inr)
    (fun _ _ => complexSigns N.jetsI N.lpI) ρ)
  (h₁ : ∀ s t, IsMultiple 1 (N.lines ε hε s.term t.term) (σ (.inl s) (.inl t)) (ρ s t))
  (h₂ : ∀ s t : FieldTerm hG, IsMultiple 1 (N.lines ε hε s.1 t.1) (σ (.inr s) (.inr t))
    (complexSigns (fieldJetsI hG) (fieldLpI hG)))
include hσ hρ h₁ h₂

omit hσ h₂ in
private theorem isMultiple_one_labels (g : N.turns) (s t : N.Label) :
    IsMultiple 1 (N.lines ε hε s.term t.term) (σ (.inl s) (.inl t))
      ((σ (g • .inl s) (g • .inl t)).carried (N.jetTurns g).symm (N.lpTurns g).symm) :=
  (h₁ s t).of_kept (h₁ (g • s) (g • t)) (hρ.isKept g s t)
    fun _ hD => (isLineAction ε hε carriesTerm_smul).mem g hD

omit hσ hρ h₁ in
private theorem isMultiple_one_fieldTerms (g : N.turns) (s t : FieldTerm hG) :
    IsMultiple 1 (N.lines ε hε s.1 t.1) (σ (.inr s) (.inr t))
      ((σ (g • .inr s) (g • .inr t)).carried (N.jetTurns g).symm (N.lpTurns g).symm) :=
  (h₂ s t).of_kept (h₂ (g • s) (g • t)) (isMultiple_turn_fieldSigns hG hε g s.2.1 t.2.1)
    fun _ hD => (isLineAction_union hG hε).mem g (s := .inr s) (t := .inr t) hD

omit hσ h₂ in
private theorem isMultiple_complexTerms (s t : N.ComplexTerm) : IsMultiple 1 (N.lines ε hε s.1 t.1)
    (σ (.inl (.inr s)) (.inl (.inr t))) (complexSigns N.jetsI N.lpI) := fun _ _ S hS i =>
  (hρ.eq_given (mem_range_self s) (mem_range_self t) S hS i).trans
    (congrArg (1 * ·) ((h₁ (.inr s) (.inr t) S hS i).trans (one_mul _)))

omit hρ h₁ h₂ in
private theorem isOperatorClass_union (s t : N.Label ⊕ FieldTerm hG) : IsOperatorClass
    (N.lines ε hε (Sum.elim Label.term Subtype.val s) (Sum.elim Label.term Subtype.val t)) :=
  MetricBundle.isOperatorClass_lineOperators N.isIdentification_pairs (hσ.isInvertible s)
    (hσ.isInvertible t)

omit hρ h₁ h₂ in
private theorem orients_union (s t : N.Label ⊕ FieldTerm hG) : Orients
    (N.lines ε hε (Sum.elim Label.term Subtype.val s) (Sum.elim Label.term Subtype.val t))
      (σ s t) :=
  hσ.orients s t

/-- Gauge transformations keep coherent signs for some limits of different kinds. -/
private theorem exists_isMultiple_one (g : N.turns) : ∃ (x : N.Label) (y : FieldTerm hG),
    IsMultiple 1 (N.lines ε hε x.term y.1) (σ (.inl x) (.inr y))
      ((σ (g • .inl x) (g • .inr y)).carried (N.jetTurns g).symm (N.lpTurns g).symm) :=
  (exists_formTerm hG).elim fun _ h =>
    ⟨.inr (splitLimit (MetricFrame.nonempty_formTerm N.isComplexField_sliceForms).some
      (Classical.arbitrary N.SpinorTerm)), joinedTerm hG h.1 h.2 (Classical.arbitrary N.SpinorTerm),
      isMultiple_one_twoLabels hG hε hσ _ h.1 h.2 (isMultiple_complexTerms hG hε hρ h₁) h₂ g false
        true _⟩

/-- **Gauge transformations keep coherent signs** for limits of both kinds. -/
private theorem isMultiple_one_union (g : N.turns) (s t : N.Label ⊕ FieldTerm hG) : IsMultiple 1
    (N.lines ε hε (Sum.elim Label.term Subtype.val s) (Sum.elim Label.term Subtype.val t))
    (σ s t) ((σ (g • s) (g • t)).carried (N.jetTurns g).symm (N.lpTurns g).symm) := by
  refine (exists_isMultiple_turn hG hε hσ g).elim fun κ h => ?_
  refine (exists_isMultiple_one hG hε hσ hρ h₁ h₂ g).elim fun x h3 => h3.elim fun y h3 => ?_
  have e {s t} (h1 : IsMultiple 1 _ (σ s t) _) : κ s * κ t = 1 :=
    (h.2 s t).unique h1 (orients_union hG hε hσ s t) (isOperatorClass_union hG hε hσ s t)
  have h4 : κ s * κ t = 1 :=
    mul_eq_one_of_sum h.1 (fun s t => e (isMultiple_one_labels hG hε hρ h₁ g s t))
      (fun s t => e (isMultiple_one_fieldTerms hG hε h₂ g s t)) (e h3) s t
  exact fun _ _ S hS i => (h.2 s t S hS i).trans (congrArg (· * σ s t S) h4)

private theorem isMultiple_one_fieldLabels (g : N.turns) (s t : FieldLabel hG) :
    IsMultiple 1 (N.lines ε hε s.term t.term) (σ (s.toUnion hG) (t.toUnion hG))
      ((σ ((g • s).toUnion hG) ((g • t).toUnion hG)).carried (N.jetTurns g).symm
        (N.lpTurns g).symm) :=
  match s, t with
  | .inl x, .inl y => isMultiple_one_union hG hε hσ hρ h₁ h₂ g (.inl (.inl x)) (.inl (.inl y))
  | .inl x, .inr t => isMultiple_one_union hG hε hσ hρ h₁ h₂ g (.inl (.inl x)) (.inr t)
  | .inr s, .inl y => isMultiple_one_union hG hε hσ hρ h₁ h₂ g (.inr s) (.inl (.inl y))
  | .inr s, .inr t => isMultiple_one_union hG hε hσ hρ h₁ h₂ g (.inr s) (.inr t)

end Kept

/-- **Any field of complex structures on forms** gives the signs of monopoles. -/
theorem exists_isNormalLine_structureOf (hN : N.HasRegularLines) {ρ}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : N.Label => N.lines ε hε s.term t.term) N.jetTurns N.lpTurns (range .inr)
      (fun _ _ => complexSigns N.jetsI N.lpI) ρ) :
    ∃ τ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
        (fun s t : FieldLabel hG => N.lines ε hε s.term t.term) N.jetTurns N.lpTurns (range .inr)
        (fun _ _ => complexSigns (fieldJetsI hG) (fieldLpI hG)) τ ∧
      ∀ x y : N.Monopole, IsMultiple 1
        (N.lines ε hε (N.limitTerm x.2.smooth) (N.limitTerm y.2.smooth)) (ρ (.inl x) (.inl y))
        (τ (.inl x) (.inl y)) := by
  refine (exists_unionSigns hG hε hN (areCylinderSigns hε hN hρ)).elim fun σ h => ?_
  have h1 : N.AreCylinderSigns hε (FieldLabel.term hG) fun s t =>
    σ (s.toUnion hG) (t.toUnion hG) := h.1.comp (term_toUnion hG)
  exact ⟨fun s t => σ (s.toUnion hG) (t.toUnion hG), ⟨h1.orients, h1.multiplies,
    isMultiple_one_fieldLabels hG hε h.1 hρ h.2.1 h.2.2, fun {_ _} hs ht => hs.elim fun s hs =>
      ht.elim fun t ht => hs ▸ ht ▸ h.2.2 s t⟩, fun x y _ _ S hS i =>
        ((h.2.1 (.inl x) (.inl y) S hS i).trans (one_mul _)).symm.trans (one_mul _).symm⟩

end FurtherProofs.MonopoleKnot.SliceDatum
