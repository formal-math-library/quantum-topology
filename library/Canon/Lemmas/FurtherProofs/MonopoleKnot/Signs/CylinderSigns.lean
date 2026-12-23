/-
Coherent signs on a cylinder as a manifold with two ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TwoEnds

/-!
# Coherent signs on a cylinder with two ends

Signs in normal form of the linearised monopole equations over a cylinder, for all limits, are
coherent signs on the cylinder as a manifold with two ends.  They are continued to all metrics which
are the given one far out, and gauge transformations keep them.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.endLineSigns ρ`: the signs `ρ` at the two ends.
* `FurtherProofs.MonopoleKnot.SliceDatum.between x`: the operators with the limits `x`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_areCoherent_cylinder`: **coherent signs** on the
  cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.areGaugeSigns_cylinder`: **gauge transformations** keep
  them.
-/

open Set Filter Function MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot
open PropertyP (IsAlmostComplex)

section Congr

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {l : Filter ι}
  {P P' : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ χ' : ℤ} {𝒟 𝒟' : Set (E →L[ℝ] F)}
  {σ σ' : BorderFunction E F} {𝒟₁ 𝒟₁' : Set (E₁ →L[ℝ] F₁)} {σ₁ σ₁' : BorderFunction E₁ F₁}
  {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)} {σ₂ σ₂' : BorderFunction E₂ F₂}

private theorem multiplies_congr (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (e₀ : P = P')
    (eχ : χ = χ') (e : 𝒟 = 𝒟') (f : σ = σ') (e₁ : 𝒟₁ = 𝒟₁') (f₁ : σ₁ = σ₁') (e₂ : 𝒟₂ = 𝒟₂')
    (f₂ : σ₂ = σ₂') : Multiplies l P' χ' 𝒟' σ' 𝒟₁' σ₁' 𝒟₂' σ₂' := by
  subst e₀ eχ e f e₁ f₁ e₂ f₂
  exact h

private theorem isGlueing_congr (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (e₀ : P = P') (e : 𝒟 = 𝒟')
    (e₁ : 𝒟₁ = 𝒟₁') (e₂ : 𝒟₂ = 𝒟₂') : IsGlueing l P' 𝒟' 𝒟₁' 𝒟₂' := by
  subst e₀ e e₁ e₂
  exact h

end Congr

section Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
  {𝒟 𝒟' : Set (E →L[ℝ] F)} {σ τ : BorderFunction E F}

/-- Signs which are the complex signs on a smaller class are so on the whole class. -/
private theorem isMultiple_complexSigns_of_subset (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (h : IsOperatorClass 𝒟) (h' : IsOperatorClass 𝒟') (hD : 𝒟' ⊆ 𝒟)
    (hc : ∀ T ∈ 𝒟', IsAlmostComplex J J' T) (hσ : Orients 𝒟 σ) (hτ : IsMultiple 1 𝒟' τ σ)
    (hτ' : IsMultiple 1 𝒟' τ (complexSigns J J')) :
    (∀ T ∈ 𝒟, IsAlmostComplex J J' T) ∧ IsMultiple 1 𝒟 σ (complexSigns J J') := by
  obtain ⟨p, q, S, hS, i⟩ := h'.exists_isInvertible
  have h1 (T) (hT : T ∈ 𝒟) : IsAlmostComplex J J' T := (hc _ hS).of_sub_mem (h.sub_mem (hD hS) hT)
  obtain ⟨c, -, h2⟩ := hσ.exists_isMultiple (h.orients_complexSigns hJ hJ' h1) h
  have h3 : σ S = c * σ S := ((hτ S hS i).trans (hτ' S hS i).symm).trans (h2 S (hD hS) i)
  have h4 : c = 1 := by linear_combination -σ S * h3 + (1 - c) * hσ.mul_self (hD hS) i
  exact ⟨h1, h4 ▸ h2⟩

/-- Complex linear isomorphisms carry signs which are complex signs along. -/
private theorem isMultiple_carried_of_complexSigns (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (ha : ∀ u, a (J u) = J (a u))
    (hb : ∀ v, b (J' v) = J' (b v)) (hc : ∀ T ∈ 𝒟, IsAlmostComplex J J' T)
    (hσ : IsMultiple 1 𝒟 σ (complexSigns J J')) (hτ : IsMultiple 1 𝒟' τ (complexSigns J J'))
    (hD : ∀ K ∈ 𝒟, b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ 𝒟') :
    IsMultiple 1 𝒟 σ (τ.carried a.symm b.symm) := by
  intro p q S hS i
  have h1 := hτ (carried a b S) (mem_of_eq_of_mem (corner_carried S) (hD _ hS))
    (isInvertible_carried i)
  have h2 := isMultiple_complexSigns hJ hJ' ha hb hc S hS i
  have h3 := hσ S hS i
  rw [one_mul] at h1 h2 h3 ⊢
  exact h1.symm.trans (h2.trans h3)

end Complex

variable {N : SliceDatum}

/-- The signs over the cylinders over the two ends of the cylinder. -/
def cylinderSigns (ρ : N.LineSigns) :
    ∀ k : Unit ⊕ Unit, LineSigns (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum)
  | .inl _ => ρ
  | .inr _ => ρ

/-- The same in the order of the ends: at the outgoing end the signs are read backwards. -/
abbrev endLineSigns (ρ : N.LineSigns) (k : Unit ⊕ Unit) :
    LineSigns (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum) :=
  endSigns (Sum.elim (fun _ => -1) (fun _ => 1) k) (cylinderSigns ρ k)

/-- The limits at the two ends of the cylinder. -/
abbrev EndLabels (N : SliceDatum) : Type _ :=
  ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label

variable (N) in
/-- The limit at early times. -/
abbrev early (x : N.EndLabels) : N.Label := x (.inl ())

variable (N) in
/-- The limit at late times. -/
abbrev late (x : N.EndLabels) : N.Label := x (.inr ())

variable (N) in
/-- The operators with the limits `x` at the two ends. -/
abbrev between (x : N.EndLabels) :
    Set (N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume) :=
  N.lines 1 (one_mul 1) (N.early x).term (N.late x).term

variable {h : (-1 : ℝ) * -1 = 1} {ρ : N.LineSigns}
  (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
    (fun s t : N.Label => N.lines (-1) h s.term t.term) N.jetTurns N.lpTurns (range .inr)
    (fun _ _ => complexSigns N.jetsI N.lpI) ρ) (hN : N.IsRegular)

include hρ in
private theorem orients_cylinderSigns (k : Unit ⊕ Unit)
    (s t : (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label) :
    Orients ((Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).lines _
      (N.cylinder.sign_mul_self k) s.term t.term) (endLineSigns ρ k s t) := by
  rcases k with k | k
  · exact orients_endSigns hρ h s t
  · exact orients_endSigns hρ (one_mul 1) s t

include hN in
private theorem isGlueing_between (x : N.EndLabels) (k : Unit ⊕ Unit)
    (t : (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label) :
    IsGlueing atTop (N.cylinder.pieces k) (N.between (update x k t)) (N.between x)
      ((Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).lines _
        (N.cylinder.sign_mul_self k) (x k).term t.term) := by
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  rcases k with ⟨⟩ | ⟨⟩
  · exact isGlueing_congr (isGlueing_lines hN.hasRegularLines (-1) h (-2) (N.late x) (N.early x) t)
      (pieces_inl h).symm (lines_of_neg (one_mul 1) h rfl _ _) (lines_of_neg (one_mul 1) h rfl _ _)
      rfl
  · exact isGlueing_congr
      (isGlueing_lines hN.hasRegularLines 1 (one_mul 1) (-2) (N.early x) (N.late x) t)
      (pieces_inr (one_mul 1)).symm rfl rfl rfl

/-- The degrees of critical classes at the two ends. -/
def endDegree (p : N.CriticalClass → ZMod 2) :
    ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).CriticalClass → ZMod 2
  | .inl _ => p
  | .inr _ => p

variable {p : N.CriticalClass → ZMod 2}
  (hp : ∀ s t : N.Label, HasParity (N.lines (-1) h s.term t.term) (s.degree p + t.degree p))

include hρ hN hp in
private theorem multiplies_between (x : N.EndLabels) (k : Unit ⊕ Unit)
    (t : (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label) :
    Multiplies atTop (N.cylinder.pieces k)
      (endSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0)
        (fun k s => s.degree (endDegree p k))
        (fun x => (N.early x).degree p + (N.late x).degree p) x k t)
      (N.between (update x k t)) (ρ (N.late (update x k t)) (N.early (update x k t)))
      (N.between x) (ρ (N.late x) (N.early x))
      ((Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).lines _
        (N.cylinder.sign_mul_self k) (x k).term t.term) (endLineSigns ρ k (x k) t) := by
  rcases k with ⟨⟩ | ⟨⟩
  · exact multiplies_congr (multiplies_endSigns hρ h hN hp (-2) (N.late x) (N.early x) t)
      (pieces_inl h).symm (by
        have h1 : (-1 : ℝ) ≠ 1 := by norm_num
        simp [endSign, h1]) (lines_of_neg (one_mul 1) h rfl _ _)
      (endSigns_neg_one _ _) (lines_of_neg (one_mul 1) h rfl _ _) (endSigns_neg_one _ _) rfl rfl
  · exact multiplies_congr (multiplies_endSigns hρ (one_mul 1) hN hp (-2) (N.early x) (N.late x) t)
      (pieces_inr (one_mul 1)).symm (by
        simp only [endSign, Sum.elim_inr, if_true, lt_irrefl, and_false, finsum_false, finsum_zero,
          mul_zero, ZMod.val_zero, pow_zero, mul_one]
        exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (mul_comm _ _)) rfl (endSigns_one _ _)
      rfl (endSigns_one _ _) rfl rfl

include hN in
theorem isRegular_elim : ∀ k, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => N) k).IsRegular
  | .inl _ => hN
  | .inr _ => hN

include hρ hN hp in
/-- **Coherent signs** on the cylinder as a manifold with two ends are continued from those of the
operators over the cylinder. -/
theorem exists_areCoherent_cylinder : ∃ σ, N.cylinder.AreCoherent
    (endSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) (fun k s => s.degree (endDegree p k))
      fun x => (N.early x).degree p + (N.late x).degree p) (endLineSigns ρ) σ ∧
    ∀ x, IsMultiple 1 (N.between x) (ρ (N.late x) (N.early x)) (σ x 1) := by
  have h0 := N.cylinder.hasEnds_isMoving (isRegular_elim hN)
  have h1 (x : N.EndLabels) : Orients (N.between x) (ρ (N.late x) (N.early x)) :=
    (congrArg (Orients · _) (lines_of_neg h (one_mul 1) (neg_neg 1).symm _ _)).mpr
      (hρ.orients _ _)
  have h2 (x : N.EndLabels) : IsOperatorClass (N.between x) :=
    (isGlueing_lines hN.hasRegularLines 1 (one_mul 1) 0 (N.early x) (N.early x) (N.late x)).whole
  choose σ h3 h4 using fun x : N.EndLabels => (h0.2 x).exists_orientsMoving_of_subset (h1 x) (h2 x)
    (lines_subset_operators x)
  exact ⟨σ, ⟨h3, fun x k t G => (h3 _).multiplies_of_subset (h3 x)
    (orients_cylinderSigns hρ k (x k) t) (fun G => (h0.1 G).isGlueing x k t)
      (isGlueing_between hN x k t) (lines_subset_operators _) (lines_subset_operators x) (h4 _)
        (h4 x) (multiplies_between hρ hN hp x k t) G⟩, h4⟩

/-- Operators over the cylinder are almost complex linear at complex linear limits. -/
private theorem isAlmostComplex_of_mem_lines {β β' : N.ComplexTerm}
    {K : N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume}
    (hK : K ∈ N.lines 1 (one_mul 1) β.1 β'.1) : IsAlmostComplex N.jetsI N.lpI K := by
  exact MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := N.metric.cylinderEnd 1 (one_mul 1))
    (F := N.pairs) (F' := N.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    N.isIdentification_pairs (A := N.jetsI) (A' := N.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI jetsI_comp_jetsI lpI_comp_lpI
    (line_comp_jetsI β.2.1) (line_comp_jetsI β'.2.1) hK

/-- Complex linear limits at both ends. -/
private def complexLimits (β β' : N.ComplexTerm) : N.EndLabels
  | .inl _ => .inr β
  | .inr _ => .inr β'

variable {χ : N.EndLabels → ∀ k, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label → ℤ}
  {σ₀ : ∀ k : Unit ⊕ Unit, LineSigns (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum)}
  {σ : N.EndLabels → N.metric.cylinder.Metric →
    BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (hσ : N.cylinder.AreCoherent χ σ₀ σ)
  (h₁ : ∀ x, IsMultiple 1 (N.between x) (ρ (N.late x) (N.early x)) (σ x 1))

include hρ hN hσ h₁ in
private theorem isMultiple_complexSigns_operators {x : N.EndLabels} {β β' : N.ComplexTerm}
    (hx : x = complexLimits β β') :
    (∀ T ∈ N.cylinder.operators x 1, IsAlmostComplex N.jetsI N.lpI T) ∧
      IsMultiple 1 (N.cylinder.operators x 1) (σ x 1) (complexSigns N.jetsI N.lpI) := by
  subst hx
  exact isMultiple_complexSigns_of_subset jetsI_comp_jetsI lpI_comp_lpI
    ((hσ.orientsMoving _).isOperatorClass 1)
    (isGlueing_lines hN.hasRegularLines 1 (one_mul 1) 0 (.inr β) (.inr β) (.inr β')).second
    (lines_subset_operators (complexLimits β β')) (fun _ => isAlmostComplex_of_mem_lines)
    ((hσ.orientsMoving _).orients 1) (h₁ (complexLimits β β'))
    ((congrArg (IsMultiple 1 · _ _) (lines_of_neg h (one_mul 1) (neg_neg 1).symm _ _)).mpr
      (hρ.eq_given ⟨β', rfl⟩ ⟨β, rfl⟩))

include hρ hN hσ h₁ in
/-- Gauge transformations which do not depend on the time far out keep the signs at complex linear
limits. -/
private theorem isMultiple_carried (β : N.ComplexTerm) (g : boundedGaugeGroup N.metric.cylinder)
    (s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).turns)
    (hg : N.cylinder.IsConstantFarOut g s) :
    IsMultiple 1 (N.cylinder.operators (complexLimits β β) 1) (σ (complexLimits β β) 1)
      ((σ (fun k => s k • complexLimits β β k) 1).carried (turnJets N.spinc g).symm
        (turnLp g).toContinuousLinearEquiv.symm) := by
  let t : N.turns := s (.inl ())
  let t' : N.turns := s (.inr ())
  have h3 := isMultiple_complexSigns_operators hρ hN hσ h₁ (β := β) (β' := β) rfl
  have h4 := isMultiple_complexSigns_operators hρ hN hσ h₁
    (x := fun k => s k • complexLimits β β k) (β := t • β) (β' := t' • β)
    (funext fun | .inl _ => rfl | .inr _ => rfl)
  exact isMultiple_carried_of_complexSigns jetsI_comp_jetsI lpI_comp_lpI (turnJets_jetsI g)
    (turnLp_lpI g) h3.1 h3.2 h4.2 fun K hK =>
      N.cylinder.comp_comp_mem_operators hg (fun _ => rfl) hK

include hρ in
private theorem isMultiple_cylinderSigns (k : Unit ⊕ Unit)
    (g : (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).turns)
    (s t : (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label) :
    IsMultiple 1 ((Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).lines _
        (N.cylinder.sign_mul_self k) s.term t.term) (endLineSigns ρ k s t)
      ((endLineSigns ρ k (g • s) (g • t)).carried (jetTurns _ g).symm (lpTurns _ g).symm) := by
  rcases k with k | k
  · exact isMultiple_endSigns hρ h g s t
  · exact isMultiple_endSigns hρ (one_mul 1) g s t

include hρ hN in
/-- **Gauge transformations keep coherent signs** on the cylinder. -/
theorem areGaugeSigns_cylinder (hσ : N.cylinder.AreCoherent χ (endLineSigns ρ) σ)
    (h₁ : ∀ x, IsMultiple 1 (N.between x) (ρ (N.late x) (N.early x)) (σ x 1))
    (hχ : ∀ x k t, χ x k t * χ x k t = 1)
    (hχ' : ∀ (s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).turns)
      x k t, χ (fun k => s k • x k) k (s k • t) = χ x k t) :
    AreGaugeSigns (gaugeJets N.spinc) gaugeLp N.cylinder.fieldsNear N.spinc.metricOperator
      (fun B => N.cylinder.operators fun k => .inl (B k)) fun B => σ fun k => .inl (B k) :=
  have β : N.ComplexTerm := Classical.arbitrary _
  SpincBundle.Ends.areGaugeSigns (isRegular_elim hN) (orients_cylinderSigns hρ)
    (isMultiple_cylinderSigns hρ) hχ hχ' hσ (x₀ := complexLimits β β) (G₀ := 1)
    (isMultiple_carried hρ hN hσ h₁ β)

end FurtherProofs.MonopoleKnot.SliceDatum
