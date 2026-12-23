/-
Weights for the signs over the cylinder over a slice.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceTerms

/-!
# Limits with a small weight

With the weight `exp (δ t)` over the cylinder over a slice the limit of the linearised equation at a
critical connection moves by `δ`.  For small `δ` the operators with these limits stay invertible, so
the signs in normal form are continued to them.  The official signs of a connection use the complex
linear part of its Hessian plus the complex structure.  With a small weight the operator with this
limit is invertible and complex linear.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.Label.weightedTerm δ`: the terms of the limits.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.isGlueing_lines`,
  `FurtherProofs.InstantonKnot.SliceDatum.exists_isMoving_lines`: operators with any limits.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_forall_isInvertible_line`: small weights.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_weightedSigns`: **the signs are continued** to
  small weights.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_complexTerm`: complex linear limits of a
  connection.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply complexPart_comm
  completionCongr completionCongr_coe isSymmetric_complexPart)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D K J P T : End ℝ S}
  {B : Completion S →L[ℝ] Completion S} {c : ℝ}

private theorem complexPart_neg : complexPart (-J) T = complexPart J T := LinearMap.ext fun u => by
  simp only [complexPart_apply, LinearMap.neg_apply, map_neg, neg_neg]

private theorem complexPart_sub_comm (hJ : ∀ u, J (J u) = -u) (δ : ℝ) (u : S) :
    (complexPart J T - J - δ • LinearMap.id : End ℝ S) (J u) =
      J ((complexPart J T - J - δ • LinearMap.id : End ℝ S) u) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, complexPart_comm hJ,
    map_sub, map_smul]

/-- A shift of the operator is one of the term. -/
private theorem coe_sub_smul (hB : ∀ u : S, B u = (K u - D u : S)) (δ : ℝ) (u : S) :
    (B - δ • .id ℝ _) u = ((K - δ • LinearMap.id - D : End ℝ S) u : Completion S) := by
  change B u - δ • (u : Completion S) = (K u - δ • u - D u : S)
  rw [hB, sub_right_comm, Completion.coe_sub _ (δ • u), Completion.coe_smul]

/-- A complex linear symmetric operator minus the complex structure is normal. -/
private theorem isNormalPair_sub (hK : K.IsSymmetric) (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hKJ : ∀ u, K (J u) = J (K u)) (hc : ∀ u, c * ‖u‖ ≤ ‖K u‖) :
    IsNormalPair (K - J) (K + J) c where
  inner_eq u v := by
    have h1 : ⟪K u, v⟫ = ⟪u, K v⟫ := hK u v
    rw [LinearMap.add_apply, LinearMap.sub_apply, inner_sub_left, inner_add_right, h1, hJ,
      sub_neg_eq_add]
  norm_eq u := by
    have h1 : ⟪J u, K u⟫ = 0 := by
      have h2 : ⟪K (J u), u⟫ = ⟪J u, K u⟫ := hK (J u) u
      rw [hKJ, hJ, real_inner_comm] at h2
      linarith
    exact norm_sub_eq_norm_add h1
  mul_norm_le u := by
    have h1 : (K - J) u + (K + J) u = (2 : ℝ) • K u := by
      rw [LinearMap.add_apply, LinearMap.sub_apply]
      module
    rw [h1, norm_smul, Real.norm_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc u) zero_le_two

/-- Terms with which the difference is bounded below on paths. -/
private theorem isHyperbolic_sub (hD : D.IsSymmetric) (hK : K.IsSymmetric)
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hKJ : ∀ u, K (J u) = J (K u)) (h0 : 0 ≤ c)
    (hc : ∀ u, c * ‖u‖ ≤ ‖K u‖) (hB : ∀ u : S, B u = (K - J - D : End ℝ S) u) :
    IsHyperbolic D B c := by
  have h1 := isNormalPair_sub hK hJ hKJ hc
  refine ⟨K - J - D, K + J - D, hB, fun u => ?_, ?_⟩
  · refine Completion.denseRange_coe.eq_of_inner_left ℝ fun w => ?_
    have h2 : ⟪D u, w⟫ = ⟪u, D w⟫ := hD u w
    rw [ContinuousLinearMap.adjoint_inner_left, hB, Completion.inner_coe, Completion.inner_coe]
    exact (inner_sub_right u ((K - J) w) (D w)).trans ((congrArg₂ (· - ·)
      (h1.symm.inner_eq u w).symm h2.symm).trans (inner_sub_left _ _ _).symm)
  · rw [add_sub_cancel, add_sub_cancel]
    exact h1.isPathBounded h0

/-- The complex linear part of an operator minus the complex structure is bounded below on paths
after a small shift. -/
private theorem exists_isHyperbolic_complexPart {hP : SpectralFlow.SolvableOperator P}
    (hc : HasSmoothCore hP) (hT : IsBoundedTerm hP T) (hTs : T.IsSymmetric) (hD : D.IsSymmetric)
    (hJ : IsBoundedTerm hP J) (hJJ : ∀ u, J (J u) = -u) (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hPJ : IsBoundedTerm hP (P ∘ₗ J - J ∘ₗ P)) (hB : ∀ u : S, B u = ((P + T) u - D u : S)) :
    ∃ β : Completion S →L[ℝ] Completion S,
      (∀ u : S, β u = (complexPart (-J) (P + T) u - J u - D u : S)) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ c > 0, IsHyperbolic D (β - δ • .id ℝ _) c := by
  rw [complexPart_neg]
  have hs : (complexPart J (P + T)).IsSymmetric :=
    isSymmetric_complexPart hJs (hP.isSymmetric.add hTs)
  have h1 : IsBoundedTerm hP (complexPart J (P + T) - P) := by
    refine (congrArg (IsBoundedTerm hP) (LinearMap.ext fun u => ?_)).mp
      (((hT.sub (hJ.comp (hT.comp hJ))).sub (hJ.comp hPJ)).smul (1 / 2))
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, complexPart_apply,
      map_sub, LinearMap.add_apply, map_add, hJJ]
    module
  have h2 := h1.solvableOperator_add hc (hs.sub hP.isSymmetric)
  rw [add_sub_cancel] at h2
  have h3 := (h1.sub hT).sub hJ
  have h4 (u : S) : (B + h3.extension) u = (complexPart J (P + T) u - J u - D u : S) := by
    change B u + h3.extension u = _
    rw [hB, h3.extension_coe, ← Completion.coe_add]
    refine congrArg _ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    abel
  refine ⟨B + h3.extension, h4, ?_⟩
  obtain ⟨m, hm, h5⟩ := exists_gap_add_smul h2.toRegularOperator
  filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
  obtain ⟨c, hc, h6⟩ := h5 (-δ) (neg_ne_zero.2 hδ.1.ne') (by
    rw [abs_neg, abs_of_pos hδ.1]
    exact hδ.2)
  refine ⟨c, hc, isHyperbolic_sub (K := complexPart J (P + T) - δ • LinearMap.id) (J := J) hD
    (hs.sub (LinearMap.IsSymmetric.id.smul (conj_trivial δ))) hJs (fun u => ?_) hc.le (fun u => ?_)
      fun u => ?_⟩
  · change complexPart J (P + T) (J u) - δ • J u = J (complexPart J (P + T) u - δ • u)
    rw [complexPart_comm hJJ, map_sub, map_smul]
  · refine (h6 u).trans_eq ?_
    rw [neg_smul, ← sub_eq_add_neg]
    rfl
  · rw [coe_sub_smul (K := complexPart J (P + T) - J) h4, sub_right_comm (complexPart J (P + T))]

/-- Multiples of the identity are carried along. -/
private theorem CarriesTerm.sub_smul {U : S ≃ₗᵢ[ℝ] S} {B' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm D U B B') (δ : ℝ) :
    CarriesTerm D U (B - δ • .id ℝ _) (B' - δ • .id ℝ _) := fun u => by
  change B' (U u) - δ • (U u : Completion S) + D (U u) =
    completionCongr U (B u - δ • (u : Completion S) + D u)
  rw [sub_add_eq_add_sub, h u, sub_add_eq_add_sub, map_sub, map_smul, completionCongr_coe]

end Abstract

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}

/-- The terms of the limits for the weight `exp (δ t)`.  Complex linear limits do not move. -/
def Label.weightedTerm (δ : ℝ) : Label v → N.ZeroTerm :=
  Sum.elim (fun B => N.term.limitTerm B.2.1 - δ • .id ℝ _) Subtype.val

theorem Label.weightedTerm_zero (s : Label v) : s.weightedTerm 0 = s.term := by
  rcases s with B | β
  · change N.term.limitTerm B.2.1 - (0 : ℝ) • ContinuousLinearMap.id ℝ _ = N.term.limitTerm B.2.1
    rw [zero_smul, sub_zero]
  · rfl

/-- Gauge transformations carry the terms along. -/
private theorem Label.weightedTerm_smul (g : N.bundle.gaugeGroup) (δ : ℝ) (s : Label v) :
    conjugateTerm g (s.weightedTerm δ) = Label.weightedTerm δ (g • s) := by
  refine (carriesTerm_conjugateTerm g (s.weightedTerm δ)).eq ?_
  rcases s with B | β
  · exact (N.term.carriesTerm_limitTerm B.2.1 g (g • B).2.1).sub_smul δ
  · exact carriesTerm_conjugateTerm g β.1

/-- Gauge transformations act on the operators. -/
private theorem isLineAction_weightedTerm {ε : ℝ} (hε : ε * ε = 1) (v : N.UnitForm) (δ : ℝ) :
    IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : Label v => N.lines ε (s.weightedTerm δ) (t.weightedTerm δ)) N.conjugateJets
      N.conjugateLp where
  isCarried g := .of_forall fun r => .of_forall fun _ =>
    MetricFrame.End.isCarried_laterPieces (Ψ := N.frame.cylinderEnd ε hε) _
      (A₀ := conjugate g.1) (B₀ := conjugate g.1) (coeFn_jetValue_conjugateJets g)
        (coeFn_conjugateLp g) r _
  mem g s t _ hK := (congrArg₂ (N.lines ε) (Label.weightedTerm_smul g δ s)
    (Label.weightedTerm_smul g δ t)).le (conjugate_mem g hK)

section Weights

variable {ε : ℝ} (hε : ε * ε = 1)

/-- The operator with the slice term `b`, for the end with times of the sign `ε`. -/
private def endLine (b : ℝ →ᵇ N.ZeroTerm) : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  N.bundle.imaginaryPairs.lineOperator (Ψ := N.frame.cylinderEnd ε hε)
    N.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b

private theorem line_eq (b : ℝ →ᵇ N.ZeroTerm) : N.line b = endLine hε b := by
  unfold endLine line MetricBundle.lineOperator
  rfl

/-- The operators with given limits, for the end with times of the sign `ε`. -/
private def endLines (β₀ β₁ : N.ZeroTerm) : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.bundle.imaginaryPairs.lineOperators (Ψ := N.frame.cylinderEnd ε hε)
    N.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) β₀ β₁

private theorem lines_eq (β₀ β₁ : N.ZeroTerm) : N.lines ε β₀ β₁ = endLines hε β₀ β₁ := by
  unfold endLines lines MetricBundle.lineOperators line MetricBundle.lineOperator
  rfl

/-- **The operators over the cylinder are glued** from two others. -/
theorem isGlueing_lines {𝓛 : Type*} {β : 𝓛 → N.ZeroTerm}
    (hβ : ∀ s, (N.line (.const ℝ (β s))).IsInvertible) (a : ℝ) (r s t : 𝓛) :
    IsGlueing atTop (N.cuts ε hε a) (N.lines ε (β r) (β t)) (N.lines ε (β r) (β s))
      (N.lines ε (β s) (β t)) := by
  simp only [line_eq hε, lines_eq hε] at hβ ⊢
  exact MetricBundle.isGlueing_lineOperators (Ψ := N.frame.cylinderEnd ε hε)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) hβ a r s t

include hε in
/-- The operators over the cylinder move with their limits. -/
theorem exists_isMoving_lines {Z : Type*} [TopologicalSpace Z] {β₀ β₁ : Z → N.ZeroTerm}
    (h₀ : Continuous β₀) (h₁ : Continuous β₁)
    (h : ∀ z, IsOperatorClass (N.lines ε (β₀ z) (β₁ z))) :
    ∃ D, IsMoving D fun z => N.lines ε (β₀ z) (β₁ z) := by
  simp only [lines_eq hε] at h ⊢
  exact MetricBundle.exists_isMoving_lineOperators (Ψ := N.frame.cylinderEnd ε hε) h₀ h₁ h

/-- The maps which cut the cylinder are bounded. -/
theorem eventually_isBoundedBy_cuts (a : ℝ) :
    ∀ᶠ b : Ioi (0 : ℝ) in atTop, (N.cuts ε hε a b).IsBoundedBy 4 :=
  (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun _ hb =>
    MetricFrame.End.isBoundedBy_laterPieces (Ψ := N.frame.cylinderEnd ε hε) _ _ a hb

end Weights

/-- The terms depend continuously on the weight. -/
theorem Label.continuous_weightedTerm (s : Label v) : Continuous fun δ => s.weightedTerm δ := by
  rcases s with B | β
  · exact continuous_const.sub (continuous_id.smul continuous_const)
  · exact continuous_const

/-- Complex linear limits do not move. -/
theorem Label.weightedTerm_inr (δ : ℝ) (β : ComplexTerm v) :
    Label.weightedTerm δ (.inr β : Label v) = β.1 := rfl

/-- Small weights keep all critical connections regular. -/
private theorem exists_isInvertible_line_critical [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) : ∃ δ₀ > 0, ∀ δ : ℝ, δ ∈ Icc 0 δ₀ → ∀ B (hB : N.term.IsCritical B),
      (N.line (.const ℝ (N.term.limitTerm hB.1 - δ • .id ℝ _))).IsInvertible := by
  obtain ⟨r, hr, c, hc, h⟩ := N.term.exists_norm_le_hessian hN
  refine ⟨c / 2, half_pos hc, fun δ hδ B hB => ?_⟩
  have h1 (u) : c * ‖u‖ ≤ ‖N.term.hessian hB.1 u‖ :=
    h B hB.1 (fun x => (norm_eq_zero.2 (PiLp.ext fun i => hB.2 i x)).trans_le hr.le) u
  have h2 (u) : c / 2 * ‖u‖ ≤ ‖(N.term.hessian hB.1 - δ • LinearMap.id : End ℝ _) u‖ := by
    have h3 := norm_sub_norm_le (N.term.hessian hB.1 u) (δ • u)
    have h4 : ‖δ • u‖ ≤ c / 2 * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.1]
      exact mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg u)
    change c / 2 * ‖u‖ ≤ ‖N.term.hessian hB.1 u - δ • u‖
    linarith [h1 u]
  have h3 : (N.term.hessian hB.1 - δ • LinearMap.id : End ℝ _).IsSymmetric :=
    (N.term.isSymmetric_hessian hB.1).sub (LinearMap.IsSymmetric.id.smul (conj_trivial δ))
  refine isInvertible_line_const (half_pos hc) (isHyperbolic_of_isSymmetric
    (Q := N.term.hessian hB.1 - δ • LinearMap.id -
      N.bundle.isParallelSymbol_imaginaryPairs.operator) (fun u => ?_) (h3.sub ?_) ?_)
  · exact coe_sub_smul (N.term.limitTerm_coe hB.1) δ u
  · exact N.bundle.isParallelSymbol_imaginaryPairs.isSymmetric_operator inner_pairSymbol
  · rw [add_sub_cancel]
    exact (isNormalPair_of_isSymmetric h3 h2).isPathBounded (half_pos hc).le

/-- **Small weights** keep all critical connections regular. -/
theorem exists_forall_isInvertible_line [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (v : N.UnitForm) : ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀, ∀ s : Label v,
      (N.line (.const ℝ (s.weightedTerm δ))).IsInvertible := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_isInvertible_line_critical hN
  refine ⟨δ₀, hδ₀, fun δ hδ s => ?_⟩
  rcases s with B | β
  · exact h δ hδ B.1 B.2
  · exact β.2.1

/-- **The signs in normal form are continued to small weights.** -/
theorem exists_weightedSigns {ε : ℝ} (hε : ε * ε = 1) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (h : ∀ δ ∈ Icc 0 δ₀, ∀ s : Label v, (N.line (.const ℝ (s.weightedTerm δ))).IsInvertible)
    {σ : Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : Label v => N.lines ε s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ) :
    ∃ ς : Icc 0 δ₀ → Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      (∀ δ : Icc 0 δ₀, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
        (fun s t : Label v => N.lines ε (s.weightedTerm δ) (t.weightedTerm δ)) N.conjugateJets
        N.conjugateLp (range .inr) (fun _ _ => complexSigns v.jetStructure v.lpStructure) (ς δ)) ∧
      (∀ s t, IsMultiple 1 (N.lines ε s.term t.term) (σ s t) (ς ⟨0, left_mem_Icc.2 hδ₀⟩ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun δ : Icc 0 δ₀ => N.lines ε (s.weightedTerm δ)
        (t.weightedTerm δ)) fun δ => ς δ s t := by
  have : SimplyConnectedSpace (Icc 0 δ₀) :=
    haveI := (convex_Icc 0 δ₀).contractibleSpace ⟨0, left_mem_Icc.2 hδ₀⟩
    inferInstance
  have : LocallyPathConnectedSpace (Icc 0 δ₀) := (convex_Icc 0 δ₀).locallyPathConnectedSpace
  have e (s t : Label v) : N.lines ε s.term t.term =
      N.lines ε (s.weightedTerm 0) (t.weightedTerm 0) := by
    rw [s.weightedTerm_zero, t.weightedTerm_zero]
  simp only [e] at hσ ⊢
  have hg (δ : Icc 0 δ₀) (r s t : Label v) (a : ℝ) := isGlueing_lines hε (h δ δ.2) a r s t
  refine IsNormalLine.exists_orientsMoving (l := atTop) (Y := fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
    (𝒟 := fun (δ : Icc 0 δ₀) s t => N.lines ε (s.weightedTerm δ) (t.weightedTerm δ))
    (C := range .inr) (z₀ := ⟨0, left_mem_Icc.2 hδ₀⟩) hσ
    (fun δ => isLineAction_weightedTerm hε v δ) (fun δ r s t => .of_forall fun a => hg δ r s t a)
    ⟨4, .of_forall fun a => eventually_isBoundedBy_cuts hε a⟩
    (fun s t => exists_isMoving_lines hε (s.continuous_weightedTerm.comp continuous_subtype_val)
      (t.continuous_weightedTerm.comp continuous_subtype_val) fun δ => (hg δ s s t 1).whole) ?_
  rintro δ _ ⟨β, rfl⟩ _ ⟨β', rfl⟩
  simp only [Label.weightedTerm_inr]

section Complex

variable (v)

/-- The complex structure on the smooth pairs. -/
private theorem sections_sections (u : SmoothSection N.bundle.imaginaryPairs) :
    v.sections (v.sections u) = -u :=
  DFunLike.ext _ _ fun y => pairProduct_pairProduct (v.norm_eq_one y) (u y)

private theorem inner_sections (u w : SmoothSection N.bundle.imaginaryPairs) :
    ⟪v.sections u, w⟫ = -⟪u, v.sections w⟫ := by
  rw [SmoothSection.inner_def, SmoothSection.inner_def, ← integral_neg]
  exact integral_congr_ae (.of_forall fun y => inner_pairProduct (v.toFun y) (u y) (w y))

variable {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.bundle.IsConnection B)

/-- The complex linear part of the Hessian minus the complex structure is bounded below on paths
after a small shift. -/
private theorem exists_isHyperbolic_hessian : ∃ β : N.ZeroTerm,
    (∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
      ((complexPart (-v.sections) (N.term.hessian hB) u - v.sections u -
        N.bundle.isParallelSymbol_imaginaryPairs.operator u :
          SmoothSection N.bundle.imaginaryPairs) :
            Completion (SmoothSection N.bundle.imaginaryPairs))) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ c > 0,
      IsHyperbolic N.bundle.isParallelSymbol_imaginaryPairs.operator (β - δ • .id ℝ _) c := by
  obtain ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian hB.1
  exact exists_isHyperbolic_complexPart (hP := h.solvableOperator) (T := N.term.hessianTerm hB)
    (J := v.sections) (fun _ hx => h.exists_embed_eq_of_mem_range 0 hx)
    (SliceTerm.isBoundedTerm_hessianTerm hB hB)
    (SliceTerm.isSymmetric_hessianTerm hB)
    (N.bundle.isParallelSymbol_imaginaryPairs.isSymmetric_operator inner_pairSymbol)
    ((isFunctionLinear_of_field (Y := fun y => pairProduct (v.toFun y))
      fun _ _ => rfl).isBoundedTerm h) (sections_sections v) (inner_sections v)
    (((QuaternionBundle.hasSymbol_hessian hB.1).isFunctionLinear_commutator
      (Y := fun y => pairProduct (v.toFun y)) (fun _ _ => rfl) fun i x =>
        pairProduct_hessianSymbol (v.toFun x) i).isBoundedTerm h) (N.term.limitTerm_coe hB)

/-- The complex linear operators take smooth paths to smooth paths. -/
private theorem isSmooth_complexPart_path (δ : ℝ)
    {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u) :
    N.bundle.imaginaryPairs.cylinder.IsSmooth fun p =>
      (complexPart v.sections (N.term.hessian hB) - v.sections - δ • LinearMap.id : End ℝ _)
        (hu.path p.1) p.2 := by
  have h1 {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
      (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u) :
      N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => N.term.hessian hB (hu.path p.1) p.2 :=
    (QuaternionBundle.isSmooth_hessian_path hB.1 hu).add
      (SliceTerm.isSmooth_hessianTerm_path (S := N.term) hB hu)
  have h2 {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
      (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u) :
      N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => v.sections (hu.path p.1) p.2 :=
    isSmooth_field_path (Y := fun y => pairProduct (v.toFun y)) (fun _ _ => rfl) hu
  exact ((((h1 hu).sub (h2 (h1 (h2 hu)))).const_smul (1 / 2)).sub (h2 hu)).sub (hu.const_smul δ)

variable {v hB} {β : N.ZeroTerm} {δ : ℝ}

/-- Operators with these terms are complex linear. -/
private theorem line_sub_smul_comp_jetStructure
    (hβ : ∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
      ((complexPart (-v.sections) (N.term.hessian hB) u - v.sections u -
        N.bundle.isParallelSymbol_imaginaryPairs.operator u :
          SmoothSection N.bundle.imaginaryPairs) :
            Completion (SmoothSection N.bundle.imaginaryPairs))) :
    N.line (.const ℝ (β - δ • .id ℝ _)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (β - δ • .id ℝ _)) := by
  rw [complexPart_neg] at hβ
  exact line_comp_jetStructure v
    (D := complexPart v.sections (N.term.hessian hB) - v.sections - δ • LinearMap.id)
    (coe_sub_smul (K := complexPart v.sections (N.term.hessian hB) - v.sections) hβ δ)
    (isSmooth_complexPart_path v hB δ) (complexPart_sub_comm (sections_sections v) δ)

/-- Operators with terms which are bounded below on paths are invertible. -/
private theorem isInvertible_line_sub_smul (h : ∃ c > 0,
    IsHyperbolic N.bundle.isParallelSymbol_imaginaryPairs.operator (β - δ • .id ℝ _) c) :
    (N.line (.const ℝ (β - δ • .id ℝ _))).IsInvertible :=
  h.elim fun _ h => isInvertible_line_const h.1 h.2

variable (v hB) in
/-- **The complex linear limits of a connection**: the complex linear part of the Hessian plus the
complex structure gives an isomorphism for all small weights. -/
theorem exists_complexTerm : ∃ β : N.ZeroTerm,
    (∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
      ((complexPart (-v.sections) (N.term.hessian hB) u - v.sections u -
        N.bundle.isParallelSymbol_imaginaryPairs.operator u :
          SmoothSection N.bundle.imaginaryPairs) :
            Completion (SmoothSection N.bundle.imaginaryPairs))) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (N.line (.const ℝ (β - δ • .id ℝ _))).IsInvertible ∧
      N.line (.const ℝ (β - δ • .id ℝ _)) ∘L v.jetStructure =
        v.lpStructure ∘L N.line (.const ℝ (β - δ • .id ℝ _)) :=
  (exists_isHyperbolic_hessian v hB).imp fun _ h => ⟨h.1, h.2.mono fun _ hδ =>
    ⟨isInvertible_line_sub_smul hδ, line_sub_smul_comp_jetStructure h.1⟩⟩

end Complex

end SliceDatum

end FurtherProofs.InstantonKnot
