/-
Complex framings of the operators along a trajectory over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowBorders
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.CarriedStructures
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchedLines

/-!
# Complex framings along a trajectory over an orbifold

The sign of a trajectory compares a framing of the linearised equation with a complex framing of its
complex linear part.  Complex framings exist on slow paths.  With a small exponential weight the
complex linear part is a complex linear operator over the cylinder, so a complex framing has the
complex sign one.

## Main definition

* `FurtherProofs.Orbifold.SlowOperators.HasWeightedSign`: signs of framings after a weight.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.IsFamily.exists_isComplexFraming`: complex framings of
  complex linear operators exist.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.eventually_hasSign_one`: they have the sign one.
* `FurtherProofs.Orbifold.SlowOperators.isComplexFraming`: **complex framings** along a
  trajectory.
-/

open scoped Manifold ContDiff Topology Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory Module UniformSpace
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold.SlowOperators

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm IsBoundedTerm IsMultiple WeakSpaces complexSigns
  diagonal diagonal_apply fasterPart fasterPart_le fasterPaths hasRates_mul hessianMap_hessianMap
  inner_pairSymbol isComplexFraming_of_le isDirac_neg isFraming_of_isComplexFraming switchTime
  tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal)

private theorem one_sub_smul_add {S : Type*} [AddCommGroup S] [Module ℝ S] {s : ℝ} (hs : s = 1)
    (x y : S) : (1 - s) • x + s • y = y := by
  simp [hs]

/-- The complex linear part of an operator is complex linear. -/
private theorem complexHomotopy_one_comm {S : Type*} [AddCommGroup S] [Module ℝ S] {J D H : End ℝ S}
    (hJ : ∀ u, J (J u) = -u) (u : S) : (-H) (J u) - (complexHomotopy J D 1 - H) (J u) =
      J ((-H) u - (complexHomotopy J D 1 - H) u) := by
  simp only [complexHomotopy, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, map_sub, map_neg, map_smul, hJ]
  module

/-- The complex linear operators in another form. -/
private theorem add_apply_comm {S : Type*} [AddCommGroup S] [Module ℝ S] {J : S → S} {H k : End ℝ S}
    (hn : ∀ u, J (-u) = -J u) (h : ∀ u, (-H) (J u) - k (J u) = J ((-H) u - k u)) (u : S) :
    (k + H) (J u) = J ((k + H) u) := by
  have h1 (w : S) : (k + H) w = -((-H) w - k w) := by
    simp only [LinearMap.add_apply, LinearMap.neg_apply]
    abel
  rw [h1 (J u), h, ← hn, h1 u]

/-- Terms of order zero act on paths of sections. -/
private theorem value_eq_sliceTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [OrbifoldSpace I N] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
    {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {φ : ℝ → ℝ} (h : IsSquareSpace Φ φ)
    (hφ : ContDiff ℝ ∞ φ) {P : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {u w : U} (hw : ∀ t, (Φ w t : Completion (SmoothSection F)) = P (Φ u t)) :
    (h.weakSpaces hφ).value w = F.sliceTerm (.const ℝ P) ((h.weakSpaces hφ).value u) := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [h.coeFn_sliceEquiv_value hφ w, h.coeFn_sliceEquiv_value hφ u,
    F.coeFn_sliceEquiv_sliceTerm (.const ℝ P) ((h.weakSpaces hφ).value u)] with t h1 h2 h3
  exact h1.trans ((congrArg _ (hw t)).trans ((map_smul P _ _).symm.trans
    ((congrArg P h2.symm).trans h3.symm)))

/-- **Complex framings** of complex linear operators have the sign one, in other coordinates. -/
private theorem hasSign_carried {E F P Q X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [CompleteSpace Q] [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
    {W : WeakSpaces U P Q} {D τ : X → X} {K : P →L[ℝ] Q} (hD : K.IsFredholm ∧ W.Realises D K)
    {a : E ≃L[ℝ] P} {b : F ≃L[ℝ] Q} {L : E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
    {σ : BorderFunction E F} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hL : L ∘L J = J' ∘L L) (hKL : ∀ x, K (a x) = b (L x))
    (hσ : IsMultiple 1 {L} σ (complexSigns J J')) (hi : ∀ x, W.incl (carry a J x) =
      carry b J' (W.incl x)) (hτ : ∀ u : U, ∃ w : U, w = τ u ∧ W.value w = carry b J' (W.value u))
    {Q₀ : Set (X → ℝ)} {c : Border X X} (hc : c.IsComplexFraming D τ τ U U Q₀) :
    W.HasSign K (σ.carried a b) c 1 := by
  obtain ⟨R, hR, h1⟩ := hD.2.hasSign_complexSigns hD.1 (carry_comp_self hJ) (carry_comp_self hJ')
    (comp_carry hL hKL) hi hτ hc
  exact ⟨R, hR, (isMultiple_carry hJ hJ' hL hKL hσ R hR.corner_eq hR.isInvertible).trans
    (h1.symm ▸ one_mul 1)⟩

/-- Complex framings have even numbers of paths and of forms. -/
theorem even_of_isComplexFraming {X : Type*} [AddCommGroup X] [Module ℝ X] {D J : X → X} {U : Set X}
    {Q : Set (X → ℝ)} {c : Border X X} (h : c.IsComplexFraming D J J U U Q) :
    Even c.m ∧ Even c.n := by
  obtain ⟨k, l, ψ, Q, M, rfl, -⟩ := h
  exact ⟨⟨k, mul_two k⟩, l, mul_two l⟩

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth} {X : Type*} [AddCommGroup X]
  [Module ℝ X] {𝒮 : SlowOperators hv X}

variable (𝒮) in
/-- The framing `b` of the operator with the terms `c` has the sign `s` after the weight
`exp (δ t)`. -/
def HasWeightedSign {δ : ℝ} (hδ : 0 < δ) (c : ℝ →ᵇ N.ZeroTerm) (σ : BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume))
    (b : Border X X) (s : ℤ) : Prop :=
  (𝒮.fasterSpaces hδ).HasSign (N.pairLine (c - .const ℝ (δ • .id ℝ _)))
    (σ.carried N.bundle.toPairJets (toPairs N.frame)) b s

/-- Signs after a weight as signs of operators whose terms depend on two times. -/
theorem hasWeightedSign_iff {K : C(EReal × EReal, N.ZeroTerm)} {p q : EReal} {δ : ℝ} {hδ : 0 < δ}
    {σ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} {b : Border X X} {s : ℤ} :
    𝒮.HasWeightedSign hδ (diagonal K p q) σ b s ↔
      (IsSlowSpace.fasterSpaces (𝒮.isSlowSpace N.solvableOperator) hδ).HasSign
        (slidingOperator InstantonKnot.pairSymbol K δ p q)
        (σ.carried N.bundle.toPairJets (toPairs N.frame)) b s := by
  rw [slidingOperator_eq]
  rfl

section Structure

private theorem valueTerm_eq (b : ℝ →ᵇ N.ZeroTerm)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) : N.valueTerm b f =
      (toPairs N.frame).symm (N.bundle.imaginaryPairs.sliceTerm b (toPairs N.frame f)) := by
  rfl

private theorem carry_lpStructure (f : Lp (InstantonKnot.pairsIn InstantonKnot.imaginary
    (InstantonKnot.valuesIn 3 InstantonKnot.imaginary)) 2 N.frame.cylinder.volume) :
    N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.product) f =
      carry (toPairs N.frame) v.lpStructure f := by
  have h1 := (toPairs N.frame).apply_symm_apply f
  have h2 := (toPairs N.frame).apply_symm_apply (N.bundle.imaginaryPairs.sliceTerm
    (.const ℝ v.product) (toPairs N.frame ((toPairs N.frame).symm f)))
  exact ((congrArg _ h1).symm.trans h2.symm).trans (congrArg (toPairs N.frame)
    (valueTerm_eq (N := N) (.const ℝ v.product) ((toPairs N.frame).symm f))).symm

private theorem isBoundedTerm_sections (hv : v.IsSmooth) :
    IsBoundedTerm N.solvableOperator hv.isComplexField.sections.toLinearMap := by
  obtain ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  exact (hv.isBoundedTerm (isDirac_neg h)).1

/-- The complex structure on faster paths. -/
private theorem exists_value_eq {δ : ℝ} (hδ : 0 < δ)
    (u : fasterPart N.solvableOperator 𝒮.path δ) :
    ∃ w : fasterPart N.solvableOperator 𝒮.path δ, w = 𝒮.product u ∧ (𝒮.fasterSpaces hδ).value w =
      carry (toPairs N.frame) v.lpStructure ((𝒮.fasterSpaces hδ).value u) := by
  have h0 := (𝒮.isSlowSpace N.solvableOperator).faster hδ.le
  refine (h0.exists_apply (isBoundedTerm_sections hv) u).imp fun w hw => ⟨𝒮.eq_product
    (u := Submodule.inclusion fasterPart_le w) (w := Submodule.inclusion fasterPart_le u) hw, ?_⟩
  have h1 (t : ℝ) : (fasterPaths N.solvableOperator 𝒮.path δ w t :
      Completion (SmoothSection N.bundle.imaginaryPairs)) =
        v.product (fasterPaths N.solvableOperator 𝒮.path δ u t) :=
    (congrArg _ (hw t)).trans (v.product_coe fun _ => rfl).symm
  exact (value_eq_sliceTerm (IsSlowSpace.isSquareSpace h0 hδ (hasRates_mul δ))
    (hasRates_mul δ).contDiff h1).trans (carry_lpStructure _)

end Structure

/-- The term of a complex linear operator is its own complex linear part. -/
private theorem complexPart_eq_self (hv : v.IsSmooth) {β : N.ZeroTerm}
    {D : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (hβ : ∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
      ((D u - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)))
    (hD : ∀ u, D (hv.isComplexField.sections u) = hv.isComplexField.sections (D u)) :
    v.complexPart β = β := by
  refine DFunLike.coe_injective (Completion.ext (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun u => ?_)
  refine (hv.complexPart_apply hβ u).trans (.trans ?_ (hβ u).symm)
  rw [hD, hv.sections_sections, sub_neg_eq_add, ← two_smul ℝ (D u), smul_smul]
  norm_num

/-- Complex framings have the sign one for one weight. -/
private theorem hasSign_weight {c₁ : ℝ →ᵇ N.ZeroTerm} (hc₁ : ∀ t, v.complexPart (c₁ t) = c₁ t)
    {δ : ℝ} (hδ : 0 < δ) {D : X → X} {L : _}
    (hD : L.IsFredholm ∧ (𝒮.fasterSpaces hδ).Realises D L)
    (hL : L = N.pairLine (c₁ - .const ℝ (δ • .id ℝ _))) {σ : BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : IsMultiple 1 {N.line (c₁ - .const ℝ (δ • .id ℝ _))} σ
      (complexSigns v.jetStructure v.lpStructure)) {c : Border X X}
    (hc : c.IsComplexFraming D 𝒮.product 𝒮.product (fasterPart N.solvableOperator 𝒮.path δ)
      (fasterPart N.solvableOperator 𝒮.path δ) 𝒮.forms) :
    (𝒮.fasterSpaces hδ).HasSign (N.pairLine (c₁ - .const ℝ (δ • .id ℝ _)))
      (σ.carried N.bundle.toPairJets (toPairs N.frame)) c 1 := by
  subst hL
  have h1 : ∀ x, N.bundle.imaginaryPairs.cylinder.jetValue
      (carry N.bundle.toPairJets v.jetStructure x) = carry (toPairs N.frame) v.lpStructure
        (N.bundle.imaginaryPairs.cylinder.jetValue x) :=
    DFunLike.congr_fun (comp_carry (ContinuousLinearMap.ext v.jetValue_jetStructure)
      QuaternionBundle.jetValue_toPairJets)
  exact hasSign_carried (a := N.bundle.toPairJets) (b := toPairs N.frame) (J := v.jetStructure)
    (J' := v.lpStructure) hD v.jetStructure_comp_self
    (ContinuousLinearMap.ext v.valueTerm_valueTerm)
    (v.line_sub_comp_jetStructure (v.line_comp_jetStructure fun t => (hc₁ t).symm))
    (fun x => (toPairs_line_eq _ x).symm) hσ h1 (exists_value_eq hδ) hc

section Family

variable {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X} (h : 𝒮.IsFamily k k' K D)
  {p q : EReal} (hJ : ∀ (t : ℝ) (u : SmoothSection N.bundle.imaginaryPairs),
    (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
        k (t + p) (t + q) (hv.isComplexField.sections u) =
      hv.isComplexField.sections
        ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k (t + p) (t + q) u))

include h hJ

/-- **Complex framings** of complex linear operators exist. -/
theorem IsFamily.exists_isComplexFraming : ∃ c : Border X X,
    c.IsComplexFraming (D p q) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms :=
  IsSlidingTerm.exists_isComplexFraming h.isSlidingTerm h.adjoint_coe N.hasSmoothCore
    (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator N.bundle.isParallelSymbol_imaginaryPairs
    inner_pairSymbol (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator]) (isBoundedTerm_sections hv)
    hv.sections_sections hJ (τ := 𝒮.product)
    (fun u w hw => (𝒮.eq_product (congrFun hw)).symm) (Q₀ := 𝒮.forms)
    (fun q hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ 𝒮.space.subtype).isLinear)
    (fun u => 𝒮.eq_zero) fun q => 𝒮.neg_comp_product_mem

/-- The complex structure commutes with complex linear operators. -/
theorem IsFamily.apply_product {u : X} (hu : u ∈ 𝒮.space) :
    D p q (𝒮.product u) = 𝒮.product (D p q u) :=
  (𝒮.isSlowSpace N.solvableOperator).apply_comm N.hasSmoothCore (h.isSlidingTerm.isOrderZero p q)
    (h.isPathOperator p q) (isBoundedTerm_sections hv) hJ
    (fun _ _ hw => (𝒮.eq_product (congrFun hw)).symm) ⟨u, hu⟩

/-- The terms of complex linear operators are their own complex linear parts. -/
theorem IsFamily.complexPart_diagonal (t : ℝ) :
    v.complexPart (diagonal K p q t) = diagonal K p q t :=
  complexPart_eq_self hv (fun u => by
    rw [(h.isSlidingTerm.isOrderZero p q).apply_coe,
      ← QuaternionBundle.hessian_eq_operator N.bundle.isConnection_zero.1, LinearMap.add_apply,
      add_sub_cancel_right]) (add_apply_comm (map_neg _) (hJ t))

/-- **Complex framings** have the sign one for small weights. -/
theorem IsFamily.eventually_hasSign_one {c : Border X X}
    (hc : c.IsComplexFraming (D p q) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {σ : BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      IsMultiple 1 {N.line (diagonal K p q - .const ℝ (δ • .id ℝ _))} σ
        (complexSigns v.jetStructure v.lpStructure) →
      𝒮.HasWeightedSign hδ (diagonal K p q) σ c 1 := by
  have h1 := isFraming_of_isComplexFraming hc
  refine ((h.eventually_realises.and (h.isSlidingTerm.eventually_gains h.adjoint_coe
    N.hasSmoothCore (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator)).and (eventually_all.2
      fun j => (𝒮.isSlowSpace N.solvableOperator).eventually_mem_fasterPart (h1.1 j))).mono
        fun δ h2 hδ σ hσ => ?_
  exact hasSign_weight (h.complexPart_diagonal hJ) hδ (h2.1.1 hδ p q) (slidingOperator_eq K δ p q)
    hσ (isComplexFraming_of_le hc fasterPart_le ((h2.1.2 p q).isFraming fasterPart_le h1 h2.2))

end Family

private theorem switchTime_add_bot (t : ℝ) : switchTime ((t : EReal) + ⊥) = 1 := by
  rw [EReal.add_bot]
  rfl

/-- The terms of the complex linear part of a linearised equation are complex linear. -/
theorem trajectoryTerm_comm {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.term.IsTrajectory Y Z a) (t : ℝ)
    (q : EReal) (u : SmoothSection N.bundle.imaginaryPairs) :
    (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
        hv.trajectoryTerm h (t + ⊥) q (hv.isComplexField.sections u) =
      hv.isComplexField.sections
        ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - hv.trajectoryTerm h (t + ⊥) q u) := by
  unfold SliceDatum.UnitForm.IsSmooth.trajectoryTerm
  rw [switchTime_add_bot]
  exact complexHomotopy_one_comm hv.sections_sections u

variable {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {l : Ultrafilter ℝ}
  (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)
  {A B : {B // N.term.IsCritical B}} {c₀ c₁ : ℝ →ᵇ N.ZeroTerm}

section Sign

variable {h : N.term.IsTrajectory A.1 B.1 a} {K : C(EReal × EReal, N.ZeroTerm)}
  (hK : hv.IsTrajectoryTerm h K)

include hK

/-- The terms of the complex linear part of a linearised equation. -/
private theorem diagonal_bot
    (hc₀ : ∀ t (h : N.bundle.IsConnection (a t)), c₀ t = N.term.limitTerm h)
    (hc₁ : ∀ t, c₁ t = v.complexPart (c₀ t)) : diagonal K ⊥ 0 = c₁ := by
  have h1 (t : ℝ) (q : EReal) (hq : q = t) :
      v.complexPart (N.term.limitTerm (h.isConnection_withEnds q)) = c₁ t := by
    subst hq
    exact (congrArg v.complexPart (hc₀ t _).symm).trans (hc₁ t).symm
  exact BoundedContinuousFunction.ext fun t => (diagonal_apply K ⊥ 0 t).trans
    ((hK.apply_eq _ _).trans ((one_sub_smul_add (switchTime_add_bot t) _ _).trans
      (h1 t _ (add_zero _))))

/-- The limits of these terms. -/
private theorem tendsto_diagonal_bot :
    Tendsto (diagonal K ⊥ 0) atBot (𝓝 (v.complexPart (N.term.limitTerm A.2.1))) ∧
      Tendsto (diagonal K ⊥ 0) atTop (𝓝 (v.complexPart (N.term.limitTerm B.2.1))) := by
  have h1 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  have h2 (q : EReal) : K (⊥, q) = v.complexPart (N.term.limitTerm (h.isConnection_withEnds q)) :=
    (hK.apply_eq ⊥ q).trans (one_sub_smul_add rfl _ _)
  have h3 : K (⊥, ⊥) = v.complexPart (N.term.limitTerm A.2.1) := h2 ⊥
  have h4 : K (⊥, ⊤) = v.complexPart (N.term.limitTerm B.2.1) := h2 ⊤
  exact ⟨h3 ▸ tendsto_diagonal h1 (tendsto_coe_add_atBot EReal.zero_ne_top),
    h4 ▸ tendsto_diagonal h1 (tendsto_coe_add_atTop EReal.zero_ne_bot)⟩

include hς

/-- The complex linear part has the complex signs. -/
private theorem isMultiple {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    IsMultiple 1 {N.line (diagonal K ⊥ 0 - .const ℝ (ε • .id ℝ _))} (ς ε (.inr B) (.inr A))
      (complexSigns v.jetStructure v.lpStructure) := by
  have h1 : N.line (diagonal K ⊥ 0 - .const ℝ (ε • .id ℝ _)) ∈
      SliceDatum.endLines v ε (.inr B) (.inr A) := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
    · exact ((tendsto_diagonal_bot hK).2.comp tendsto_neg_atBot_atTop).sub_const _
    · exact ((tendsto_diagonal_bot hK).1.comp tendsto_neg_atTop_atBot).sub_const _
  exact fun p q S hS => (hς.isNormalLine hε).eq_given (mem_range_self B) (mem_range_self A) S
    ((mem_singleton_iff.1 hS).symm ▸ h1)

end Sign

include hl hε₀ hς

/-- **Complex framings** exist and have the sign one. -/
theorem isComplexFraming (h : N.term.IsTrajectory A.1 B.1 a)
    (hc₀ : ∀ t (h : N.bundle.IsConnection (a t)), c₀ t = N.term.limitTerm h)
    (hc₁ : ∀ t, c₁ t = v.complexPart (c₀ t)) :
    (∃ c : Border X X, c.IsComplexFraming (𝒮.operator a fun _ => 1) 𝒮.product 𝒮.product 𝒮.space
      𝒮.space 𝒮.forms) ∧
    ∀ c : Border X X, c.IsComplexFraming (𝒮.operator a fun _ => 1) 𝒮.product 𝒮.product 𝒮.space
      𝒮.space 𝒮.forms → 𝒮.HasSign l c₁ (fun ε => ς ε (.inr B) (.inr A)) c 1 := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm h
  have h0 : 𝒮.pathOperator A.1 B.1 a ⊥ 0 = 𝒮.operator a fun _ => 1 := by
    simp only [pathOperator, switchTime_add_bot, add_zero]
    rfl
  have h1 := isFamily_pathOperator 𝒮 hK
  have h2 (t : ℝ) := trajectoryTerm_comm (hv := hv) h t (t + 0)
  rw [← h0]
  refine ⟨h1.exists_isComplexFraming h2, fun c hc => ?_⟩
  filter_upwards [hl (h1.eventually_hasSign_one h2 hc), hl (Ioc_mem_nhdsGT hε₀)] with δ h3 hδ
  exact ⟨hδ.1, diagonal_bot hK hc₀ hc₁ ▸ h3 hδ.1 (isMultiple hς hK hδ)⟩

end FurtherProofs.Orbifold.SlowOperators
