/-
Signs of the linearised equations along flow lines which are moved.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FlowTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTerm

/-!
# Signs of moved trajectories

The linearised monopole equations along a trajectory have a sign if conditions make them an
isomorphism.  Gauge transformations and translations in time keep this sign if the conditions orient
corresponding solutions in the same way.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.moveJets`: translations of pairs of class `L²_1`.
* `FurtherProofs.MonopoleKnot.SliceDatum.moveLp`: translations of square integrable pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_operator_eq_line`,
  `FurtherProofs.MonopoleKnot.SliceDatum.operator_mem_lines`: the limits of the equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.keepsSigns_lines`: translations keep the signs.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_gaugeField`: **gauge transforms**.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_shift`: **translates**.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Topology Manifold MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Isometries which keep the signs of a class keep those of operators which they carry into it. -/
private theorem sign_carried_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
    {a : E ≃ₗᵢ[ℝ] E} {b : F ≃ₗᵢ[ℝ] F} (h : KeepsSigns a b 𝒟 σ) {k : ℕ}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hi : S.IsInvertible) {T : E →L[ℝ] F}
    (hT : ∀ x, T (a x) = b (corner S x)) (hmem : T ∈ 𝒟) :
    σ (carried a.toContinuousLinearEquiv b.toContinuousLinearEquiv S) = σ S := by
  have h1 : corner (carried a.toContinuousLinearEquiv b.toContinuousLinearEquiv S) = T := by
    rw [corner_carried]
    refine ContinuousLinearMap.ext fun x => ?_
    exact (hT (a.symm x)).symm.trans (congrArg T (a.apply_symm_apply x))
  refine (h.sign_eq (h1.symm ▸ hmem) (isInvertible_carried hi)).symm.trans
    (congrArg (fun S => σ S) ?_)
  refine ContinuousLinearMap.ext fun x => ?_
  show (b.symm (b (S (a.symm (a x.1), x.2)).1), (S (a.symm (a x.1), x.2)).2) = S x
  rw [b.symm_apply_apply, a.symm_apply_apply]

/-- Let isomorphisms keep the sign of `S`.  An operator with the corresponding equation has this
sign if its conditions are positive on solutions which correspond to solutions where those of `S`
are positive. -/
private theorem sign_eq_of_carried {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ)
    {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} {k : ℕ} {s : ℤ} {J : Fin k → E}
    {S S' : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : ∀ J, corner S' (a J) = b (corner S J)) (hmem : corner S' ∈ 𝒟) (hk : σ (carried a b S) = s)
    (hJ : ∀ j, corner S (J j) = 0) (h0 : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det)
    (h0' : 0 < (Matrix.of fun i j => (S' (a (J j), 0)).2 i).det) : σ S' = s := by
  have h1 : corner (carried a b S) = corner S' := by
    rw [corner_carried]
    refine ContinuousLinearMap.ext fun x => ?_
    exact (h (a.symm x)).symm.trans (congrArg (corner S') (a.apply_symm_apply x))
  have h2 (j : Fin k) : carried a b S (a (J j), 0) = (b (S (J j, 0)).1, (S (J j, 0)).2) := by
    show (b (S (a.symm (a (J j)), 0)).1, (S (a.symm (a (J j)), 0)).2) = _
    rw [a.symm_apply_apply]
  have h3 := (hσ.orientation h𝒟).sign_eq_sign_det_mul (z := ⟨_, hmem⟩) rfl rfl h1
    (isInvertible_carried hS) rfl hS' (x := fun j => a (J j))
    (fun j => (h (J j)).trans ((congrArg b (hJ j)).trans (map_zero b)))
    (by simpa only [h2] using h0)
  exact h3.trans ((congrArg (fun s : SignType => (s : ℤ) * _) (sign_pos h0')).trans
    ((one_mul _).trans hk))

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- **The linearised equations along a flow line** converge to those of its ends. -/
theorem exists_operator_eq_line (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) : ∃ B : ℝ →ᵇ D.ZeroTerm,
      D.operator (D.pathEquiv (0, z)) = D.line B ∧
        (∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t)) ∧
          Tendsto B atBot (𝓝 (D.limitTerm hx.1.smooth)) ∧
            Tendsto B atTop (𝓝 (D.limitTerm hy.1.smooth)) := by
  have h := exists_tendsto_limitTerm hx hy hz
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, operator_pathEquiv_eq hx hy hz fun t v => (DFunLike.congr_fun (hB t)
    (v : Completion (SmoothSection D.pairs))).trans (D.limitTerm_coe _ v), hB, h⟩

/-- **The linearised equations along a flow line** have the limits of its ends. -/
theorem operator_mem_lines (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    D.operator (D.pathEquiv (0, z)) ∈ D.lines (-1) (by norm_num) (D.limitTerm hy.1.smooth)
      (D.limitTerm hx.1.smooth) := by
  obtain ⟨B, hB, -, h0, h1⟩ := exists_operator_eq_line hx hy hz
  have h2 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    (tendsto_neg_atBot_atTop).congr fun t => (neg_one_mul t).symm
  have h3 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    (tendsto_neg_atTop_atBot).congr fun t => (neg_one_mul t).symm
  exact ⟨B, h1.comp h2, h0.comp h3, hB⟩

/-- The linearised equations along a gauge transform. -/
private theorem operator_jetTurns (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (g : D.turns)
    (hx' : D.IsNondegenerate (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) x))
    (hy' : D.IsNondegenerate (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) y))
    (J : D.spinc.pairs.jets) :
    D.operator (D.pathEquiv (0, fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t))) (D.jetTurns g J) =
        D.lpTurns g (D.operator (D.pathEquiv (0, z)) J) := by
  have h := exists_operator_eq_line hx hy hz
  have h' := exists_operator_eq_line hx' hy' (hz.gaugeField D.contMDiff_field D.field_ne_zero
    D.isTame hx.1.smooth hy.1.smooth (coe_mem_gaugeGroup g))
  obtain ⟨B, hB, h1, -⟩ := h
  obtain ⟨B', hB', h1', -⟩ := h'
  have h2 := line_jetTurns g (c := B) (c' := B') (fun t => by
    rw [h1, h1']
    exact carriesTerm_limitTerm g _ _) J
  exact (DFunLike.congr_fun hB' _).trans (h2.trans (congrArg (D.lpTurns g)
    (DFunLike.congr_fun hB J).symm))

variable (D) in
/-- Pairs of class `L²_1` over the cylinder are moved by the time `c`. -/
def moveJets (c : ℝ) : D.spinc.pairs.jets ≃ₗᵢ[ℝ] D.spinc.pairs.jets :=
  MetricFrame.End.moveJets (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) D.isIdentification_pairs c

variable (D) in
/-- Square integrable pairs over the cylinder are moved by the time `c`. -/
def moveLp (c : ℝ) : Lp PairSpace 2 D.metric.cylinder.volume ≃ₗᵢ[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume :=
  (D.metric.cylinderEnd (-1) (by norm_num)).moveLp PairSpace c

/-- The slice terms of a moved operator are those at other times. -/
theorem line_moveJets (c : ℝ) (B : ℝ →ᵇ D.ZeroTerm) (J : D.spinc.pairs.jets) :
    D.line B (D.moveJets c J) =
      D.moveLp c (D.line (B.compContinuous ⟨(· + -c), by fun_prop⟩) J) := by
  have h := MetricBundle.lineOperator_moveJets (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs c B J
  exact h

private theorem limitTerm_congr {x x' : MonopoleFloer.Field D.Slice} (h : x = x')
    {hx : IsSmoothField x} {hx' : IsSmoothField x'} : D.limitTerm hx = D.limitTerm hx' := by
  subst h
  rfl

/-- The linearised equations along a translate. -/
private theorem operator_moveJets (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {c : ℝ}
    (hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y fun t => z (t + c))
    (J : D.spinc.pairs.jets) : D.operator (D.pathEquiv (0, fun t => z (t + c))) (D.moveJets c J) =
      D.moveLp c (D.operator (D.pathEquiv (0, z)) J) := by
  have h := exists_operator_eq_line hx hy hz
  have h' := exists_operator_eq_line hx hy hz'
  obtain ⟨B, hB, h1, -⟩ := h
  obtain ⟨B', hB', h1', -⟩ := h'
  have h2 : B'.compContinuous ⟨(· + -c), by fun_prop⟩ = B :=
    BoundedContinuousFunction.ext fun t => (h1' (t + -c)).trans
      ((limitTerm_congr (congrArg z (neg_add_cancel_right t c))).trans (h1 t).symm)
  exact (DFunLike.congr_fun hB' _).trans ((line_moveJets c B' J).trans (congrArg (D.moveLp c)
    ((congrArg (D.line · J) h2).trans (DFunLike.congr_fun hB J).symm)))

variable {σ τ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)} {C : Set D.Label}
  (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : D.Label => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns C τ σ)
  {k : ℕ} {S S' : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)} {J : Fin k → D.spinc.pairs.jets}

/-- The operators with given limits are comparable Fredholm operators. -/
theorem isOperatorClass_lines {β₀ β₁ : D.ZeroTerm}
    (h₀ : (D.line (.const ℝ β₀)).IsInvertible) (h₁ : (D.line (.const ℝ β₁)).IsInvertible) :
    IsOperatorClass (D.lines (-1) (by norm_num) β₀ β₁) := by
  have h := MetricBundle.isOperatorClass_lineOperators
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (β₀ := β₀) (β₁ := β₁)
  exact h h₀ h₁

include hσ

/-- **Gauge transforms of trajectories** have the same signs. -/
theorem sign_gaugeField (hD : D.HasRegularLines) {x y : D.Monopole}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) (g : D.turns)
    (hS : corner S = D.operator (D.pathEquiv (0, z))) (hi : S.IsInvertible)
    (hS' : corner S' = D.operator (D.pathEquiv (0, fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t)))) (hi' : S'.IsInvertible)
    (hJ : ∀ j, D.operator (D.pathEquiv (0, z)) (J j) = 0)
    (h0 : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det)
    (h0' : 0 < (Matrix.of fun i j => (S' (D.jetTurns g (J j), 0)).2 i).det) :
    σ (.inl (g • y)) (.inl (g • x)) S' = σ (.inl y) (.inl x) S := by
  have hN (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have hz' := hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame x.2.smooth y.2.smooth
    (coe_mem_gaugeGroup g)
  have h1 (J : D.spinc.pairs.jets) : corner S' (D.jetTurns g J) = D.lpTurns g (corner S J) :=
    (DFunLike.congr_fun hS' _).trans ((operator_jetTurns (hN x) (hN y) hz g (hN (g • x))
      (hN (g • y)) J).trans (congrArg (D.lpTurns g) (DFunLike.congr_fun hS J).symm))
  have h2 : corner S ∈ D.lines (-1) (by norm_num) (Label.term (.inl y)) (Label.term (.inl x)) :=
    (congrArg (· ∈ _) hS).mpr (operator_mem_lines (hN x) (hN y) hz)
  have h3 : corner S' ∈ D.lines (-1) (by norm_num) (Label.term (.inl (g • y)))
      (Label.term (.inl (g • x))) :=
    (congrArg (· ∈ _) hS').mpr (operator_mem_lines (hN (g • x)) (hN (g • y)) hz')
  exact sign_eq_of_carried (isOperatorClass_lines (isInvertible_line hD (.inl (g • y)))
    (isInvertible_line hD (.inl (g • x)))) (hσ.orients _ _) hi hi' h1 h3
    ((hσ.isKept g (.inl y) (.inl x) S h2 hi).trans (one_mul _))
      (fun j => (DFunLike.congr_fun hS (J j)).trans (hJ j)) h0 h0'

omit hσ in
theorem isFlowLine_shift (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (c : ℝ) : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y fun t => z (t + c) where
  smooth := isSmoothFamily_shift hz.smooth c
  flow t := (timeDeriv_shift z c t).trans (hz.flow _)
  tendsto_atBot := ⟨fun v ε hε => (tendsto_atBot_add_const_right _ c tendsto_id).eventually
    (hz.tendsto_atBot.1 v ε hε), fun v ε hε => (tendsto_atBot_add_const_right _ c
      tendsto_id).eventually (hz.tendsto_atBot.2 v ε hε)⟩
  tendsto_atTop := ⟨fun v ε hε => (tendsto_atTop_add_const_right _ c tendsto_id).eventually
    (hz.tendsto_atTop.1 v ε hε), fun v ε hε => (tendsto_atTop_add_const_right _ c
      tendsto_id).eventually (hz.tendsto_atTop.2 v ε hε)⟩

omit hσ in
/-- Translations keep the signs of operators with given limits. -/
theorem keepsSigns_lines {β₀ β₁ : D.ZeroTerm}
    (h₀ : (D.line (.const ℝ β₀)).IsInvertible) (h₁ : (D.line (.const ℝ β₁)).IsInvertible)
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hσ : Orients (D.lines (-1) (by norm_num) β₀ β₁) σ) (c : ℝ) :
    KeepsSigns (D.moveJets c) (D.moveLp c) (D.lines (-1) (by norm_num) β₀ β₁) σ := by
  have h := MetricBundle.keepsSigns_lineOperators (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (isOperatorClass_lines h₀ h₁) hσ c
  exact h

/-- **Translates of trajectories** have the same signs. -/
theorem sign_shift (hD : D.HasRegularLines) {x y : D.Monopole}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) (c : ℝ)
    (hS : corner S = D.operator (D.pathEquiv (0, z))) (hi : S.IsInvertible)
    (hS' : corner S' = D.operator (D.pathEquiv (0, fun t => z (t + c)))) (hi' : S'.IsInvertible)
    (hJ : ∀ j, D.operator (D.pathEquiv (0, z)) (J j) = 0)
    (h0 : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det)
    (h0' : 0 < (Matrix.of fun i j => (S' (D.moveJets c (J j), 0)).2 i).det) :
    σ (.inl y) (.inl x) S' = σ (.inl y) (.inl x) S := by
  have hN (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have hz' := isFlowLine_shift hz c
  have h1 (J : D.spinc.pairs.jets) : corner S' (D.moveJets c J) = D.moveLp c (corner S J) :=
    (DFunLike.congr_fun hS' _).trans ((operator_moveJets (hN x) (hN y) hz hz' J).trans
      (congrArg (D.moveLp c) (DFunLike.congr_fun hS J).symm))
  have h2 : corner S' ∈ D.lines (-1) (by norm_num) (Label.term (.inl y)) (Label.term (.inl x)) :=
    (congrArg (· ∈ _) hS').mpr (operator_mem_lines (hN x) (hN y) hz')
  have hix := isInvertible_line hD (.inl x)
  have hiy := isInvertible_line hD (.inl y)
  exact sign_eq_of_carried (a := (D.moveJets c).toContinuousLinearEquiv)
    (b := (D.moveLp c).toContinuousLinearEquiv) (isOperatorClass_lines hiy hix) (hσ.orients _ _) hi
    hi' h1 h2
    (sign_carried_eq (keepsSigns_lines hiy hix (hσ.orients _ _) c) hi h1 h2)
      (fun j => (DFunLike.congr_fun hS (J j)).trans (hJ j)) h0 h0'

end SliceDatum

end FurtherProofs.MonopoleKnot
