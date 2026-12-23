/-
The linearised equations along a path of pairs are Fredholm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.DiracTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# The linearised equations along a path are Fredholm

Let `b` be a smooth path that is constant near both ends, with non-degenerate monopoles as its
limits.  The derivative of the equations with gauge fixing near `b`, on sections of class `L²_2`, is
the restriction of an operator of Dirac type on the sections of class `L²_1`.  That operator differs
from the one at `b` by a compact operator, so it is Fredholm.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isRegularRestriction`: the theorem.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot InstantonKnot.MetricBundle

/-- The values of a sum of operators. -/
private theorem jetValue_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T W} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L L' : X →L[ℝ] F.jets} {x : X} {f g : M → W} (h : F.jetValue (L x) =ᵐ[T.volume] f)
    (h' : F.jetValue (L' x) =ᵐ[T.volume] g) :
    F.jetValue ((L + L') x) =ᵐ[T.volume] fun y => f y + g y := by
  rw [_root_.add_apply, map_add]
  exact (Lp.coeFn_add _ _).trans (h.add h')

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b : ℝ → MonopoleFloer.Field D.Slice}
  {u v w : ℝ × D.Slice → PairSpace}
  {J : D.spinc.pairs.secondJets} {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- The values of the derivative of the perturbation. -/
private theorem eq_jetValue_of_isTermDeriv {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {l : Λ} (hb : IsSmoothFamily b)
    {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hB : (D.family Λ).IsTermDeriv l (D.pathEquiv (0, b)) B) (w : D.spinc.pairs.testSections) :
    B (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
      D.spinc.targets.jetValue (D.pathJet (IsSmoothMap.lineDerivative
        (IsTame.isSmoothMap D.isTame) ⟨b, hb⟩ (D.slicePaths w))) := by
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (0, b)) :=
    isSmooth_pathEquiv.2 (contMDiff_const.prodMk_space (hb.1.prodMk_space hb.2))
  refine Lp.ext ?_
  filter_upwards [hB (D.spinc.pairs.toJet (D.spinc.pairs.testJet w)) w.1
    (isSecondJet_testJet w).fst, (D.isJet_pathJet (IsSmoothMap.lineDerivative
      (IsTame.isSmoothMap D.isTame) ⟨b, hb⟩ (D.slicePaths w))).fst_ae_eq] with x h1 h2
  have h3 := hasDerivAt_slices (IsTame.isSmoothMap D.isTame) hs w.2.1 x
  simp only [family_term] at h1
  have h4 := congrArg Prod.snd (D.pathEquiv.symm_apply_apply (0, b))
  refine (h1.unique h3).trans (Eq.trans (congrArg (fun z => D.pathEquiv (0, z) x) (funext fun t =>
    ?_)) h2.symm)
  exact (congrArg (fieldDerivative D.perturbation _) (congrFun h4 t)).trans
    (IsSmoothMap.lineDerivative_apply (IsTame.isSmoothMap D.isTame) ⟨b, hb⟩ (D.slicePaths w) t).symm

/-- The linearised equations at the path. -/
private theorem exists_isFredholm_base {D : SliceDatum} {C : Set (MonopoleFloer.Field D.Slice)}
    {b : ℝ → MonopoleFloer.Field D.Slice} (hC : ∀ x ∈ C, D.IsNondegenerate x) (hb : IsBasePath C b)
    (hm : MemLp (fun y => (pairProduct (D.pathEquiv (0, b) y)).toContinuousLinearMap) ∞
      D.metric.cylinder.volume) :
    ∃ B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume,
      (∀ w, B (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
        D.spinc.targets.jetValue (D.pathJet (IsSmoothMap.lineDerivative
          (IsTame.isSmoothMap D.isTame) ⟨b, hb.smooth⟩ (D.slicePaths w)))) ∧
      (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm + B)).IsFredholm := by
  refine hb.exists_eq_left.elim fun x hx => hb.exists_eq_right.elim fun y hy => ?_
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (0, b)) :=
    isSmooth_pathEquiv.2 (contMDiff_const.prodMk_space (hb.smooth.1.prodMk_space hb.smooth.2))
  let r : ∀ k, MonopoleFloer.Field (D.cylinder.toEnd k).datum.Slice
    | .inl _ => x
    | .inr _ => y
  have hr (k) : (D.cylinder.toEnd k).datum.IsNondegenerate (r k) := by
    rcases k with k | k
    exacts [hC x hx.1, hC y hy.1]
  have hu (k t) (ht : 0 < (D.cylinder.toEnd k).sign * t) :
      (D.cylinder.toEnd k).time (D.pathEquiv (0, b)) t = 0 ∧
        (D.cylinder.toEnd k).slice (D.pathEquiv (0, b)) t = r k := by
    have h1 (a : ℝ) := D.pathEquiv_symm_translate (D.pathEquiv (0, b)) a
    rw [D.pathEquiv.symm_apply_apply] at h1
    rcases k with k | k
    · have ht : 0 < -1 * t := ht
      exact ⟨congrFun (congrArg Prod.fst (h1 (-1))) t,
        (congrFun (congrArg Prod.snd (h1 (-1))) t).trans (hx.2 _ (by linarith))⟩
    · have ht : 0 < 1 * t := ht
      exact ⟨congrFun (congrArg Prod.fst (h1 1)) t,
        (congrFun (congrArg Prod.snd (h1 1)) t).trans (hy.2 _ (by linarith))⟩
  refine (SpincBundle.Family.exists_isTermDeriv D.cylinder.isEndSystem (D.isAdapted_family ℝ)
    0 hs (fun k => (hr k).1.smooth) fun k =>
      ⟨0, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (hu k) 1⟩).elim fun B hB => ?_
  exact ⟨B, eq_jetValue_of_isTermDeriv hb.smooth hB.1, hB.1.isFredholm D.cylinder.isEndSystem
    (fun k => (hr k).1) (fun k => (hr k).2) (D.isAdapted_family ℝ) hs hu hB.2 hm⟩

/-- The derivative of the perturbation near the path. -/
private theorem exists_operator_near (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    {B₀ : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hB₀ : ∀ w, B₀ (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
        D.spinc.targets.jetValue (D.pathJet (IsSmoothMap.lineDerivative
          (IsTame.isSmoothMap D.isTame) ⟨b, hb.smooth⟩ (D.slicePaths w)))) :
    ∃ (B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume)
      (β : D.spinc.pairs.jets →L[ℝ] D.spinc.targets.jets),
      (∀ J, D.spinc.targets.jetValue (β J) = B (D.spinc.pairs.jetValue J)) ∧
      (∀ w : D.spinc.pairs.testSections, β (D.spinc.pairs.toJet (D.spinc.pairs.testJet w)) =
        D.pathJet (IsSmoothMap.lineDerivative (IsTame.isSmoothMap D.isTame)
          (⟨b, hb.smooth⟩ + ⟨_, isSmoothFamily_slices hJ.fst.isSmooth⟩) (D.slicePaths w))) ∧
      IsCompactOperator ((B - B₀) ∘L D.spinc.pairs.jetValue) := by
  have h₁ : EventuallyConst b atTop := hb.exists_eq_right.elim fun x hx =>
    (eventuallyConst_iff_exists_eventuallyEq.2
      ⟨x, (eventually_ge_atTop 1).mono fun t ht => hx.2 t ht⟩)
  have h₂ : EventuallyConst b atBot := hb.exists_eq_left.elim fun x hx =>
    (eventuallyConst_iff_exists_eventuallyEq.2
      ⟨x, (eventually_le_atBot (-1)).mono fun t ht => hx.2 t ht⟩)
  have h3 := tendsto_pathNormNat_slices hJ
  have h4 := totallyBounded_range_shiftPath (he := D.isLocalFrameOn) (b := ⟨b, hb.smooth⟩) h₁ h₂ h3
  refine (exists_lineOperator D.isTame h4).elim fun B h => h.elim fun β hβ => ?_
  refine ⟨B, β, hβ.1, hβ.2, isCompactOperator_lineOperator_sub D.isTame h4 ?_ ?_
    (fun w => (hβ.1 _).symm.trans (congrArg _ (hβ.2 w))) hB₀⟩
  · rw [← range_comp]
    exact (finite_range_shiftPath 2 h₁ h₂).totallyBounded
  · simpa only [add_sub_cancel_left] using h3

/-- The derivative of the equations with gauge fixing on smooth sections. -/
private theorem jetValue_fderiv_add (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    (hF : DifferentiableAt ℝ F J) (hF' : D.IsEquationMap b D.perturbation F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    {B₁ : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (w : D.spinc.pairs.testSections)
    (hB₁ : B₁ (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
      D.spinc.targets.jetValue (D.pathJet (IsSmoothMap.lineDerivative
        (IsTame.isSmoothMap D.isTame) (⟨b, hb.smooth⟩ +
          ⟨_, isSmoothFamily_slices hJ.fst.isSmooth⟩) (D.slicePaths w)))) :
    D.spinc.targets.jetValue ((fderiv ℝ F J + B) (D.spinc.pairs.testJet w))
      =ᵐ[D.metric.cylinder.volume] fun x => ∑ i, pairSymbol i (D.spinc.pairs.deriv i w.1 x) +
        (pairProduct ((D.pathEquiv (0, b) + v) x) (w.1 x) +
          B₁ (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) x) := by
  have hw := isSecondJet_testJet w
  have h1 := hF'.jetValue_fderiv (IsTame.isSmoothMap D.isTame)
    (isBoundedSection_pathEquiv hb).isBounded.isSmooth hF hJ hw
  have h2 := hB _ _ hw
  have h3 := (EventuallyEq.of_eq (congrArg (fun f : Lp PairSpace 2 D.metric.cylinder.volume => ⇑f)
    hB₁)).trans (D.isJet_pathJet _).fst_ae_eq
  have h4 : (D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 = b + (D.pathEquiv.symm v).2 := by
    have h := map_add D.pathLinear.symm (D.pathLinear (0, b)) v
    rw [D.pathLinear.symm_apply_apply] at h
    exact congrArg Prod.snd h
  have h5 : (fun t => fieldDerivative D.perturbation ![(D.pathEquiv.symm w.1).2 t]
      ((D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 t)) = (IsSmoothMap.lineDerivative
        (IsTame.isSmoothMap D.isTame) (⟨b, hb.smooth⟩ + ⟨_, isSmoothFamily_slices hJ.fst.isSmooth⟩)
          (D.slicePaths w)).1 := funext fun t => by
    rw [h4, IsSmoothMap.lineDerivative_apply]
    rfl
  refine (jetValue_add_apply h1 h2).trans ?_
  filter_upwards [h3] with x hx
  refine (add_right_comm _ _ _).trans ((congrArg₂ (· + ·) (sub_add_cancel _ _)
    ((congrArg (fun z => D.pathEquiv (0, z) x) h5).trans hx.symm)).trans (add_assoc _ _ _))

/-- The theorem for the perturbation of the datum. -/
private theorem exists_isRegularRestriction_perturbation (hC : ∀ x ∈ C, D.IsNondegenerate x)
    (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hv : D.IsBoundedSection v)
    (hF : DifferentiableAt ℝ F J) (hF' : D.IsEquationMap b D.perturbation F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) :
    ∃ L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume, L.IsFredholm ∧
      IsRegularRestriction D.spinc.pairs.toJet D.spinc.targets.jetValue L (fderiv ℝ F J + B) := by
  have hub := (isBoundedSection_pathEquiv hb).isBounded
  have hu : D.spinc.pairs.IsBounded (D.pathEquiv (0, b) + v) := hub.add hv.isBounded
  refine (exists_isFredholm_base hC hb (hub.memLp pairProduct)).elim fun B₀ hB₀ => ?_
  refine (exists_operator_near hb hJ hB₀.1).elim fun B₁ h => h.elim fun β hβ => ?_
  refine D.metric.exists_isSobolevPiece_cylinder.elim fun c hc => ?_
  refine D.metric.exists_isEndSystem_cylinder.elim fun τ hτ => ?_
  refine (exists_isCurvatureBound_of_translate D.isIdentification_pairs).elim fun N hN => ?_
  refine (exists_isCurvatureBound_of_translate fun a => (D.isIdentification_pairs a).forms).elim
    fun N' hN' => ?_
  refine ⟨D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ (hu.memLp pairProduct) + B₁),
    isFredholm_diracOperator_add hub hv.isBounded (J := D.spinc.pairs.toJet J) hJ.fst
      (D.spinc.pairs.isEmbedded hc) hB₀.2 hβ.2.2 _, ?_⟩
  exact D.spinc.isParallelSymbol_pairSymbol.isRegularRestriction_of_testSections
    isDiracSymbol_pairSymbol D.spinc.isParallelPairing_pairProduct hτ.isSecondExhaustion hN hN' hu
    hβ.1 fun w => jetValue_fderiv_add hb hJ hF hF' hB w
      ((hβ.1 _).symm.trans (congrArg _ (hβ.2.1 w)))

/-- **The linearised equations are Fredholm** for non-degenerate limits, and their solutions are
regular. -/
theorem exists_isRegularRestriction (hp : IsTame D.isLocalFrameOn D.field p)
    (hpC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hv : D.IsBoundedSection v)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) :
    ∃ L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume, L.IsFredholm ∧
      IsRegularRestriction D.spinc.pairs.toJet D.spinc.targets.jetValue L (fderiv ℝ F J + B) :=
  exists_isRegularRestriction_perturbation (D := {D with perturbation := p, isTame := hp}) hpC hb hJ
    ⟨hv.isBounded, hv.isBounded_gradient⟩ (hF.differentiable (by simp) J) hF' hB

end FurtherProofs.MonopoleKnot.SliceDatum
