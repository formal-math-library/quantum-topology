/-
Gauge transformations keep coherent signs of the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingSymmetry
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.AtSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeLimits

/-!
# Gauge transformations and signs

A gauge transformation between monopoles which tend to given monopoles at the ends of a
four-manifold is a limit of gauge transformations which do not depend on the time far out.  So it
carries the linearised equations to those with other limits, and it carries their coherent signs
along.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.fieldOperator_mem_operators`: **the linearised
  equations** at monopoles with given limits have these limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.areGaugeSigns`: **all gauge transformations keep
  coherent signs** if those which do not depend on the time far out keep them for some limits.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- Gauge transformations between fields which tend to monopoles are limits of gauge transformations
which do not depend on the time far out. -/
private theorem exists_isConstantFarOut {B B' : ∀ k, (N k).Monopole} {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) (hvB : v ∈ W.near B) (g : boundedGaugeGroup T)
    (hg : turn g v ∈ W.near B') : ∃ s : ∀ k, (N k).turns, (∀ k, s k • B k = B' k) ∧
      ∀ δ > 0, ∃ g' : boundedGaugeGroup T, W.IsConstantFarOut g' s ∧
        ‖(turnJets S g' : S.pairs.jets →L[ℝ] S.pairs.jets) - turnJets S g‖ ≤ δ ∧
        ∀ f, ‖turnLp g' f - turnLp g f‖ ≤ δ * ‖f‖ := by
  obtain ⟨s, hs, h⟩ := W.exists_norm_turnJets_sub_le hv hvB g hg
  refine ⟨fun k => ⟨fun y => ⟨(s k).1 y, mem_sphere_zero_iff_norm.2 ((s k).2.2 y)⟩, (s k).2.1⟩,
    fun k => Subtype.ext (hs k).symm, fun δ hδ => ?_⟩
  obtain ⟨g', ⟨R, hR⟩, h'⟩ := h δ hδ
  exact ⟨g', ⟨R, fun k t y ht => Subtype.ext (hR k t y ht)⟩, h'⟩

/-- The operators with given limits are closed. -/
theorem isClosed_operators (hN : ∀ k, (N k).IsRegular) (x : ∀ k, (N k).Label) (G : T.Metric) :
    IsClosed (W.operators x G) := by
  classical
  exact isClosed_endClass fun k =>
    (((W.hasEnds_isMoving hN).1 G).isGlueing x k (x k)).isExhausting

/-- Gauge transformations carry operators with limits to such operators. -/
private theorem comp_comp_mem_of_mem_near (hN : ∀ k, (N k).IsRegular) {B B' : ∀ k, (N k).Monopole}
    {v : M → PairSpace} (hv : S.pairs.IsSmooth v) (hvB : v ∈ W.near B) (g : boundedGaugeGroup T)
    (hg : turn g v ∈ W.near B') {G : T.Metric} {K : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (hK : K ∈ W.operators (fun k => .inl (B k)) G) :
    (turnLp g).toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
      (turnJets S g).symm.toContinuousLinearMap ∈ W.operators (fun k => .inl (B' k)) G := by
  obtain ⟨s, hs, h1⟩ := W.exists_isConstantFarOut hv hvB g hg
  exact comp_comp_mem_of_limit (W.isClosed_operators hN _ G) fun δ hδ => (h1 δ hδ).elim fun g' h =>
    ⟨turnJets S g', (turnLp g').toContinuousLinearEquiv,
      W.comp_comp_mem_operators h.1 (fun k => congrArg Sum.inl (hs k)) hK, h.2.1,
      ContinuousLinearMap.opNorm_le_bound _ hδ.le h.2.2⟩

/-- **The linearised equations** at monopoles with given limits have these limits. -/
theorem fieldOperator_mem_operators (hN : ∀ k, (N k).IsRegular) {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : S.Family Λ} (hP : P.IsCylindrical W)
    (B : ∀ k, (N k).Monopole) {z : Λ × (M → PairSpace)} (hz : z ∈ P.solutions (W.near B)) :
    (P.problem fun _ _ => ()).fieldOperator z ∈
      W.operators (fun k => .inl (B k)) (hP.metricAt z.1) := by
  obtain ⟨w, hw, h, B', hB', h'⟩ := W.exists_isAsymptotic_of_mem_withLimits hN hP.hasEnds hz.1
    (W.near_subset B hz.2)
  obtain ⟨g, hg⟩ := exists_turn_eq hw hz.1.isField ((equivalence_isGaugeEquivalent T).symm h)
  obtain ⟨l, v⟩ := z
  obtain rfl : turn g w = v := hg
  have hw' : (P.problem fun _ _ => ()).IsSolution (l, w) := ⟨hw, (P.isGaugeInvariant_problem
    (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)).equation_eq_zero hz.1 h,
      rfl⟩
  have h1 : IsAsymptotic W.toEnd w fun k => (⟨B' k, (hB' k).isGenerator⟩ : (N k).Monopole).1 := h'
  rw [fieldOperator_turn hN hP.hasEnds hw' g]
  exact W.comp_comp_mem_of_mem_near hN hw.1 h1.mem_near g hz.2
    (h1.fieldOperator_mem_operators hP rfl)

variable [DecidableEq κ] {W} {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ} {σ : (∀ k, (N k).Label) → T.Metric →
    BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  (hN : ∀ k, (N k).IsRegular)
  (h₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
  (hΓ : ∀ k (g : (N k).turns) s t,
    IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t)
      ((σ₀ k (g • s) (g • t)).carried ((N k).jetTurns g).symm ((N k).lpTurns g).symm))
  (hχ : ∀ x k t, χ x k t * χ x k t = 1)
  (hχ' : ∀ (s : ∀ k, (N k).turns) x k t, χ (fun k => s k • x k) k (s k • t) = χ x k t)
  (hσ : W.AreCoherent χ σ₀ σ) {x₀ : ∀ k, (N k).Label} {G₀ : T.Metric}
include hN h₀ hΓ hχ hχ' hσ

/-- **Gauge transformations which do not depend on the time far out** keep coherent signs if they
keep them for some limits and for some metric. -/
theorem carriesSigns_of_isConstantFarOut {g : boundedGaugeGroup T} {s : ∀ k, (N k).turns}
    (hg : W.IsConstantFarOut g s) (h : IsMultiple 1 (W.operators x₀ G₀) (σ x₀ G₀)
      ((σ (fun k => s k • x₀ k) G₀).carried (turnJets S g).symm
        (turnLp g).toContinuousLinearEquiv.symm)) {x x' : ∀ k, (N k).Label}
    (hs : ∀ k, s k • x k = x' k) (G : T.Metric) : CarriesSigns (W.operators x G) (σ x G)
      (W.operators x' G) (σ x' G) (turnJets S g) (turnLp g).toContinuousLinearEquiv := by
  obtain rfl := funext hs
  exact IsEndSymmetry.carriesSigns (fun G => W.isEndSymmetry hg hΓ (hχ' s) G)
    (W.hasEnds_isMoving hN).1 h₀ hχ hσ.orientsMoving hσ.multiplies h x G

variable (h : ∀ (g : boundedGaugeGroup T) s, W.IsConstantFarOut g s →
    IsMultiple 1 (W.operators x₀ G₀) (σ x₀ G₀) ((σ (fun k => s k • x₀ k) G₀).carried
      (turnJets S g).symm (turnLp g).toContinuousLinearEquiv.symm))
include h

private theorem carriesSigns_of_mem_near {B B' : ∀ k, (N k).Monopole} {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) (hvB : v ∈ W.near B) (g : boundedGaugeGroup T)
    (hg : turn g v ∈ W.near B') (G : T.Metric) :
    CarriesSigns (W.operators (fun k => .inl (B k)) G) (σ (fun k => .inl (B k)) G)
      (W.operators (fun k => .inl (B' k)) G) (σ (fun k => .inl (B' k)) G) (turnJets S g)
        (turnLp g).toContinuousLinearEquiv := by
  obtain ⟨s, hs, h1⟩ := W.exists_isConstantFarOut hv hvB g hg
  exact carriesSigns_of_limit ((hσ.orientsMoving _).orients G)
    ((hσ.orientsMoving _).isOperatorClass G)
    (W.isClosed_operators hN _ G) fun δ hδ => (h1 δ hδ).elim fun g' h' =>
      ⟨turnJets S g', (turnLp g').toContinuousLinearEquiv,
        carriesSigns_of_isConstantFarOut hN h₀ hΓ hχ hχ' hσ h'.1 (h g' s h'.1)
          (fun k => congrArg Sum.inl (hs k)) G, h'.2.1,
        ContinuousLinearMap.opNorm_le_bound _ hδ.le h'.2.2⟩

/-- **All gauge transformations keep coherent signs** if those which do not depend on the time far
out keep them for some limits and for some metric. -/
theorem areGaugeSigns : AreGaugeSigns (gaugeJets S) gaugeLp W.fieldsNear S.metricOperator
    (fun B => W.operators fun k => .inl (B k)) fun B => σ fun k => .inl (B k) where
  orientsMoving _ := hσ.orientsMoving _
  carriesSigns {_ _ v} g G hv hg :=
    carriesSigns_of_mem_near hN h₀ hΓ hχ hχ' hσ h v.2.1 hv g hg G

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
