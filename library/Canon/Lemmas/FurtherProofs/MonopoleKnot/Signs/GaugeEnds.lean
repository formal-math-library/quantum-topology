/-
Gauge transformations which do not depend on the time far out on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TurnedOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Gauge transformations which are constant far out

On the ends of a four-manifold a gauge transformation may be equal to gauge transformations of the
slices.  It carries operators with limits at the ends to such operators, and the gauge
transformations of the slices carry the limits to each other.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsConstantFarOut W g s`: far out the gauge
  transformation `g` is equal to the gauge transformations `s` of the slices.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.comp_comp_mem_operators`: the operators with given
  limits are carried to each other.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isEndSymmetry`: the cuts of the ends and the signs
  over the cylinders are kept.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

/-- An operator which is carried along up to a term of order zero. -/
private theorem comp_comp_sub_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} {c : G ≃L[ℝ] G} {D : E →L[ℝ] F} {R : G →L[ℝ] F} {v : E →L[ℝ] G}
    (h : ∀ J, D (a J) = b (D J + R (v J))) (hv : ∀ J, v (a J) = c (v J)) :
    b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap - D =
      (-(b.toContinuousLinearMap ∘L R ∘L c.symm.toContinuousLinearMap)) ∘L v := by
  ext1 K
  obtain ⟨J, rfl⟩ := a.surjective K
  simp [h, hv]

private theorem comp_comp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} {D D' : E →L[ℝ] F}
    (h : ∀ J, D' (a J) = b (D J)) :
    b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap = D' := by
  ext1 K
  obtain ⟨J, rfl⟩ := a.surjective K
  simp [h]

/-- Gauge transformations of the slice carry the operators over the cylinder to each other. -/
theorem SliceDatum.comp_operator_comp {N : SliceDatum} (g : N.turns) (s : N.Label) :
    (N.lpTurns g).toContinuousLinearMap ∘L s.operator ∘L (N.jetTurns g).symm.toContinuousLinearMap =
      (g • s).operator :=
  comp_comp_eq (SliceDatum.line_jetTurns g fun _ => SliceDatum.carriesTerm_smul g s)

/-- The symbol is complex linear on spinors. -/
private theorem metricSymbol_turnPair (m : Matrix (Fin 4) (Fin 4) ℝ) (z : ℂ)
    (v : PiLp 2 fun _ : Fin 4 => PairSpace) :
    metricSymbol m (toLp 2 fun i => turnPair z (v i)) = turnPair z (metricSymbol m v) := by
  have h1 (i : Fin 4) (p : PairSpace) :
      pairSymbol i (turnPair z p) = turnPair z (pairSymbol i p) := by
    refine ofLp_injective 2 (Prod.ext rfl ?_)
    show cliffordSymbol i (phase z p.snd) = phase z (cliffordSymbol i p.snd)
    rw [cliffordSymbol_apply, cliffordSymbol_apply, clifford_phase]
  have h2 (p : PairSpace) : matrixMap m (turnPair z p) = turnPair z (matrixMap m p) := rfl
  rw [metricSymbol, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, symbolMap_apply,
    symbolMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MetricBundle.gradientMap_apply, MetricBundle.gradientMap_apply, ← h1, map_sum (turnPair z)]
  simp only [h2, map_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The one-forms with values in `V` which a one-form and an element of `V` give. -/
private def formTerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V) :
    (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] V →L[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).smulRight
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => V).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin 4 => V) i ∘L J)

private theorem formTerm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)
    (a : PiLp 2 fun _ : Fin 4 => ℝ) (p : V) (i : Fin 4) : formTerm J a p i = a i • J p := by
  simp [formTerm, Pi.single_apply, Finset.sum_apply]

private theorem memLp_formTerm {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V) {a : X → PiLp 2 fun _ : Fin 4 => ℝ}
    (ha : MemLp a ∞ μ) : MemLp (fun x => formTerm J (a x)) ∞ μ :=
  (formTerm J).comp_memLp' ha

private theorem memLp_gaugeForm (g : boundedGaugeGroup T) :
    MemLp (gaugeForm T fun y => (g.1 y : ℂ)) ∞ T.volume := by
  obtain ⟨C, hC⟩ := g.2.2
  have h1 := (isSmooth_gaugeForm (T := T) g.2.1 fun x => (g.1 x).norm_coe).stronglyMeasurable
  exact memLp_top_of_bound h1.aestronglyMeasurable C (ae_of_all _ hC)

/-- **Gauge transformations change the principal part** by a term of order zero. -/
private theorem exists_metricOperator_turnJets [BoundarylessManifold I M] [T2Space M]
    (G : T.Metric) (g : boundedGaugeGroup T) :
    ∃ R : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume, ∀ J,
      S.metricOperator G (turnJets S g J) =
        turnLp g (S.metricOperator G J + R (S.pairs.jetValue J)) := by
  refine S.pairs.exists_metricOperator_eq continuous_metricSymbol G
    (φ := (turnJets S g).toContinuousLinearMap)
    (b := (turnLp g).toContinuousLinearEquiv.toContinuousLinearMap)
    (memLp_formTerm (turnPair Complex.I - turnPair 0) (memLp_gaugeForm g))
    (fun J w => isJet_turnJets g) (coeFn_turnLp g) fun w hw x => ?_
  rw [← metricSymbol_turnPair]
  refine congrArg _ (PiLp.ext fun i => ?_)
  have h1 (p : PairSpace) : turnPair (g.1 x) ((turnPair Complex.I - turnPair 0) p) =
      toLp 2 (0, phase (Complex.I * g.1 x) p.snd) := by
    refine ofLp_injective 2 (Prod.ext (sub_self p.fst) ?_)
    show phase (g.1 x) (phase Complex.I p.snd - phase 0 p.snd) = _
    rw [map_zero, LinearMap.zero_apply, sub_zero, mul_comm, phase_mul]
  show S.pairs.deriv i (fun y => turnPair (g.1 y) (w y)) x = turnPair (g.1 x) (S.pairs.deriv i w x +
    formTerm (turnPair Complex.I - turnPair 0) (gaugeForm T (fun y => (g.1 y : ℂ)) x) (w x) i)
  rw [deriv_turnPair g (hw.isDiffAt x), formTerm_apply, map_add, map_smul, h1]

namespace SpincBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- The gauge transformation `g` is equal to the gauge transformations `s` of the slices far out. -/
def IsConstantFarOut (g : boundedGaugeGroup T) (s : ∀ k, (N k).turns) : Prop :=
  ∃ R, ∀ k t y, R < ε k * t → g.1 (W.map k (t, y)) = (s k).1 y

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {g : boundedGaugeGroup T}
  {s : ∀ k, (N k).turns} (hg : W.IsConstantFarOut g s)
include hg

/-- **Gauge transformations which do not depend on the time far out** respect the cuts. -/
theorem eventually_isCarried (k : κ) : ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W.pieces k r)
    (turnJets S g) (turnLp g).toContinuousLinearEquiv
      ((turnJets S g).prodCongr ((N k).jetTurns (s k)))
        ((turnLp g).toContinuousLinearEquiv.prodCongr ((N k).lpTurns (s k))) := by
  obtain ⟨R, hR⟩ := hg
  refine W.isEndSystem.eventually_isCarried (k := k) (R := R) _ _
    (A := fun x => turnPair (g.1 x)) (B := fun x => turnPair (g.1 x))
    (A₀ := fun y => turnPair ((s k).1 y)) (B₀ := fun y => turnPair ((s k).1 y)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u
    rw [jetValue_turnJets]
    exact coeFn_turnLp g _
  · exact coeFn_turnLp g
  · intro u
    have h1 := SliceDatum.coeFn_lpTurns (s k) ((N k).spinc.pairs.jetValue u)
    rw [← SliceDatum.jetValue_jetTurns] at h1
    exact h1
  · exact SliceDatum.coeFn_lpTurns (s k)
  · intro p hp
    exact congrArg (fun z : Circle => turnPair z) (hR k p.1 p.2 hp)
  · intro p hp
    exact congrArg (fun z : Circle => turnPair z) (hR k p.1 p.2 hp)

variable [Fintype κ]

omit hg in
/-- Terms of order zero are limits of operators of finite rank off the ends. -/
private theorem comp_core_mem (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume)
    (r : Ioi (0 : ℝ)) : (B ∘L S.pairs.jetValue) ∘L core W.pieces r ∈
      approximable S.pairs.jets (Lp PairSpace 2 T.volume) :=
  W.isEndSystem.comp_core_mem (W := PairSpace) (G := S.pairs) (F' := fun k => (N k).spinc.pairs)
    (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) B r

omit hg in
private theorem sub_comp_core_mem (G : T.Metric) (g : boundedGaugeGroup T) (r : Ioi (0 : ℝ)) :
    ((turnLp g).toContinuousLinearEquiv.toContinuousLinearMap ∘L S.metricOperator G ∘L
      (turnJets S g).symm.toContinuousLinearMap - S.metricOperator G) ∘L core W.pieces r ∈
        approximable S.pairs.jets (Lp PairSpace 2 T.volume) := by
  obtain ⟨R, hR⟩ := exists_metricOperator_turnJets (S := S) G g
  have h1 := comp_comp_sub_eq (a := turnJets S g) (b := (turnLp g).toContinuousLinearEquiv)
    (c := (turnLp g).toContinuousLinearEquiv) (v := S.pairs.jetValue) hR (jetValue_turnJets g)
  exact (congrArg (fun C => C ∘L core W.pieces r ∈ approximable S.pairs.jets
    (Lp PairSpace 2 T.volume)) h1).mpr (W.comp_core_mem _ r)

private theorem comp_comp_mem_endClass_pieces {G : T.Metric} {x : ∀ k, (N k).Label}
    {K : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume} (hK : K ∈ W.operators x G) :
    (turnLp g).toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
      (turnJets S g).symm.toContinuousLinearMap ∈ endClass atTop W.pieces (S.metricOperator G)
        fun k => ((N k).lpTurns (s k)).toContinuousLinearMap ∘L (x k).operator ∘L
          ((N k).jetTurns (s k)).symm.toContinuousLinearMap :=
  comp_comp_mem_endClass hK (W.eventually_isCarried hg) (.of_forall (W.sub_comp_core_mem G g))

/-- **Gauge transformations which do not depend on the time far out** carry the operators with given
limits to each other. -/
theorem comp_comp_mem_operators {G : T.Metric} {x x' : ∀ k, (N k).Label}
    (hs : ∀ k, s k • x k = x' k) {K : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (hK : K ∈ W.operators x G) : (turnLp g).toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
      (turnJets S g).symm.toContinuousLinearMap ∈ W.operators x' G := by
  obtain rfl := funext hs
  exact (congrArg (fun L => _ ∈ endClass atTop W.pieces (S.metricOperator G) L)
    (funext fun k => SliceDatum.comp_operator_comp (s k) (x k))).mp
      (W.comp_comp_mem_endClass_pieces hg hK)

variable {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}

/-- **Gauge transformations which do not depend on the time far out** are symmetries of the
operators with limits at the ends. -/
theorem isEndSymmetry (hσ₀ : ∀ k (g : (N k).turns) s t,
      IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t)
        ((σ₀ k (g • s) (g • t)).carried ((N k).jetTurns g).symm ((N k).lpTurns g).symm))
    (hχ : ∀ x k t, χ (fun k => s k • x k) k (s k • t) = χ x k t) (G : T.Metric) :
    IsEndSymmetry atTop W.pieces (fun x => W.operators x G)
      (fun k s t => (N k).lines (ε k) (W.sign_mul_self k) s.term t.term) σ₀ χ (turnJets S g)
        (turnLp g).toContinuousLinearEquiv (fun k => (N k).jetTurns (s k))
          (fun k => (N k).lpTurns (s k)) fun k t => s k • t where
  isCarried := W.eventually_isCarried hg
  mem hK := W.comp_comp_mem_operators hg (fun _ => rfl) hK
  mem_cylinder {k _ _ _} hK := (SliceDatum.isLineAction (ε k) (W.sign_mul_self k)
    (τ := SliceDatum.Label.term) SliceDatum.carriesTerm_smul).mem (s k) hK
  isMultiple k := hσ₀ k (s k)
  changeSign := hχ

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
