/-
Gauge transformations of a slice act on the operators over its cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# Gauge transformations of a slice and operators over its cylinder

A gauge transformation of a slice acts on the triples over the slice and on the pairs over the
cylinder.  It carries the extended Hessian at a pair to the one at its transform, and complex linear
operators to such operators.  So it acts on the operators over the cylinder.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.turns`: the group of gauge transformations of a slice.
* `FurtherProofs.MonopoleKnot.SliceDatum.turnSection`,
  `FurtherProofs.MonopoleKnot.SliceDatum.jetTurns`,
  `FurtherProofs.MonopoleKnot.SliceDatum.lpTurns`: its actions.
* `FurtherProofs.MonopoleKnot.SliceDatum.lines`: the operators over the cylinder with given
  limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.cuts`: the cylinder is cut.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hessian_turnSection`: **the extended Hessian** at a gauge
  transform.
* `FurtherProofs.MonopoleKnot.SliceDatum.isLineAction`: **the action on the operators** over the
  cylinder.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory WithLp MonopoleFloer UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The action on square integrable pairs is multiplicative. -/
theorem turnLp_mul (g h : boundedGaugeGroup T) (f : Lp PairSpace 2 T.volume) :
    turnLp (g * h) f = turnLp g (turnLp h f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnLp (g * h) f, coeFn_turnLp g (turnLp h f), coeFn_turnLp h f]
    with x h1 h2 h3
  rw [h1, h2, h3]
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  exact (congrArg (phase · _) (Circle.coe_mul _ _)).trans (phase_mul _ _ _)

variable [BoundarylessManifold I M] [T2Space M]

/-- The values of the transform of a pair of class `L²_1`. -/
theorem jetValue_turnJets (g : boundedGaugeGroup T) (J : S.pairs.jets) :
    S.pairs.jetValue (turnJets S g J) = turnLp g (S.pairs.jetValue J) := by
  refine MetricBundle.jets_induction (isClosed_eq
    (S.pairs.jetValue.continuous.comp (turnJets S g).continuous)
    ((turnLp g).continuous.comp S.pairs.jetValue.continuous)) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [(isJet_turnJets g hJ).fst_ae_eq, coeFn_turnLp g (S.pairs.jetValue J),
    hJ.fst_ae_eq] with x h1 h2 h3
  exact h1.trans (h2.trans (congrArg (turnPair (g.1 x)) h3)).symm

/-- The action on pairs of class `L²_1` is multiplicative. -/
theorem turnJets_mul [SigmaCompactSpace M] (g h : boundedGaugeGroup T) (J : S.pairs.jets) :
    turnJets S (g * h) J = turnJets S g (turnJets S h J) :=
  S.pairs.injective_jetValue <| (jetValue_turnJets _ _).trans <| (turnLp_mul g h _).trans <|
    (congrArg (turnLp g) (jetValue_turnJets h J)).symm.trans (jetValue_turnJets g _).symm

end Group

/-- The action of a complex number on the spinor of a triple. -/
def turnTriple (z : ℂ) : SlicePair →L[ℝ] SlicePair :=
  slicePair.toContinuousLinearEquiv.toContinuousLinearMap ∘L turnPair z ∘L
    slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem turnTriple_slicePair (z : ℂ) (p : PairSpace) :
    turnTriple z (slicePair p) = slicePair (turnPair z p) :=
  congrArg (fun p => slicePair (turnPair z p)) (slicePair.symm_apply_apply p)

private theorem norm_turnTriple (z : Circle) (p : SlicePair) : ‖turnTriple z p‖ = ‖p‖ :=
  (slicePair.norm_map _).trans ((norm_turnPair_apply _ _).trans (slicePair.symm.norm_map _))

private theorem turnTriple_mul (z w : ℂ) (p : SlicePair) :
    turnTriple (z * w) p = turnTriple z (turnTriple w p) :=
  ofLp_injective 2 (Prod.ext rfl (phase_mul z w _))

private theorem turnTriple_one (p : SlicePair) : turnTriple 1 p = p :=
  ofLp_injective 2 (Prod.ext rfl (phase_one _))

/-- This action is complex linear. -/
theorem turnTriple_slicePairI (z : ℂ) (p : SlicePair) :
    turnTriple z (slicePairI p) = slicePairI (turnTriple z p) := by
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  show phase z (phase Complex.I p.snd) = phase Complex.I (phase z p.snd)
  rw [← phase_mul, mul_comm, phase_mul]

namespace SliceDatum

variable (N : SliceDatum)

/-- The group of the gauge transformations of the slice. -/
def turns : Subgroup (N.Slice → Circle) where
  carrier := {g | ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)}
  one_mem' := contMDiff_const
  mul_mem' hg hh := contDiff_mul.comp_contMDiff (hg.prodMk_space hh)
  inv_mem' {g} hg := by
    exact (Complex.conjCLE.contDiff.contMDiff.comp hg).congr fun x => Circle.coe_inv_eq_conj (g x)

variable {N}

theorem coe_mem_gaugeGroup (g : N.turns) : (fun y => (g.1 y : ℂ)) ∈ gaugeGroup N.Slice :=
  ⟨g.2, fun y => (g.1 y).norm_coe⟩

theorem isSmoothField_zero : IsSmoothField (0 : MonopoleFloer.Field N.Slice) :=
  ⟨contMDiff_const, contMDiff_const⟩

/-- Pairs which do not depend on the time are bounded. -/
private theorem exists_norm_pathEquiv_le {x : MonopoleFloer.Field N.Slice} (hx : IsSmoothField x) :
    ∃ C, ∀ p, ‖N.pathEquiv (0, fun _ => x) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range (N.isSmooth_toSection (w := (0, x))
    ⟨contMDiff_const, hx⟩).continuous_norm).bddAbove
  exact ⟨C, fun p => (slicePair.norm_map _).symm.trans_le (hC ⟨p.2, rfl⟩)⟩

/-- The transform of a path under a gauge transformation which does not depend on the time. -/
private theorem gauge_pathEquiv_snd (g : N.turns) (c : ℝ → N.Slice → ℝ)
    (z : ℝ → MonopoleFloer.Field N.Slice) :
    gauge N.metric.cylinder (fun p => (g.1 p.2 : ℂ)) (N.pathEquiv (c, z)) = N.pathEquiv
      (c, fun t => gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) (z t)) := by
  refine (N.gauge_pathEquiv (g.2.comp contMDiff_snd) c z).trans
    (congrArg N.pathEquiv (Prod.ext (funext fun t => funext fun y => ?_) rfl))
  simp

private theorem exists_norm_gaugeForm_le (g : N.turns) :
    ∃ C, ∀ p, ‖gaugeForm N.metric.cylinder (fun p => (g.1 p.2 : ℂ)) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_pathEquiv_le (N := N) isSmoothField_zero
  obtain ⟨D, hD⟩ := exists_norm_pathEquiv_le (isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction N.isLocalFrameOn N.field N.contMDiff_field N.field_ne_zero)
      (coe_mem_gaugeGroup g) isSmoothField_zero)
  refine ⟨C + D, fun p => ?_⟩
  have h1 : (N.pathEquiv (0, fun _ => 0) p).fst - gaugeForm N.metric.cylinder _ p =
      (N.pathEquiv (0, fun _ => gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) 0)
        p).fst := congrArg WithLp.fst (congrFun (gauge_pathEquiv_snd g 0 fun _ => 0) p)
  rw [← sub_sub_cancel (N.pathEquiv (0, fun _ => 0) p).fst
    (gaugeForm N.metric.cylinder (fun p => (g.1 p.2 : ℂ)) p), h1]
  exact norm_sub_le_of_le ((WithLp.norm_fst_le _ _).trans (hC p))
    ((WithLp.norm_fst_le _ _).trans (hD p))

variable (N) in
/-- A gauge transformation of the slice as one over the cylinder which does not depend on the
time. -/
def constantTurn : N.turns →* boundedGaugeGroup N.metric.cylinder where
  toFun g := ⟨fun p => g.1 p.2, g.2.comp contMDiff_snd, exists_norm_gaugeForm_le g⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The values of the transform of a triple. -/
theorem toSection_turnField (g : N.Slice → ℂ) (w : Extended N.Slice) (y : N.Slice) :
    N.toSection (w.1, turnField N.isLocalFrameOn N.field g w.2) y =
      turnTriple (g y) (N.toSection w y) :=
  ofLp_injective 2 (Prod.ext rfl (phase_toSpinor N.isLocalFrameOn N.contMDiff_field
    N.field_ne_zero (g y)).symm)

private theorem isSmoothExtended_turnField (g : N.turns) {w : Extended N.Slice}
    (hw : IsSmoothExtended w) :
    IsSmoothExtended (w.1, turnField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) w.2) :=
  ⟨hw.1, isSmoothField_turnField (SeibergWitten.contMDiff_direction N.isLocalFrameOn N.field
    N.contMDiff_field N.field_ne_zero) (coe_mem_gaugeGroup g) hw.2⟩

/-- Each section is a triple. -/
private theorem exists_toSection_eq (v : SmoothSection N.pairs) :
    ∃ w, IsSmoothExtended w ∧ N.toSection w = v := by
  obtain ⟨f, rfl⟩ := N.sectionEquiv.surjective v
  exact ⟨_, isSmoothExtended_symm f.contMDiff, rfl⟩

private theorem isSmooth_turnTriple (g : N.turns) (v : SmoothSection N.pairs) :
    N.pairs.IsSmooth fun y => turnTriple (g.1 y) (v y) := by
  obtain ⟨w, hw, h⟩ := exists_toSection_eq v
  have h1 : N.toSection (w.1, turnField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) w.2) =
      fun y => turnTriple (g.1 y) (v y) := h ▸ funext (toSection_turnField _ w)
  exact h1 ▸ N.isSmooth_toSection (isSmoothExtended_turnField g hw)

private theorem norm_eq_norm {v w : SmoothSection N.pairs} (h : ∀ y, ‖v y‖ = ‖w y‖) :
    ‖v‖ = ‖w‖ := by
  have h1 {v w : SmoothSection N.pairs} (h : ∀ y, ‖v y‖ = ‖w y‖) : ‖v‖ ≤ ‖w‖ :=
    (SmoothSection.norm_le_mul fun y => (h y).trans_le (one_mul _).ge).trans_eq (one_mul _)
  exact (h1 h).antisymm (h1 fun y => (h y).symm)

private def turnMap (g : N.turns) (v : SmoothSection N.pairs) : SmoothSection N.pairs :=
  .mk N.pairs _ (isSmooth_turnTriple g v)

private theorem turnMap_mul (g h : N.turns) (v : SmoothSection N.pairs) :
    turnMap (g * h) v = turnMap g (turnMap h v) :=
  DFunLike.ext _ _ fun y => turnTriple_mul (g.1 y) (h.1 y) (v y)

private theorem turnMap_one (v : SmoothSection N.pairs) : turnMap 1 v = v :=
  DFunLike.ext _ _ fun y => turnTriple_one (v y)

variable (N) in
/-- **Gauge transformations act on the sections** over the slice. -/
def turnSection : N.turns →* SmoothSection N.pairs ≃ₗᵢ[ℝ] SmoothSection N.pairs where
  toFun g :=
    { toFun := turnMap g
      invFun := turnMap g⁻¹
      map_add' := fun v w => DFunLike.ext _ _ fun y => map_add (turnTriple (g.1 y)) (v y) (w y)
      map_smul' := fun c v => DFunLike.ext _ _ fun y => map_smul (turnTriple (g.1 y)) c (v y)
      left_inv := fun v => by rw [← turnMap_mul, inv_mul_cancel, turnMap_one]
      right_inv := fun v => by rw [← turnMap_mul, mul_inv_cancel, turnMap_one]
      norm_map' := fun v => norm_eq_norm fun y => norm_turnTriple (g.1 y) (v y) }
  map_one' := LinearIsometryEquiv.ext turnMap_one
  map_mul' g h := LinearIsometryEquiv.ext (turnMap_mul g h)

theorem turnSection_apply (g : N.turns) (v : SmoothSection N.pairs) (y : N.Slice) :
    N.turnSection g v y = turnTriple (g.1 y) (v y) := rfl

private theorem turnSection_mk (g : N.turns) {w : Extended N.Slice} (hw : IsSmoothExtended w) :
    N.turnSection g (.mk N.pairs (N.toSection w) (N.isSmooth_toSection hw)) =
      .mk N.pairs (N.toSection (w.1, turnField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) w.2))
        (N.isSmooth_toSection (isSmoothExtended_turnField g hw)) :=
  DFunLike.ext _ _ fun y => by
    rw [turnSection_apply, SmoothSection.coe_mk, SmoothSection.coe_mk, toSection_turnField]

/-- **The extended Hessian at a gauge transform.** -/
theorem hessian_turnSection (g : N.turns) {x : MonopoleFloer.Field N.Slice} (hx : IsSmoothField x)
    (hgx : IsSmoothField (gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) x))
    (v : SmoothSection N.pairs) :
    N.hessian hgx (N.turnSection g v) = N.turnSection g (N.hessian hx v) := by
  obtain ⟨w, hw, h⟩ := exists_toSection_eq v
  have h0 : v = .mk N.pairs (N.toSection w) (N.isSmooth_toSection hw) :=
    DFunLike.ext _ _ fun y => (congrFun h y).symm
  refine DFunLike.ext _ _ fun y => ?_
  have h3 := pairHessian_gaugeField N.field_ne_zero (SeibergWitten.contMDiff_direction
    N.isLocalFrameOn N.field N.contMDiff_field N.field_ne_zero) N.isTame (coe_mem_gaugeGroup g) hx
      hw
  have h4 := (hessian_mk hgx (isSmoothExtended_turnField g hw) y).trans
    (congrArg (N.toSection · y) h3)
  rw [h0, turnSection_mk g hw, turnSection_apply, hessian_mk hx hw]
  exact h4.trans (toSection_turnField _ _ y)

/-- The transform of a pair is smooth. -/
private theorem isSmoothField_turn (g : N.turns) {x : MonopoleFloer.Field N.Slice}
    (hx : IsSmoothField x) :
    IsSmoothField (gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) x) :=
  isSmoothField_gaugeField (SeibergWitten.contMDiff_direction N.isLocalFrameOn N.field
    N.contMDiff_field N.field_ne_zero) (coe_mem_gaugeGroup g) hx

/-- Gauge transformations carry the extended Hessians to each other. -/
theorem carriesTerm_limitTerm (g : N.turns) {x : MonopoleFloer.Field N.Slice}
    (hx : IsSmoothField x)
    (hgx : IsSmoothField (gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) x)) :
    CarriesTerm N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) (N.limitTerm hx)
      (N.limitTerm hgx) := fun v => by
  rw [limitTerm_coe, limitTerm_coe, ← Completion.coe_add, ← Completion.coe_add, sub_add_cancel,
    sub_add_cancel, completionCongr_coe, hessian_turnSection]

/-- Gauge transformations carry terms of order zero to such terms. -/
theorem exists_carriesTerm (g : N.turns) : ∃ b b',
    CarriesTerm N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) b b' :=
  ⟨_, _, carriesTerm_limitTerm g isSmoothField_zero (isSmoothField_turn g isSmoothField_zero)⟩

theorem commute_turnSection (g : N.turns) : Commute (N.turnSection g) N.isComplexField.sections :=
  LinearIsometryEquiv.ext fun v => DFunLike.ext _ _ fun y => turnTriple_slicePairI (g.1 y) (v y)

variable (N) in
/-- The action on the pairs of class `L²_1` over the cylinder. -/
def jetTurns : N.turns →* N.spinc.pairs.jets ≃L[ℝ] N.spinc.pairs.jets :=
  .mk' (fun g => turnJets N.spinc (N.constantTurn g)) fun g h =>
    ContinuousLinearEquiv.ext (funext (turnJets_mul (N.constantTurn g) (N.constantTurn h)))

variable (N) in
/-- The action on the square integrable pairs over the cylinder. -/
def lpTurns : N.turns →* Lp PairSpace 2 N.metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 N.metric.cylinder.volume :=
  .mk' (fun g => (turnLp (N.constantTurn g)).toContinuousLinearEquiv) fun g h =>
    ContinuousLinearEquiv.ext (funext (turnLp_mul (N.constantTurn g) (N.constantTurn h)))

theorem isJet_jetTurns (g : N.turns) (K : N.spinc.pairs.jets) (u : ℝ × N.Slice → PairSpace)
    (hK : N.spinc.pairs.IsJet K.1 u) :
    N.spinc.pairs.IsJet (N.jetTurns g K).1 fun p => turnPair (g.1 p.2) (u p) :=
  isJet_turnJets (N.constantTurn g) hK

theorem coeFn_lpTurns (g : N.turns) (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    N.lpTurns g f =ᵐ[N.metric.cylinder.volume] fun p => turnPair (g.1 p.2) (f p) :=
  coeFn_turnLp (N.constantTurn g) f

/-- **The operators over the cylinder are carried along.** -/
theorem line_jetTurns (g : N.turns) {c c' : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t, CarriesTerm
    N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) (c t) (c' t))
    (K : N.spinc.pairs.jets) : N.line c' (N.jetTurns g K) = N.lpTurns g (N.line c K) := by
  have h := N.isParallelSymbol_slicePairSymbol.lineOperator_eq
    (Ψ := N.metric.cylinderEnd 1 (by norm_num)) (F := N.pairs) (F' := N.spinc.pairs)
    (γ := pairSymbol) (β := slicePairSymbol)
    (ρ := slicePair.toContinuousLinearEquiv) (σ := slicePair.toContinuousLinearEquiv)
    N.isParallel_slicePair N.isParallel_slicePair.symm cylinderSymbol_slicePairSymbol
    (U := N.turnSection g) (Z := fun y => turnTriple (g.1 y)) (turnSection_apply g)
    (A := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (B := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (a := (N.jetTurns g).toContinuousLinearMap) (isJet_jetTurns g)
    (b := (N.lpTurns g).toContinuousLinearMap)
  exact h (coeFn_lpTurns g) hc K

/-- Gauge transformations carry invertible operators to such operators. -/
theorem isInvertible_line_of_carriesTerm (g : N.turns) {β β' : N.ZeroTerm}
    (h : CarriesTerm N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) β β')
    (hβ : (N.line (.const ℝ β)).IsInvertible) : (N.line (.const ℝ β')).IsInvertible := by
  have h1 : N.line (.const ℝ β') ∘L (N.jetTurns g).toContinuousLinearMap =
      (N.lpTurns g).toContinuousLinearMap ∘L N.line (.const ℝ β) :=
    ContinuousLinearMap.ext fun K =>
      line_jetTurns g (c := .const ℝ β) (c' := .const ℝ β') (fun _ => h) K
  rw [← ContinuousLinearMap.isInvertible_comp_equiv (e := N.jetTurns g), h1,
    ContinuousLinearMap.isInvertible_equiv_comp]
  exact hβ

/-- Gauge transformations act on the complex linear operators. -/
instance : MulAction N.turns N.ComplexTerm where
  smul g β := ⟨carriedTerm exists_carriesTerm g β.1,
    (carriesTerm_carriedTerm exists_carriesTerm g β.1).of_commute β.2.1 (commute_turnSection g),
    isInvertible_line_of_carriesTerm g (carriesTerm_carriedTerm exists_carriesTerm g β.1) β.2.2⟩
  one_smul β := Subtype.ext (carriedTerm_one exists_carriesTerm β.1)
  mul_smul g h β := Subtype.ext (carriedTerm_mul exists_carriesTerm g h β.1)

variable (N) in
/-- The operators over the cylinder over an end of the sign `ε` whose terms tend to `β₀` and to
`β₁`. -/
def lines (ε : ℝ) (hε : ε * ε = 1) (β₀ β₁ : N.ZeroTerm) :
    Set (N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume) :=
  MetricBundle.lineOperators (Ψ := N.metric.cylinderEnd ε hε) N.pairs N.spinc.pairs pairSymbol
    slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv β₀ β₁

variable (N) in
/-- Pairs over the cylinder over an end of the sign `ε` are cut into pairs over two cylinders. -/
def cuts (ε : ℝ) (hε : ε * ε = 1) (a : ℝ) : Ioi (0 : ℝ) → Pieces N.spinc.pairs.jets
    (Lp PairSpace 2 N.metric.cylinder.volume) (N.spinc.pairs.jets × N.spinc.pairs.jets)
    (Lp PairSpace 2 N.metric.cylinder.volume × Lp PairSpace 2 N.metric.cylinder.volume) :=
  MetricFrame.End.laterPieces (Ψ := N.metric.cylinderEnd ε hε) PairSpace N.isIdentification_pairs a

theorem jetValue_jetTurns (g : N.turns) (K : N.spinc.pairs.jets) :
    N.spinc.pairs.jetValue (N.jetTurns g K) = N.lpTurns g (N.spinc.pairs.jetValue K) :=
  jetValue_turnJets (N.constantTurn g) K

private theorem coeFn_jetTurns (g : N.turns) (K : N.spinc.pairs.jets) :
    N.spinc.pairs.jetValue (N.jetTurns g K) =ᵐ[N.metric.cylinder.volume] fun p =>
      turnPair (g.1 p.2) (N.spinc.pairs.jetValue K p) := by
  rw [jetValue_jetTurns]
  exact coeFn_lpTurns g _

/-- **Gauge transformations act on the operators over the cylinder** and on their limits. -/
theorem isLineAction (ε : ℝ) (hε : ε * ε = 1) {𝓛 : Type*} [MulAction N.turns 𝓛]
    {τ : 𝓛 → N.ZeroTerm} (hτ : ∀ g s, CarriesTerm N.isParallelSymbol_slicePairSymbol.operator
      (N.turnSection g) (τ s) (τ (g • s))) :
    IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t => N.lines ε hε (τ s) (τ t)) N.jetTurns N.lpTurns := by
  have h := N.isParallelSymbol_slicePairSymbol.isLineAction (𝓛 := 𝓛)
    (Ψ := N.metric.cylinderEnd ε hε) (F := N.pairs) (F' := N.spinc.pairs)
    (γ := pairSymbol) (β := slicePairSymbol)
    (ρ := slicePair.toContinuousLinearEquiv) (σ := slicePair.toContinuousLinearEquiv)
    N.isIdentification_pairs
    N.isParallel_slicePair N.isParallel_slicePair.symm cylinderSymbol_slicePairSymbol
    (U := N.turnSection) (Z := fun g y => turnTriple (g.1 y)) turnSection_apply exists_carriesTerm
    (A := fun g y => turnPair (g.1 y)) (fun g y p => (turnTriple_slicePair (g.1 y) p).symm)
    (B := fun g y => turnPair (g.1 y)) (fun g y p => (turnTriple_slicePair (g.1 y) p).symm)
    (a := N.jetTurns) isJet_jetTurns coeFn_jetTurns (b := N.lpTurns)
  exact h coeFn_lpTurns hτ

end SliceDatum

end FurtherProofs.MonopoleKnot
