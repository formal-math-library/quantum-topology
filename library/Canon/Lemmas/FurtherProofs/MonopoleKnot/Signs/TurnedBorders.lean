/-
Gauge transformations of the borders that orient monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedPoints
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedSections

/-!
# Borders and gauge transformations of a slice

A gauge transformation of a slice acts on slow paths of triples, and so on square integrable
sections over the cylinder.  It carries borders and their signs along.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.pathTurn`,
  `FurtherProofs.MonopoleKnot.SliceDatum.valueTurn`: the action on sections over the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isCarried_gaugePath`,
  `FurtherProofs.MonopoleKnot.SliceDatum.isCarried_slowSpaces`: the action on slow paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasSign_gaugePath`: **the signs of borders**.
-/

open Set Filter UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff Quaternion BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Gauge transformations act on slow paths. -/
theorem exists_eq_gaugePath {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
    (hg : g ∈ gaugeGroup Y) {δ : ℝ} (v : slowPaths Y δ) :
    ∃ w : slowPaths Y δ, w = gaugePath (e := e) he u g v ∧
      ∀ t, slowSections he δ w t = turnFields hn hu0 hg (slowSections he δ v t) := by
  have h1 (ψ : ℍ[ℝ]) (y : Y) := SeibergWitten.norm_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) ψ
  refine ⟨⟨gaugePath (e := e) he u g v, v.2.1, ⟨v.2.2.1.1, ?_⟩, ?_⟩, rfl, fun t =>
    FrameFields.ext' ?_⟩
  · refine ((contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) v.2.2.1.2
      ((gaugeQuaternion_mem hu0 hn hg).1.comp contMDiff_snd))).congr fun p => ?_
    exact spinorSMul_eq_mul_gaugeQuaternion he u g p.2 _
  · simp only [gaugePath, h1]
    exact v.2.2.2
  · rw [coe_turnFields, coe_slowSections, coe_slowSections, LinearEquiv.symm_apply_apply]
    rfl

namespace SliceDatum

variable {N : SliceDatum}

/-- The field of the slice is smooth. -/
private theorem contMDiff_direction_field :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isLocalFrameOn N.field) :=
  contMDiff_direction N.isLocalFrameOn N.field N.contMDiff_field N.field_ne_zero

variable (N) in
/-- The action on the sections of class `L²_1` over the cylinder. -/
def pathTurn (g : N.turns) : N.pairs.cylinder.jets ≃L[ℝ] N.pairs.cylinder.jets :=
  N.pairJets.symm.trans ((N.jetTurns g).trans N.pairJets)

variable (N) in
/-- The action on the square integrable sections over the cylinder. -/
def valueTurn (g : N.turns) :
    Lp SlicePair 2 N.metric.cylinder.volume ≃L[ℝ] Lp SlicePair 2 N.metric.cylinder.volume :=
  N.pairLp.symm.trans ((N.lpTurns g).trans N.pairLp)

theorem pathTurn_pairJets (g : N.turns) (K : N.spinc.pairs.jets) :
    N.pathTurn g (N.pairJets K) = N.pairJets (N.jetTurns g K) :=
  congrArg (fun K => N.pairJets (N.jetTurns g K)) (N.pairJets.symm_apply_apply K)

theorem valueTurn_pairLp (g : N.turns) (f : Lp PairSpace 2 N.metric.cylinder.volume) :
    N.valueTurn g (N.pairLp f) = N.pairLp (N.lpTurns g f) :=
  congrArg (fun f => N.pairLp (N.lpTurns g f)) (N.pairLp.symm_apply_apply f)

private theorem jetValue_pathTurn (g : N.turns) (K : N.pairs.cylinder.jets) :
    N.pairs.cylinder.jetValue (N.pathTurn g K) = N.valueTurn g (N.pairs.cylinder.jetValue K) := by
  have h (K : N.spinc.pairs.jets) : N.pairs.cylinder.jetValue (N.pathTurn g (N.pairJets K)) =
      N.valueTurn g (N.pairs.cylinder.jetValue (N.pairJets K)) :=
    (congrArg N.pairs.cylinder.jetValue (pathTurn_pairJets g K)).trans ((jetValue_pairJets _).trans
      ((congrArg N.pairLp (jetValue_jetTurns g K)).trans ((valueTurn_pairLp g _).symm.trans
        (congrArg (N.valueTurn g) (jetValue_pairJets K).symm))))
  exact Eq.subst (motive := fun K => N.pairs.cylinder.jetValue (N.pathTurn g K) =
    N.valueTurn g (N.pairs.cylinder.jetValue K)) (N.pairJets.apply_symm_apply K)
      (h (N.pairJets.symm K))

private theorem sliceEquiv_valueTurn (g : N.turns)
    (f : Lp SlicePair 2 N.metric.cylinder.volume) : N.pairs.sliceEquiv (N.valueTurn g f) =
      (completionCongr (N.turnSection g)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
        volume (N.pairs.sliceEquiv f) := by
  have h := sliceEquiv_compLpL (Ψ := N.metric.cylinderEnd 1 (by norm_num)) (F := N.pairs)
    (F' := N.spinc.pairs) (ρ := slicePair.toContinuousLinearEquiv)
    (σ := slicePair.toContinuousLinearEquiv) N.isParallel_slicePair
    (U := N.turnSection g) (Z := fun y => turnTriple (g.1 y)) (turnSection_apply g)
    (A := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (B := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (a := (N.jetTurns g).toContinuousLinearMap) (isJet_jetTurns g)
    (b := (N.lpTurns g).toContinuousLinearMap) (coeFn_lpTurns g) (N.pairLp.symm f)
  refine h.trans (congrArg _ (congrArg N.pairs.sliceEquiv ?_))
  exact N.pairLp.apply_symm_apply f

/-- The action on sections in terms of the frame. -/
theorem sectionEquiv_turnFields (g : N.turns)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isLocalFrameOn N.field)}
    (v : FrameFields N.isLocalFrameOn SpinorPair) :
    N.sectionEquiv (turnFields hn N.field_ne_zero (coe_mem_gaugeGroup g) v) =
      N.turnSection g (N.sectionEquiv v) := by
  refine DFunLike.ext _ _ fun y => ?_
  have h1 := (LinearEquiv.symm_apply_eq _).2
    (coe_turnFields hn N.field_ne_zero (coe_mem_gaugeGroup g) v)
  exact (congrArg (N.toSection · y) h1).trans (toSection_turnField _ _ y)

/-- **Gauge transformations of the slice act on paths of triples** in a space which they preserve,
and on square integrable sections over the cylinder. -/
theorem isCarried_gaugePath (g : N.turns) {δ : ℝ} {U₀ : Submodule ℝ (ExtendedPath N.Slice)}
    (hU₀ : U₀ ≤ slowPaths N.Slice δ) (hg : ∀ g : N.turns, ∀ v ∈ U₀,
      gaugePath (e := N.frame) N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) v ∈ U₀)
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection N.pairs} (hΦ : ∀ (v : U₀) (t : ℝ), Φ v t =
      N.sectionEquiv (slowSections N.isLocalFrameOn δ (Submodule.inclusion hU₀ v) t))
    {φ : ℝ → ℝ} (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ) :
    (h.weakSpaces hφ).IsCarried (h.weakSpaces hφ)
      (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ))
      (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ)⁻¹)
      (N.pathTurn g) (N.valueTurn g) := by
  have key (g : N.turns) (v : U₀) : ∃ w : U₀,
      w = gaugePath (e := N.frame) N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) v ∧
        ∀ t, Φ w t = N.turnSection g (Φ v t) := by
    obtain ⟨w, hw, h⟩ := exists_eq_gaugePath contMDiff_direction_field N.field_ne_zero
      (coe_mem_gaugeGroup g) (Submodule.inclusion hU₀ v)
    refine ⟨⟨w, hw ▸ hg g v v.2⟩, hw, fun t => ?_⟩
    rw [hΦ, hΦ]
    exact (congrArg N.sectionEquiv (h t)).trans (sectionEquiv_turnFields g _)
  refine h.isCarried hφ (U := N.turnSection g) (fun K => ?_) (fun f => ?_) (key g) fun v => ?_
  · exact jetValue_pathTurn g K
  · exact sliceEquiv_valueTurn g f
  · obtain ⟨w, hw, h⟩ := key g⁻¹ v
    have h1 : (fun y => ((g⁻¹).1 y : ℂ)) = fun y => (g.1 y : ℂ)⁻¹ :=
      funext fun y => Circle.coe_inv (g.1 y)
    refine ⟨w, h1 ▸ hw, fun t => ?_⟩
    refine Eq.trans ?_ (congrArg (N.turnSection g) (h t)).symm
    refine (DFunLike.congr_fun (?_ : N.turnSection g * N.turnSection g⁻¹ = 1) _).symm
    rw [← map_mul, mul_inv_cancel, map_one]

/-- **Gauge transformations of the slice act on slow paths.** -/
theorem isCarried_slowSpaces (g : N.turns) {δ η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η)
    (hφ : HasRates φ η δ) : (N.slowSpaces hη hφ).IsCarried (N.slowSpaces hη hφ)
      (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ))
      (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ)⁻¹)
      (N.pathTurn g) (N.valueTurn g) :=
  isCarried_gaugePath g le_rfl (fun g v hv =>
    have ⟨w, hw, _⟩ := exists_eq_gaugePath contMDiff_direction_field N.field_ne_zero
      (coe_mem_gaugeGroup g) ⟨v, hv⟩
    hw ▸ w.2) (fun _ _ => rfl) (isSquareSpace_slowSections hη hφ) hφ.contDiff

/-- **The operators over the cylinder are carried along.** -/
theorem evolution_pathTurn (g : N.turns) {c c' : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t, CarriesTerm
    N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) (c t) (c' t))
    (K : N.pairs.cylinder.jets) : N.pairs.evolution slicePairSymbol c' (N.pathTurn g K) =
      N.valueTurn g (N.pairs.evolution slicePairSymbol c K) := by
  have h (K : N.spinc.pairs.jets) : N.pairs.evolution slicePairSymbol c'
      (N.pathTurn g (N.pairJets K)) =
        N.valueTurn g (N.pairs.evolution slicePairSymbol c (N.pairJets K)) :=
    (congrArg (N.pairs.evolution slicePairSymbol c') (pathTurn_pairJets g K)).trans
      ((evolution_pairJets c' _).trans ((congrArg N.pairLp (line_jetTurns g hc K)).trans
        ((valueTurn_pairLp g _).symm.trans
          (congrArg (N.valueTurn g) (evolution_pairJets c K).symm))))
  exact Eq.subst (motive := fun K => N.pairs.evolution slicePairSymbol c' (N.pathTurn g K) =
    N.valueTurn g (N.pairs.evolution slicePairSymbol c K)) (N.pairJets.apply_symm_apply K)
      (h (N.pairJets.symm K))

variable {σ σ' : BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}

/-- **The signs of borders are carried along**, if the signs of the operators are. -/
theorem hasSign_gaugePath (g : N.turns) {𝒟 : Set (N.spinc.pairs.jets →L[ℝ]
      Lp PairSpace 2 N.metric.cylinder.volume)}
    (hσ : IsMultiple 1 𝒟 σ (σ'.carried (N.jetTurns g).symm (N.lpTurns g).symm))
    {c c' : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t, CarriesTerm N.isParallelSymbol_slicePairSymbol.operator
      (N.turnSection g) (c t) (c' t)) (hc𝒟 : N.line c ∈ 𝒟)
    {U₀ : Submodule ℝ (ExtendedPath N.Slice)}
    {W : WeakSpaces U₀ N.pairs.cylinder.jets (Lp SlicePair 2 N.metric.cylinder.volume)}
    (hW : W.IsCarried W
      (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ))
      (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ)⁻¹)
      (N.pathTurn g) (N.valueTurn g))
    {f : SingularInstanton.Border (ExtendedPath N.Slice) (ExtendedPath N.Slice)} {s : ℤ}
    (hf : W.HasSign (N.pairs.evolution slicePairSymbol c) (σ.carried N.pairJets N.pairLp) f s) :
    W.HasSign (N.pairs.evolution slicePairSymbol c') (σ'.carried N.pairJets N.pairLp)
      (f.transport (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ))
        (gaugePath (e := N.frame) N.isLocalFrameOn N.field fun y => (g.1 y : ℂ)⁻¹)) s := by
  refine hf.carried_of_isMultiple hW (evolution_pathTurn g hc)
    (pathTurn_pairJets g) (valueTurn_pairLp g) hσ ?_
  have h1 : N.pairLp.symm.toContinuousLinearMap ∘L N.pairs.evolution slicePairSymbol c ∘L
      N.pairJets.toContinuousLinearMap = N.line c :=
    ContinuousLinearMap.ext fun K => N.pairLp.symm_apply_eq.2 (evolution_pairJets c K)
  exact mem_of_eq_of_mem h1 hc𝒟

end SliceDatum

end FurtherProofs.MonopoleKnot
