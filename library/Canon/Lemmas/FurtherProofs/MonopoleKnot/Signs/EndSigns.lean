/-
The signs of the borders which orient monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FlowTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectorySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedFramings

/-!
# Signs of the ends of trajectories

A border orients a critical point of the blow-up.  For coherent signs over a cylinder which are kept
by gauge transformations it has one sign for all small weights, and its transforms have the same
sign.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_arePointPaths`: paths from the monopoles to the
  points of the blow-up.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_endSign`: **the sign** of the orientation of a
  monopole.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff BoundedContinuousFunction unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Points

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)} {γ : EReal → BlownUp Y}
  {K N : EReal → End ℝ (FrameFields he SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields he SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields he SpinorPair) →L[ℝ]
    Completion (FrameFields he SpinorPair))} {a : EReal}
  {b : I → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

/-- The late limit of the operators that orient a point is the operator of the point. -/
theorem AreSwitchedTerms.apply_top_eq (h : AreSwitchedTerms hT q γ K N k B)
    (hb : IsPointPath hn q (γ a) b) : B (⊤, a) = b 1 := by
  refine eq_of_forall_coe fun v => ?_
  have h1 := hb.apply_one v (K a v) (by simpa [deformedHessian] using h.haveOperators_zero a v)
  have h2 : switchTime ⊤ = 0 := rfl
  rw [h1, h.isSquareTerm.apply_coe, h2, zero_smul, add_zero]

/-- The late limit has no imaginary eigenvalue. -/
theorem AreSwitchedTerms.eq_zero (h : AreSwitchedTerms hT q γ K N k B)
    (hb : IsPointPath hn q (γ a) b) (hb' : HasGap (freeOperator hn) 0 (b 1)) :
    ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ a) 0 τ x y → x = 0 ∧ y = 0 := by
  obtain ⟨Q, Q', -, h1, h2⟩ := hb'
  obtain rfl : Q' = k ⊤ a := LinearMap.ext fun v => Completion.coe_injective _ <| by
    rw [← h1, ← h.adjoint_apply, h.apply_top_eq hb]
  exact fun τ x y => h2 0 τ x y abs_zero.le

end Points

/-- Signs of labels for small numbers are the same on a member of an ultrafilter. -/
theorem exists_sign_of_eventually {C V : Type*} {c : C → V} (hc : Function.Injective c) {v : ℝ → V}
    {P : ℤ → ∀ δ : ℝ, 0 < δ → C → Prop}
    (h : ∀ᶠ δ in 𝓝[>] 0, ∀ hδ β, c β = v δ → ∃ m, m * m = 1 ∧ P m δ hδ β)
    (h' : ∀ᶠ δ in 𝓝[>] 0, ∃ β, c β = v δ) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ m, m * m = 1 ∧ ∀ᶠ δ in (U : Filter ℝ), ∀ hδ β, c β = v δ → P m δ hδ β := by
  have h1 : ∀ᶠ δ in (U : Filter ℝ), (∀ hδ β, c β = v δ → P 1 δ hδ β) ∨
      ∀ hδ β, c β = v δ → P (-1) δ hδ β := by
    filter_upwards [hU h, hU h', hU self_mem_nhdsWithin] with δ h1 ⟨β, hβ⟩ hδ
    have h2 {m : ℤ} (hm : P m δ hδ β) (hδ β') (hβ' : c β' = v δ) : P m δ hδ β' :=
      hc (hβ.trans hβ'.symm) ▸ hm
    obtain ⟨m, hm, h⟩ := h1 hδ β hβ
    rcases mul_self_eq_one_iff.1 hm with rfl | rfl
    exacts [.inl (h2 h), .inr (h2 h)]
  exact (Ultrafilter.eventually_or.1 h1).elim (fun h => ⟨1, one_mul 1, h⟩) fun h => ⟨-1, by simp, h⟩

/-- Terms in other coordinates with a weight. -/
private theorem termCongr_congr {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')
    {b c : Completion S →L[ℝ] Completion S} (h : b = c) (η : ℝ) :
    termCongr U (b - η • .id ℝ _) = termCongr U (c - η • .id ℝ _) := by
  rw [h]

/-- Terms which are carried to each other are determined by each other. -/
private theorem eq_of_carriesTerm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm T U b b') (h' : CarriesTerm T U c c') (hbc : b = c) : b' = c' := by
  subst hbc
  exact h.eq h'

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}

/-- **The paths of the monopoles**, with paths of operators for the trajectories between them. -/
theorem exists_arePointPaths (hD : D.HasRegularLines) (hT : SolvableOperator (freeOperator hn)) :
    ∃ b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair), ArePointPaths hn b ∧
      ∀ {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice},
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z → ∀ t₀ : ℝ, ∃ P Q C,
          IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ (b x) (b y)
            P Q C := by
  have h0 (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have hr (x : D.Monopole) : (blowUp D.frame x.1).radius ≠ 0 :=
    (isConfiguration_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero).2.ne'
  obtain ⟨b, h1, h2, h3⟩ :=
    exists_isTrajectoryPath D.contMDiff_field D.field_ne_zero hT D.isTame
  refine ⟨fun x => b (blowUp D.frame x.1), ⟨fun x => (h1 _ (h0 x).2 (hr x)).1,
    fun x => (h1 _ (h0 x).2 (hr x)).2.1, fun x => (h1 _ (h0 x).2 (hr x)).2.2, fun g x z =>
      h3 (coe_mem_gaugeGroup g) (blowUp_gaugeField D.field_ne_zero (coe_mem_gaugeGroup g) _)
        x.2.isCriticalPoint (g • x).2.isCriticalPoint (hr x) z⟩, fun {x y z} hz t₀ => ?_⟩
  have hzs := isSmoothField_slice hz.smooth
  have h4 := h2 (isTrajectory_blowUp D.contMDiff_field D.field_ne_zero D.isTame hz
    x.2.toIsMonopole y.2.toIsMonopole ⟨x.2.isCriticalPoint, rfl⟩ ⟨y.2.isCriticalPoint, rfl⟩)
      x.2.isCriticalPoint y.2.isCriticalPoint (hr x) (hr y)
      (tendsToPoint_blowUp D.isLocalFrameOn hzs x.2.smooth x.2.spinor_ne_zero hz.tendsto_atBot)
      (tendsToPoint_blowUp D.isLocalFrameOn hzs y.2.smooth y.2.spinor_ne_zero hz.tendsto_atTop) t₀
  rwa [blowDown_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero,
    blowDown_blowUp D.isLocalFrameOn y.2.smooth y.2.spinor_ne_zero] at h4

variable {γ γ' : EReal → BlownUp D.Slice}
  {K K' N N' : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B B' : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))} {a a' : EReal}

private theorem sliceTerms_apply (B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn
      SpinorPair) →L[ℝ] Completion (FrameFields D.isLocalFrameOn SpinorPair))) (δ : ℝ)
    (z : EReal × EReal) :
    D.sliceTerms B δ z = termCongr D.sectionEquiv (B z - δ • .id ℝ _) :=
  weightedTerms_apply (Ψ := D.metric.earlyEnd) (F := D.pairs) δ z

/-- The late limit of the operators that orient a point is that of its path. -/
theorem sliceTerms_top_eq (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    {b : I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hb : IsPointPath hn D.perturbation (γ a) b) (δ : ℝ) :
    D.sliceTerms B δ (⊤, a) = limitPath D.sectionEquiv b δ 1 :=
  (sliceTerms_apply B δ _).trans ((termCongr_congr D.sectionEquiv (h.apply_top_eq hb) δ).trans
    (limitPath_one D.sectionEquiv b δ).symm)

/-- **The early limits** of the operators that orient a point are complex linear. -/
theorem eventually_exists_complexTerm (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    (a : EReal) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ β : D.ComplexTerm, β.1 = D.sliceTerms B δ (⊥, a) := by
  filter_upwards [eventually_isInvertible_sliceTerms h.isSquareTerm h.adjoint_apply (⊥, a)]
    with δ h1
  exact ⟨⟨_, isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ a,
    (isInvertible_line_iff _).2 h1⟩, rfl⟩

/-- Gauge transformations carry the early limits along. -/
theorem smul_complexTerm_eq (g : D.turns) {δ : ℝ} (hc : CarriesTerm (-freeOperator hn)
      (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g)) (B (⊥, a)) (B' (⊥, a')))
    {β β' : D.ComplexTerm} (hβ : β.1 = D.sliceTerms B δ (⊥, a))
    (hβ' : β'.1 = D.sliceTerms B' δ (⊥, a')) :
    (g • .inr β : D.Label) = .inr β' := by
  have h1 := carriesTerm_smul g (.inr β : D.Label)
  have h2 := hc.termCongr (V := D.sectionEquiv) (D' := D.isParallelSymbol_slicePairSymbol.operator)
    (V' := D.turnSection g) (fun v => by
      rw [LinearMap.neg_apply, map_neg, sectionEquiv_freeOperator, neg_neg])
        (fun v => (sectionEquiv_turnFields g v).symm) δ
  exact congrArg Sum.inr (Subtype.ext ((eq_of_carriesTerm h1 h2
    (hβ.trans (sliceTerms_apply B δ _))).trans (hβ'.trans (sliceTerms_apply B' δ _)).symm))

/-- Operators that orient a point have the sign plus or minus one. -/
private theorem eventually_isSigned (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hD : D.HasRegularLines)
    (hb : ArePointPaths hn b) {τ : D.Label → D.Label → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.Label → D.Label → BorderFunction
        D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) {x : D.Monopole} (hγ : γ ⊥ = blowUp D.frame x.1)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (γ ⊥))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm), β.1 = D.sliceTerms B δ (⊥, ⊥) →
      ∃ m : ℤ, m * m = 1 ∧ IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
        ((ς δ (.inl x) (.inr β)).carried D.pairJets D.pairLp) f m := by
  rw [← switchedOperator_zero_bot] at hf
  have h1 := eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
    h.adjoint_apply 0 ⊥ hf
  filter_upwards [h1, hb.eventually_staysInvertible hT x] with δ h1 hx hδ β hβ
  obtain ⟨m, hm⟩ := h1 hδ ((ς δ (.inl x) (.inr β)).carried D.pairJets D.pairLp)
  refine ⟨m, ?_, hm⟩
  have h2 := areSigns_carried (isInvertible_movedTerm hD 1) (hς δ)
  have h3 : movedTerm b δ 1 (.inl x) = D.sliceTerms B δ (⊤, ⊥) := by
    rw [movedTerm_inl hx, sliceTerms_top_eq h (hγ ▸ hb.isPointPath x)]
  have h4 (l : Filter ℝ) : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  exact hm.hasSign.mul_self (h2.orients (.inl x) (.inr β)) (cylinderOperator_mem
    (tendsto_coe_add_atTop EReal.zero_ne_bot) (h4 _) (tendsto_coe_add_atBot EReal.zero_ne_top)
      (h4 _) h3 hβ)

/-- The transform of a border has the same sign. -/
private theorem isSigned_smul (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    (h' : AreSwitchedTerms hT D.perturbation γ' K' N' k' B')
    {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hb : ArePointPaths hn b) {δ : ℝ}
    (hδ : 0 < δ) {τ ς : D.Label → D.Label → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
        D.lpTurns (range .inr) τ ς) {x : D.Monopole} (g : D.turns)
    (ha : ∀ t : ℝ, t + a = a) (ha' : ∀ t : ℝ, t + a' = a') (hγ : γ a = blowUp D.frame x.1)
    (hγ' : γ' a' = blowUp D.frame (g • x).1) (hx : StaysInvertible b δ x) {β β' : D.ComplexTerm}
    (hβ : β.1 = D.sliceTerms B δ (⊥, a)) (hβ' : β'.1 = D.sliceTerms B' δ (⊥, a'))
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {m : ℤ}
    (hf : IsSigned hδ (D.cylinderOperator B δ 0 a)
      ((ς (.inl x) (.inr β)).carried D.pairJets D.pairLp) f m) :
    IsSigned hδ (D.cylinderOperator B' δ 0 a')
      ((ς (.inl (g • x)) (.inr β')).carried D.pairJets D.pairLp)
      (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) m := by
  have hp : IsPointPath hn D.perturbation (γ a) (b x) := hγ ▸ hb.isPointPath x
  have hp' : IsPointPath hn D.perturbation (γ' a') (b (g • x)) := hγ' ▸ hb.isPointPath (g • x)
  have hc := h.carriesTerm D.field_ne_zero (coe_mem_gaugeGroup g) D.contMDiff_field h' hp hp'
    (hb.carriesTerm g x 1)
  have h1 : movedTerm b δ 1 (.inl x) = D.sliceTerms B δ (⊤, a) :=
    (movedTerm_inl hx 1).trans (sliceTerms_top_eq h hp δ).symm
  have h2 := isSigned_gaugePath hς g ha ha' (fun t => hc t) hδ (y := .inr β) h1 hβ hf
  have h3 := smul_complexTerm_eq g (hc ⊥) hβ hβ'
  exact h3 ▸ h2

/-- **The transforms of the orientation of a monopole** orient the transforms of the monopole. -/
theorem ArePointPaths.isFraming_smul (hT : SolvableOperator (freeOperator hn))
    {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hb : ArePointPaths hn b) (g : D.turns)
    {x : D.Monopole} {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x.1))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
      (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)).IsFraming
      (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (g • x).1))
        (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) := by
  have hc (x : D.Monopole) :=
    isConfiguration_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero
  have h0 (x : D.Monopole) := exists_areSwitchedTerms_const D.contMDiff_field D.field_ne_zero
    D.isTame hT (hc x).1 (hc x).2.ne'
  obtain ⟨K, N, k, B, h⟩ := h0 x
  obtain ⟨K', N', k', B', h'⟩ := h0 (g • x)
  have h1 := h.carriesTerm D.field_ne_zero (coe_mem_gaugeGroup g) D.contMDiff_field h' (a := ⊥)
    (a' := ⊥) (hb.isPointPath x) (hb.isPointPath (g • x)) (hb.carriesTerm g x 1)
  have h2 := isFraming_gaugePath h h' (coe_mem_gaugeGroup g) (fun t => EReal.add_bot _)
    (fun t => EReal.add_bot _) (fun t => h1 t) (b := f)
  rw [switchedOperator_zero_bot, switchedOperator_zero_bot] at h2
  exact h2 hf

/-- **The sign of the orientation of a monopole** is the same for all weights which belong to an
ultrafilter, and the transforms have this sign, too. -/
theorem exists_endSign (hD : D.HasRegularLines) (hT : SolvableOperator (freeOperator hn))
    {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hb : ArePointPaths hn b)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {τ : D.Label → D.Label → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.Label → D.Label → BorderFunction
        D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) (x : D.Monopole)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x.1))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∃ m : ℤ, m * m = 1 ∧ ∀ (g : D.turns) {γ : EReal → BlownUp D.Slice}
      {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
      {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
      {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
        Completion (FrameFields D.isLocalFrameOn SpinorPair))},
      AreSwitchedTerms hT D.perturbation γ K N k B → ∀ {a : EReal}, (∀ t : ℝ, t + a = a) →
      γ a = blowUp D.frame (g • x).1 → ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm),
        β.1 = D.sliceTerms B δ (⊥, a) → IsSigned hδ (D.cylinderOperator B δ 0 a)
          ((ς δ (.inl (g • x)) (.inr β)).carried D.pairJets D.pairLp)
          (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
            (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) m := by
  have hc := isConfiguration_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero
  obtain ⟨K₀, N₀, k₀, B₀, h₀⟩ :=
    exists_areSwitchedTerms_const D.contMDiff_field D.field_ne_zero D.isTame hT hc.1 hc.2.ne'
  have h2 := exists_sign_of_eventually Subtype.val_injective
    (eventually_isSigned h₀ hD hb hς rfl hf) (eventually_exists_complexTerm h₀ ⊥) hU
  obtain ⟨m, hm, h2⟩ := h2
  refine ⟨m, hm, fun g γ K N k B h a ha hγ => ?_⟩
  filter_upwards [h2, hU (hb.eventually_staysInvertible hT x),
    hU (eventually_exists_complexTerm h₀ ⊥)] with δ h2 hx h3 hδ β hβ
  obtain ⟨β₀, hβ₀⟩ := h3
  exact isSigned_smul h₀ h hb hδ (hς δ) g (fun t => EReal.add_bot _) ha rfl hγ hx hβ₀ hβ
    (h2 hδ β₀ hβ₀)

end SliceDatum

end FurtherProofs.MonopoleKnot
