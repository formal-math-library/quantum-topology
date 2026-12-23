/-
Framings of switch squares are continuous where they are read by models.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.BorderReading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingWeight
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SwitchModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ComplexGlued
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlacedModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Framings read by models

Where the switch squares of a path have models in every order and every small weight, framings at
each point are already continuous framings: a border which frames the squares of an interval
frames them continuously, and glued borders which frame at each point of a set keep their
orientation locally.  So every statement about glued borders reduces to framings at each point.

## Main definitions

* `FarTopology.InstantonClosed.HasSwitchModels`: models in every order and small weight.

## Main results

* `FarTopology.InstantonClosed.isContinuousFraming_of_framings`: framings are continuous.
* `FarTopology.InstantonClosed.isGluedFraming_of_framings`: glued framings.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- The switch squares of `L` with the ends `Dm`, `Dp` have models in every order from the second
and every small weight. -/
def HasSwitchModels (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (Dm Dp : PairPath M → PairPath M) : Prop :=
  ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ F a B Xm Xp, IsSwitchModel e n d L Dm Dp F a B Xm Xp

variable {e : OrientedFrame o} {L : ℝ → Pair M → Pair M} {Dm Dp : PairPath M → PairPath M}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- Relative signs of translated borders. -/
theorem relSign_transport_shift (c : ℝ) {D D' : PairPath M → PairPath M}
    (hD : ∀ u, D' (shift c u) = shift c (D u)) (f g : Border (PairPath M) (PairPath M)) :
    relSign D' (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (f.transport (shift c) (shift (-c))) (g.transport (shift c) (shift (-c))) =
      relSign D (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        f g := by
  let C : BorderEquiv (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e : Set (PairPath M)) (evalForms M) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) :=
    { unknown := shiftEquiv M c
      rhs := shiftEquiv M c
      mem_unknown := shift_mem_iff c
      mem_rhs := shift_mem_iff c
      mem_form := fun q => ⟨fun h => by simpa [shift_shift] using comp_shift_mem_evalForms c h,
        fun h => comp_shift_mem_evalForms (-c) h⟩ }
  have h := C.relSign_push (D := D) (D' := D') (fun u => hD u)
    (fun w hw w' hw' => sub_mem hw hw') (zero_mem _) f g
  obtain ⟨m, n, ψ, Q, N⟩ := f
  obtain ⟨m', n', ψ', Q', N'⟩ := g
  exact h

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A switch operator moved to the centre of the path. -/
theorem switchOperator_shift (L : ℝ → Pair M → Pair M) (p : ℝ × ℝ) (u : PairPath M) :
    switchOperator L p (shift p.1 u) = shift p.1 (switchOperator L (0, p.2 - p.1) u) := by
  simp only [switchOperator, sub_zero]
  rw [← pathOperator_shift]
  congr 2
  funext t
  congr 1
  ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A glued border is the translate of the one centred at the first border. -/
theorem gluedBorder_centred (x y : Border (PairPath M) (PairPath M)) (p : ℝ × ℝ) :
    gluedBorder x y p =
      (gluedBorder x y (0, p.2 - p.1)).transport (shift p.1) (shift (-p.1)) := by
  rw [gluedBorder, gluedBorder, FloerAnalysis.Orientation.transport_append,
    transport_shift_shift, transport_shift_shift, add_zero, add_sub_cancel]

section Abstract

variable {S H P Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {Ψ : P →L[ℝ] (ℝ →ᵇ H)}
  {Q : (ℝ →ᵇ H) →L[ℝ] Y} {N : P →L[ℝ] Y}

/-- An equation has one solution operator. -/
theorem IsSolutionOperator.unique {B : ℝ → H →L[ℝ] H}
    {R R' : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P} (h : IsSolutionOperator i A B Ψ Q N R)
    (h' : IsSolutionOperator i A B Ψ Q N R') : R = R' :=
  ContinuousLinearMap.ext fun w => (h' w (R w)).1 ((h w (R w)).2 rfl)

/-- Solution operators depend continuously on the term. -/
theorem continuousWithinAt_solutionOperator [CompleteSpace H] [CompleteSpace P] {X : Type*}
    [TopologicalSpace X] {B : X → ℝ →ᵇ (H →L[ℝ] H)}
    {R : X → (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P} {T : Set X} {x₀ : X} (hx₀ : x₀ ∈ T)
    (hB : ContinuousWithinAt B T x₀) (hR : ∀ x ∈ T, IsSolutionOperator i A (B x) Ψ Q N (R x)) :
    ContinuousWithinAt R T x₀ := by
  have h0 : Tendsto (fun x => ‖B x - B x₀‖) (𝓝[T] x₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hB
  have hs : ∀ᶠ x in 𝓝[T] x₀, ‖R x₀‖ * ‖B x - B x₀‖ ≤ 1 / 2 :=
    (h0.const_mul ‖R x₀‖).eventually (ge_mem_nhds (by norm_num))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun x => norm_nonneg _) (g := fun x => 2 * ‖R x₀‖ ^ 2 * ‖B x - B x₀‖)
    ?_ (by simpa using h0.const_mul (2 * ‖R x₀‖ ^ 2)))
  filter_upwards [hs, self_mem_nhdsWithin] with x hx hxT
  obtain ⟨R', hR', -, hn⟩ := (hR x₀ hx₀).exists_near (B' := B x) (Ψ' := Ψ)
    (by rwa [sub_self, ContinuousLinearMap.opNorm_zero, add_zero])
  rw [(hR x hxT).unique hR']
  refine hn.trans (le_of_eq ?_)
  rw [sub_self, ContinuousLinearMap.opNorm_zero, add_zero]

/-- Translates of a bounded path which vanishes far out move continuously in the supremum. -/
theorem continuous_shiftPath_of_tendsto {g : ℝ →ᵇ H} (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    Continuous fun τ : ℝ => shiftPath τ g := by
  refine Metric.continuous_iff.2 fun τ₀ ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (g.continuous.uniformContinuous_of_tendsto_cocompact hg) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun τ hτ => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_) (half_lt_self hε)⟩
  rw [shiftPath_apply, shiftPath_apply]
  exact (hu (by simpa [Real.dist_eq] using hτ)).le

end Abstract

/-- The switch is uniformly continuous. -/
theorem uniformContinuous_smoothTransition : UniformContinuous Real.smoothTransition := by
  have h : Real.smoothTransition =
      (fun x : Icc (0 : ℝ) 1 => Real.smoothTransition x) ∘ projIcc 0 1 zero_le_one :=
    funext fun x => (Real.smoothTransition.projIcc).symm
  rw [h]
  exact (CompactSpace.uniformContinuous_of_continuous
    (Real.smoothTransition.continuous.comp continuous_subtype_val)).comp
      (LipschitzWith.projIcc zero_le_one).uniformContinuous

/-- Switched terms move continuously with the switch in the supremum. -/
theorem continuous_switchTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)) : Continuous fun r => switchTerm B₀ B₁ r := by
  refine Metric.continuous_iff.2 fun r₀ ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 uniformContinuous_smoothTransition
    (ε / (2 * (‖B₁ - B₀‖ + 1))) (by positivity)
  refine ⟨δ, hδ, fun r hr => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_) (half_lt_self hε)⟩
  have h := (hu (show dist (r - t) (r₀ - t) < δ by simpa [Real.dist_eq] using hr)).le
  rw [Real.dist_eq] at h
  simp only [switchTerm_apply, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  refine (mul_le_mul h ((B₁ - B₀).norm_coe_le_norm t) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [norm_nonneg (B₁ - B₀)]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The constant path of the frame rests. -/
theorem isRestingPath_const (e f : OrientedFrame o) : IsRestingPath e (fun _ => f) 0 :=
  ⟨fun i j => (contMDiff_transition e f i j).comp contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A section of the orientations has every small weight and is read there by a path which
vanishes far out. -/
theorem eventually_vanishingPath (n : ℕ) {u : PairPath M} (hu : u ∈ orientationSubmodule e) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), u ∈ weightedPaths e d d ∧
      ∃ g : ℝ →ᵇ Completion (PairFields e), Tendsto g (cocompact ℝ) (𝓝 0) ∧
        ∀ t, g t = Real.exp (d * t) •
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (smoothField e ⟨u, orientationSubmodule_le_smoothPaths hu⟩ t) := by
  obtain ⟨ρ, hρ, hb⟩ : ∃ ρ > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η ρ t) • u t := by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact hu
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hρ)] with d hd hdρ
  have hd0 : (0 : ℝ) < d := hd
  obtain ⟨g, hg, hgt⟩ := exists_vanishingPath (n := n) (isRestingPath_const e e)
    ⟨u, orientationSubmodule_le_smoothPaths hu⟩ (half_lt_self hd0) hdρ (hb _ (half_pos hd0))
  exact ⟨isBddPairPath_exp_smul_of_le le_rfl hdρ.le (hb d hd0), g, hg,
    fun t => by rw [hgt, pathPairFields_const]⟩

/-- **Evaluations of translates** are functionals of a reading, jointly continuous in the
translation and the path. -/
theorem exists_readEval {n : ℕ} (hn : 2 ≤ n) {F : ℝ → OrientedFrame o} {a : ℝ}
    (hF : IsRestingPath e F a) (d : ℝ) {q : PairPath M → ℝ} (hq : q ∈ evalForms M) :
    ∃ Λ : ℝ → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      Continuous (fun p : ℝ × (ℝ →ᵇ Completion (PairFields e)) => Λ p.1 p.2) ∧
      ∀ (c : ℝ) (u : smoothPaths M) (v : ℝ →ᵇ Completion (PairFields e)),
        (∀ t, v t = Real.exp (d * t) •
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (pathPairFields e F u t)) → q (shift c (u : PairPath M)) = Λ c v := by
  obtain ⟨t₀, x, φ, hφ⟩ := exists_evalForms_functional (e := e) hq
  obtain ⟨ℓ, hℓ⟩ := exists_evalFunctional (e := e) hn x φ
  obtain ⟨Θ, hΘ, -, -⟩ := exists_frameChange hF (isRestingPath_const e e) hn
  refine ⟨fun c => Real.exp (-(d * (t₀ - c))) •
    (ℓ ∘L Θ (t₀ - c) ∘L BoundedContinuousFunction.evalCLM ℝ (t₀ - c)), ?_, fun c u v hv => ?_⟩
  · have hc : Continuous fun p : ℝ × (ℝ →ᵇ Completion (PairFields e)) => t₀ - p.1 := by fun_prop
    exact (continuous_const.mul hc).neg.rexp.smul (ℓ.continuous.comp
      ((Θ.continuous.comp hc).clm_apply (continuous_eval.comp (continuous_snd.prodMk hc))))
  · change _ = Real.exp (-(d * (t₀ - c))) • ℓ (Θ (t₀ - c) (v (t₀ - c)))
    rw [hφ _ (smoothField e u (t₀ - c)) (toPair_smoothField u (t₀ - c)), ← hℓ, hv, map_smul, hΘ,
      pathPairFields_const, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]

/-- **A framing stays one for nearby switches.** -/
theorem eventually_isFraming_switch (hm : HasSwitchModels e L Dm Dp) {r₀ : ℝ}
    {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator L (0, r₀)) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M)) :
    ∀ᶠ r in 𝓝 r₀, g.IsFraming (switchOperator L (0, r)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
  obtain ⟨d, ⟨F, a, B, Xm, Xp, hS⟩, hrd⟩ :=
    ((hm 2 le_rfl).and (eventually_exists_isBorderReading le_rfl g hg.1 hg.2.1)).exists
  obtain ⟨Ψ, Q, hr⟩ := hrd F a hS.rest
  obtain ⟨R, hR⟩ := (hS.switched r₀).exists_solutionOperator hr hg
  have h0 := tendsto_iff_norm_sub_tendsto_zero.1
    ((continuous_switchTerm (B 0) (B 1)).tendsto r₀)
  filter_upwards [(h0.const_mul ‖R‖).eventually
    (ge_mem_nhds (show ‖R‖ * 0 < 1 / 2 by norm_num))] with r hx
  obtain ⟨R', hR', -, -⟩ := hR.exists_near (B' := switchTerm (B 0) (B 1) r) (Ψ' := Ψ)
    (by rwa [sub_self, ContinuousLinearMap.opNorm_zero, add_zero])
  exact (hS.switched r).isFraming hr hR'

/-- **Framings are continuous.**  A border which frames the switch squares at the times of a set
frames them continuously there. -/
theorem isContinuousFraming_of_framings (hm : HasSwitchModels e L Dm Dp) {S : Set ℝ}
    {g : Border (PairPath M) (PairPath M)}
    (hg : ∀ r ∈ S, g.IsFraming (switchOperator L (0, r)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    IsContinuousFraming (fun r => switchOperator L (0, r))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) S g := by
  refine ⟨hg, fun f hf y => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨continuousOn_empty _, fun _ _ => continuousOn_empty _⟩
  obtain ⟨d, ⟨F, a, B, Xm, Xp, hS⟩, hrd, hfw, k, -, hk⟩ := ((hm 2 le_rfl).and
    ((eventually_exists_isBorderReading le_rfl g (hg s hs).1 (hg s hs).2.1).and
      (eventually_vanishingPath 2 hf))).exists
  obtain ⟨Ψ, Q, hr⟩ := hrd F a hS.rest
  obtain ⟨Θ, hΘ, -, -⟩ := exists_frameChange (isRestingPath_const e e) hS.rest le_rfl
  set w : smoothPaths M := ⟨f, orientationSubmodule_le_smoothPaths hf⟩
  have hfield : ∀ t, mulOp Θ k t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
        (pathPairFields e F w t) := fun t => by
    rw [mulOp_apply, hk, map_smul, ← pathPairFields_const, hΘ]
  have hex : ∀ r, ∃ R, r ∈ S → IsSolutionOperator toCompletion (movingOrderHessian e F 2)
      (switchTerm (B 0) (B 1) r) Ψ Q g.M.mulVecLin.toContinuousLinearMap R := fun r => by
    by_cases h : r ∈ S
    · exact ((hS.switched r).exists_solutionOperator hr (hg r h)).imp fun _ h' _ => h'
    · exact ⟨0, fun h' => absurd h' h⟩
  choose R hR using hex
  have hsol : ContinuousOn (fun r => R r (mulOp Θ k, y)) S := fun r hr' =>
    (ContinuousLinearMap.apply ℝ ((ℝ →ᵇ Completion (PairFields e)) × (Fin g.m → ℝ))
      (mulOp Θ k, y)).continuous.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_solutionOperator hr'
          (continuous_switchTerm (B 0) (B 1)).continuousWithinAt hR)
  have hu := fun r hr' => (hS.switched r).solve_reading hr (hR r hr') w hf hfw _ hfield y
  refine ⟨hsol.snd.congr fun r hr' => ?_, fun q hq => ?_⟩
  · obtain ⟨u, -, hsu, -⟩ := hu r hr'
    exact congrArg Prod.snd hsu
  · obtain ⟨Λ, hΛc, hΛ⟩ := exists_readEval le_rfl hS.rest d hq
    refine ((hΛc.comp_continuousOn ((continuousOn_const (c := (0 : ℝ))).prodMk hsol.fst)) :).congr
      fun r hr' => ?_
    obtain ⟨u, -, hsu, hv⟩ := hu r hr'
    have h := hΛ 0 u _ hv
    rw [shift_zero] at h
    exact (congrArg q (congrArg Prod.fst hsu)).trans h

/-- A functional of translated paths is continuous where their weighted fields are. -/
theorem continuousWithinAt_readEval {F : ℝ → OrientedFrame o} {a : ℝ} (hF : IsRestingPath e F a)
    {d : ℝ} {p : PairPath M → ℝ} (hp : p ∈ evalForms M) {X : Type*} [TopologicalSpace X]
    {T : Set X} {x₀ : X} (hx₀ : x₀ ∈ T) {σ : X → ℝ} (hσ : ContinuousWithinAt σ T x₀)
    {v : X → ℝ →ᵇ Completion (PairFields e)} (hv : ContinuousWithinAt v T x₀)
    {u : X → PairPath M}
    (h : ∀ x ∈ T, ∃ u' : smoothPaths M, u x = u' ∧ ∀ t, v x t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
        (pathPairFields e F u' t)) :
    ContinuousWithinAt (fun x => p (shift (σ x) (u x))) T x₀ := by
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_readEval le_rfl hF d hp
  have hc : ContinuousWithinAt (fun x => Λ (σ x) (v x)) T x₀ :=
    ContinuousAt.comp_continuousWithinAt (g := fun p : ℝ × _ => Λ p.1 p.2)
      (f := fun x => (σ x, v x)) hΛc.continuousAt (hσ.prodMk hv)
  have key : ∀ x ∈ T, p (shift (σ x) (u x)) = Λ (σ x) (v x) := fun x hx => by
    obtain ⟨u', hu', hv'⟩ := h x hx
    rw [hu']
    exact hΛ _ u' _ hv'
  exact hc.congr key (key x₀ hx₀)

omit [ConnectedSpace M] in
/-- The weighted field of a translated path, from that of the path. -/
theorem shifted_field {F : ℝ → OrientedFrame o} {d : ℝ}
    {Θ : ℝ →ᵇ Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΘ : ∀ (u : smoothPaths M) (t : ℝ),
      Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
          (pathPairFields e (fun _ => e) u t)) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
          (pathPairFields e F u t))
    {v : PairPath M} (hv : v ∈ orientationSubmodule e) {k : ℝ →ᵇ Completion (PairFields e)}
    (hk : ∀ t, k t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
        (smoothField e ⟨v, orientationSubmodule_le_smoothPaths hv⟩ t))
    (c t : ℝ) :
    Real.exp (d * c) • Θ t (k (t + -c)) = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
        (pathPairFields e F ⟨shift c v, orientationSubmodule_le_smoothPaths
          (shift_mem_orientationSubmodule _ hv)⟩ t) := by
  have hs : smoothField e ⟨shift c v, orientationSubmodule_le_smoothPaths
        (shift_mem_orientationSubmodule _ hv)⟩ t =
      smoothField e ⟨v, orientationSubmodule_le_smoothPaths hv⟩ (t + -c) :=
    toPair_injective (by simp only [toPair_smoothField, shift, sub_eq_add_neg])
  rw [hk, ← hs, ← pathPairFields_const, map_smul, hΘ, smul_smul, ← Real.exp_add, mul_add,
    mul_neg, add_comm (d * t), add_neg_cancel_left]

/-- **Translated borders keep their orientation.**  Against a fixed framing, framings whose
vectors and functions are translated continuously keep their relative sign locally. -/
theorem eventually_relSign_shifted (hm : HasSwitchModels e L Dm Dp)
    (hlin : ∀ r, IsLinearMap ℝ fun u : orientationSubmodule e => switchOperator L (0, r) u)
    {X : Type*} [TopologicalSpace X] {T : Set X} {x₀ : X} (hx₀ : x₀ ∈ T) {r : X → ℝ}
    (hr : ContinuousWithinAt r T x₀) {g : Border (PairPath M) (PairPath M)}
    (hg : ∀ x ∈ T, g.IsFraming (switchOperator L (0, r x)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M))
    {m k : ℕ} {ψ : Fin m → PairPath M} (hψ : ∀ j, ψ j ∈ orientationSubmodule e)
    {q : Fin k → PairPath M → ℝ} (hq : ∀ i, q i ∈ evalForms M) {N : Matrix (Fin k) (Fin m) ℝ}
    {τ : X → Fin m → ℝ} (hτ : ContinuousWithinAt τ T x₀) {σ : X → Fin k → ℝ}
    (hσ : ContinuousWithinAt σ T x₀)
    (hb : ∀ x ∈ T, Border.IsFraming
      (⟨m, k, fun j => shift (τ x j) (ψ j), fun u i => q i (shift (σ x i) u), N⟩ :
        Border (PairPath M) (PairPath M)) (switchOperator L (0, r x)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ x in 𝓝[T] x₀, relSign (switchOperator L (0, r x))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (⟨m, k, fun j => shift (τ x j) (ψ j), fun u i => q i (shift (σ x i) u), N⟩ :
          Border (PairPath M) (PairPath M)) g =
      relSign (switchOperator L (0, r x₀)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M)
        (⟨m, k, fun j => shift (τ x₀ j) (ψ j), fun u i => q i (shift (σ x₀ i) u), N⟩ :
          Border (PairPath M) (PairPath M)) g := by
  refine eventually_relSign_eq (D := fun x => switchOperator L (0, r x))
    (ψ := fun x j => shift (τ x j) (ψ j)) (Q := fun x u i => q i (shift (σ x i) u)) hx₀
    (fun x _ => hlin _) hb hg fun c w hw y => ?_
  obtain ⟨d, ⟨F, a, B, Xm, Xp, hS⟩, hrd, ⟨hwd, k₀, -, hk₀⟩, hψd⟩ := ((hm 2 le_rfl).and
    ((eventually_exists_isBorderReading le_rfl g (hg x₀ hx₀).1 (hg x₀ hx₀).2.1).and
      ((eventually_vanishingPath 2 hw).and
        (eventually_all.2 fun j => eventually_vanishingPath 2 (hψ j))))).exists
  choose hψw k₁ hk₁0 hk₁ using hψd
  obtain ⟨Ψ, Q, hrb⟩ := hrd F a hS.rest
  obtain ⟨Θ, hΘ, -, -⟩ := exists_frameChange (isRestingPath_const e e) hS.rest le_rfl
  -- the moving data in the reading
  set ws : smoothPaths M := ⟨w, orientationSubmodule_le_smoothPaths hw⟩
  let us : X → Fin m → smoothPaths M := fun x j => ⟨shift (τ x j) (ψ j),
    orientationSubmodule_le_smoothPaths (shift_mem_orientationSubmodule _ (hψ j))⟩
  set W : X → smoothPaths M := fun x => ∑ j, c j • us x j + ws
  have hW : ∀ x, (W x : PairPath M) = ∑ j, c j • shift (τ x j) (ψ j) + w := fun x => by
    simp [W, us, ws]
  have hWU : ∀ x, (W x : PairPath M) ∈ orientationSubmodule e := fun x =>
    Set.mem_of_eq_of_mem (hW x) (add_mem (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (shift_mem_orientationSubmodule _ (hψ j))) hw)
  have hWd : ∀ x, (W x : PairPath M) ∈ weightedPaths e d d := fun x =>
    Set.mem_of_eq_of_mem (hW x) (add_mem (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (shift_mem_weightedPaths _ (hψw j))) hwd)
  set f : X → ℝ →ᵇ Completion (PairFields e) := fun x =>
    ∑ j, c j • Real.exp (d * τ x j) • mulOp Θ (shiftPath (-(τ x j)) (k₁ j)) + mulOp Θ k₀
  have hfield : ∀ x t, f x t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
        (pathPairFields e F (W x) t) := fun x t => by
    have h₁ : ∀ j, Real.exp (d * τ x j) • Θ t (k₁ j (t + -(τ x j))) = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed 2
          (pathPairFields e F (us x j) t) := fun j => shifted_field hΘ (hψ j) (hk₁ j) (τ x j) t
    simp only [f, W, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_sum,
      BoundedContinuousFunction.coe_smul, mulOp_apply, shiftPath_apply, h₁, hk₀,
      ← pathPairFields_const, hΘ, smul_add, Finset.smul_sum, smul_comm (Real.exp (d * t)), ws]
  have hfc : ContinuousWithinAt f T x₀ := by
    refine ContinuousWithinAt.add (tendsto_finsetSum _ fun j _ => Tendsto.const_smul ?_ (c j))
      continuousWithinAt_const
    have hj : ContinuousWithinAt (fun x => τ x j) T x₀ := continuousWithinAt_pi.1 hτ j
    exact ((continuous_const.mul continuous_id).rexp.smul ((mulOp Θ).continuous.comp
      ((continuous_shiftPath_of_tendsto (hk₁0 j)).comp continuous_neg))).continuousAt.tendsto.comp
        hj
  clear_value f W
  have hex : ∀ x, ∃ R, x ∈ T → IsSolutionOperator toCompletion (movingOrderHessian e F 2)
      (switchTerm (B 0) (B 1) (r x)) Ψ Q g.M.mulVecLin.toContinuousLinearMap R := fun x => by
    by_cases h : x ∈ T
    · exact ((hS.switched (r x)).exists_solutionOperator hrb (hg x h)).imp fun _ h' _ => h'
    · exact ⟨0, fun h' => absurd h' h⟩
  choose R hR using hex
  have hRc : ContinuousWithinAt R T x₀ := continuousWithinAt_solutionOperator hx₀
    ((continuous_switchTerm (B 0) (B 1)).continuousAt.comp_continuousWithinAt hr) hR
  have hsol : ContinuousWithinAt (fun x => R x (f x, y)) T x₀ :=
    hRc.clm_apply (hfc.prodMk continuousWithinAt_const)
  have hu := fun x (hx : x ∈ T) => (hS.switched (r x)).solve_reading hrb (hR x hx) (W x) (hWU x)
    (hWd x) (f x) (hfield x) y
  simp only [hW] at hu
  have hfst := fun x (hx : x ∈ T) => (hu x hx).imp fun _ h =>
    And.intro (congrArg Prod.fst h.2.1) h.2.2
  refine ⟨hsol.snd.congr (fun x hx => ?_) ?_, fun i => ?_, fun p hp => ?_⟩
  · obtain ⟨u, -, hsu, -⟩ := hu x hx
    exact congrArg Prod.snd hsu
  · obtain ⟨u, -, hsu, -⟩ := hu x₀ hx₀
    exact congrArg Prod.snd hsu
  · exact continuousWithinAt_readEval hS.rest (hq i) hx₀ (continuousWithinAt_pi.1 hσ i)
      hsol.fst hfst
  · refine (continuousWithinAt_readEval hS.rest hp hx₀ (continuousWithinAt_const (b := (0 : ℝ)))
      hsol.fst hfst).congr (fun x _ => ?_) ?_ <;> rw [shift_zero]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A glued border centred at its first part, with its translations listed. -/
theorem exists_gluedBorder_eq_shifted (x y : Border (PairPath M) (PairPath M)) :
    ∃ (m k : ℕ) (ψ : Fin m → PairPath M) (q : Fin k → PairPath M → ℝ)
      (N : Matrix (Fin k) (Fin m) ℝ) (τ : ℝ → Fin m → ℝ) (σ : ℝ → Fin k → ℝ),
      Continuous τ ∧ Continuous σ ∧
      ∀ r, gluedBorder x y (0, r) =
        ⟨m, k, fun j => shift (τ r j) (ψ j), fun u i => q i (shift (σ r i) u), N⟩ := by
  obtain ⟨m, k, ψ, Q, N⟩ := x
  obtain ⟨m', k', ψ', Q', N'⟩ := y
  refine ⟨m + m', k + k', Fin.append ψ ψ', fun i u => Fin.append (Q u) (Q' u) i,
    Matrix.of fun i j =>
      Fin.addCases (fun i₁ => Fin.addCases (N i₁) 0 j) (fun i₂ => Fin.addCases 0 (N' i₂) j) i,
    fun r => Fin.append (fun _ => 0) fun _ => r, fun r => Fin.append (fun _ => 0) fun _ => -r,
    continuous_pi (Fin.addCases (fun j => by simp [continuous_const]) fun j => by
      simp [continuous_id']),
    continuous_pi (Fin.addCases (fun j => by simp [continuous_const]) fun j => by
      simp [continuous_neg]), fun r => ?_⟩
  refine Border.mk_eq_mk rfl rfl (fun j => ?_) (fun u i => ?_) fun i j => rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **Glued framings.**  Glued borders which frame at each point of a set keep their orientation
locally there. -/
theorem isGluedFraming_of_framings (hL : IsLocallyFramed e L) (hm : HasSwitchModels e L Dm Dp)
    {x y : Border (PairPath M) (PairPath M)} {S : Set (ℝ × ℝ)}
    (hf : ∀ p ∈ S, (gluedBorder x y p).IsFraming (switchOperator L p) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    IsGluedFraming e L x y S := by
  intro p₀ hp₀
  obtain ⟨g, V, hV, hgc⟩ := (hL p₀).2
  set D : ℝ → PairPath M → PairPath M := fun r => switchOperator L (0, r)
  have hback : ∀ (p : ℝ × ℝ) u,
      D (p.2 - p.1) (shift (-p.1) u) = shift (-p.1) (switchOperator L p u) := fun p u => by
    conv_rhs => rw [show u = shift p.1 (shift (-p.1) u) by simp [shift_shift],
      switchOperator_shift, shift_shift, neg_add_cancel, shift_zero]
  set fb : ℝ → Border (PairPath M) (PairPath M) := fun r => gluedBorder x y (0, r)
  have hcb : ∀ p : ℝ × ℝ, (gluedBorder x y p).transport (shift (-p.1)) (shift (- -p.1)) =
      fb (p.2 - p.1) := fun p => by
    rw [gluedBorder_centred x y p, transport_shift_shift, neg_add_cancel, transport_shift_zero]
  have hfb : ∀ p ∈ S, (fb (p.2 - p.1)).IsFraming (D (p.2 - p.1)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := fun p hp => by
    rw [← hcb]
    exact isFraming_transport_shift _ (hback p) (hf p hp)
  have hrc : Continuous fun p : ℝ × ℝ => p.2 - p.1 := by fun_prop
  set f₀ := fb (p₀.2 - p₀.1)
  have hopen : ∀ᶠ p in 𝓝 p₀, f₀.IsFraming (D (p.2 - p.1)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) :=
    (hrc.tendsto p₀).eventually (eventually_isFraming_switch hm (hfb p₀ hp₀))
  set U : Set (ℝ × ℝ) := (V ∩ {p | f₀.IsFraming (D (p.2 - p.1)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)}) ∩ S
  have hU : U ∈ 𝓝[S] p₀ := inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hV hopen))
    self_mem_nhdsWithin
  have hp₀U : p₀ ∈ U := mem_of_mem_nhdsWithin hp₀ hU
  have hG : ∀ p ∈ U, (g.transport (shift (-p.1)) (shift (- -p.1))).IsFraming (D (p.2 - p.1))
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := fun p hp =>
    isFraming_transport_shift _ (hback p) (hgc.1 p hp.1.1)
  have hlin : ∀ r, IsLinearMap ℝ fun u : orientationSubmodule e => D r u := fun r => (hL _).1
  obtain ⟨m, k, ψ, q, N, τ, σ, hτ, hσ, hxy⟩ := exists_gluedBorder_eq_shifted x y
  have h1 : ∀ᶠ p in 𝓝[U] p₀, relSign (D (p.2 - p.1))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (fb (p.2 - p.1)) f₀ =
      relSign (D (p₀.2 - p₀.1)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (fb (p₀.2 - p₀.1)) f₀ := by
    have h := hfb p₀ hp₀
    simp only [fb, hxy] at h ⊢
    exact eventually_relSign_shifted (m := m) (k := k) (q := q) (N := N)
      (τ := fun p => τ (p.2 - p.1)) (σ := fun p => σ (p.2 - p.1)) hm hlin hp₀U
      hrc.continuousWithinAt (fun p hp => hp.1.2) (fun j => (shift_mem_iff _ _).1 (h.1 j))
      (fun i => by
        have h' := comp_shift_mem_evalForms (-σ (p₀.2 - p₀.1) i) (h.2.1 i)
        simpa [Border.Q, shift_shift] using h')
      (hτ.comp hrc).continuousWithinAt (hσ.comp hrc).continuousWithinAt
      fun p hp => by simpa only [fb, hxy] using hfb p hp.2
  have h2 : ∀ᶠ p in 𝓝[U] p₀, relSign (D (p.2 - p.1))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (g.transport (shift (-p.1)) (shift (- -p.1))) f₀ =
      relSign (D (p₀.2 - p₀.1)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M)
        (g.transport (shift (-p₀.1)) (shift (- -p₀.1))) f₀ := by
    obtain ⟨mg, kg, ψg, Qg, Ng⟩ := g
    have h := hgc.1 p₀ hp₀U.1.1
    exact eventually_relSign_shifted (q := fun i u => Qg u i) (τ := fun p _ => -p.1)
      (σ := fun p _ => - -p.1) hm hlin hp₀U hrc.continuousWithinAt (fun p hp => hp.1.2) h.1 h.2.1
      (continuous_pi fun _ => continuous_fst.neg).continuousWithinAt
      (continuous_pi fun _ => continuous_fst.neg.neg).continuousWithinAt hG
  have key : ∀ p ∈ U, relSign (switchOperator L p) (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e) (evalForms M) (gluedBorder x y p) g =
    relSign (D (p.2 - p.1)) (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e)
        (evalForms M) (fb (p.2 - p.1)) f₀ *
      relSign (D (p.2 - p.1)) (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e)
        (evalForms M) (g.transport (shift (-p.1)) (shift (- -p.1))) f₀ := fun p hp => by
    rw [← relSign_transport_shift (-p.1) (hback p) (gluedBorder x y p) g, hcb,
      SingularInstanton.relSign_comm (hlin _)
        (f := g.transport (shift (-p.1)) (shift (- -p.1))),
      SingularInstanton.relSign_mul (hlin _) (hfb p hp.2) hp.1.2 (hG p hp)
        ((hfb p hp.2).index_eq (hlin _) hp.1.2) (hp.1.2.index_eq (hlin _) (hG p hp))]
  refine ⟨g, _, inter_mem hU (nhdsWithin_le_of_mem hU (h1.and h2)),
    ⟨fun p hp => hgc.1 p hp.1.1.1, fun w hw z => ⟨((hgc.2 w hw z).1).mono fun p hp => hp.1.1.1,
      fun a ha => ((hgc.2 w hw z).2 a ha).mono fun p hp => hp.1.1.1⟩⟩,
    fun p hp => ⟨hf p hp.1.2, ?_⟩⟩
  rw [key p hp.1, key p₀ hp₀U, hp.2.1, hp.2.2]

end FarTopology.InstantonClosed

end
