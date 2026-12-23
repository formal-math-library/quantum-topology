/-
The sign of a trajectory depends on the framings of its ends through their orientations alone.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SplicedSigns
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.TrajectorySign
import Canon.Lemmas.GaugeAnalysis.ClosedRegauge
import Canon.Lemmas.FurtherNotions.InstantonFloer.StandingHypothesis

/-!
# Signs and the orientations of the ends

Far from a path the operator with the switch there is that of its end, so two framings of the end,
each glued to one framing of the path, keep their relative sign.  Hence other framings of the two
ends multiply the sign of a trajectory, and that of its orbit, by their relative signs.

## Main results

* `FarTopology.InstantonClosed.eventually_relSign_early_end`,
  `FarTopology.InstantonClosed.eventually_relSign_late_end`: two framings of an end.
* `GaugeAnalysis.isTrajectorySign_mul_relSign`: the sign of a trajectory.
* `GaugeAnalysis.isOrbitSign_mul_relSign`: the sign of an orbit.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

namespace FarTopology.InstantonClosed

variable {n : ℕ} {d a : ℝ} {L : ℝ → Pair M → Pair M} {Dm Dp : PairPath M → PairPath M}
  {F : ℝ → OrientedFrame o}
  {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {b c f f' : Border (PairPath M) (PairPath M)}

omit [ConnectedSpace M] in
/-- Far before the path its model is that of the early end. -/
theorem IsSwitchModel.isSplicedModel_early (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp) :
    IsSplicedModel e atBot id (fun _ => 0) (fun _ => F (-a)) F (fun _ => F)
      (fun j => BoundedContinuousFunction.const ℝ (Xm j)) B fun _ => B where
  gap := by simpa using tendsto_neg_atBot_atTop (G := ℝ)
  frame_left ρ := (eventually_le_atBot (2 * (-a - ρ))).mono fun r hr t ht =>
    h.rest.left t (by simp only [id_eq] at ht; linarith)
  frame_right ρ := .of_forall fun r t _ => by rw [sub_zero]
  near_left ρ ε hε := by
    obtain ⟨S, hS⟩ := eventually_atBot.1 (eventually_all.2 fun j =>
      (h.tendsto_atBot j).eventually (Metric.closedBall_mem_nhds (Xm j) hε))
    filter_upwards [eventually_le_atBot (2 * (S - ρ))] with r hr t ht j
    simpa [dist_eq_norm] using hS t (by simp only [id_eq] at ht; linarith) j
  near_right ρ ε hε := .of_forall fun r t _ j => by simpa using hε.le

omit [ConnectedSpace M] in
/-- Far after the path its model is that of the late end. -/
theorem IsSwitchModel.isSplicedModel_late (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp) :
    IsSplicedModel e atTop (fun _ => 0) id F (fun _ => F a) (fun _ => F) B
      (fun j => BoundedContinuousFunction.const ℝ (Xp j)) fun _ => B where
  gap := tendsto_id.congr fun r => (sub_zero r).symm
  frame_left ρ := .of_forall fun r t _ => by rw [sub_zero]
  frame_right ρ := (eventually_ge_atTop (2 * (a + ρ))).mono fun r hr t ht =>
    h.rest.right t (by simp only [id_eq] at ht; linarith)
  near_left ρ ε hε := .of_forall fun r t _ j => by simpa using hε.le
  near_right ρ ε hε := by
    obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_all.2 fun j =>
      (h.tendsto_atTop j).eventually (Metric.closedBall_mem_nhds (Xp j) hε))
    filter_upwards [eventually_ge_atTop (2 * (S + ρ))] with r hr t ht j
    simpa [dist_eq_norm] using hS t (by simp only [id_eq] at ht; linarith) j

omit [ConnectedSpace M] in
/-- The operators of the ends of a model are linear on the orientation sections. -/
theorem IsSwitchModel.isLinearMap_ends (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp) :
    (IsLinearMap ℝ fun u : orientationSubmodule e => Dm u) ∧
      IsLinearMap ℝ fun u : orientationSubmodule e => Dp u := by
  obtain ⟨_, _, _, -, -, hm, -⟩ := h.early
  obtain ⟨_, _, _, -, -, hp, -⟩ := h.late
  exact ⟨hm.isLinearMap orientationSubmodule_le_smoothPaths,
    hp.isLinearMap orientationSubmodule_le_smoothPaths⟩

/-- **Two framings of the early end**, glued to a framing of the path with the switch far before,
keep their relative sign. -/
theorem eventually_relSign_early_end (hm : HasSwitchModels e L Dm Dp) (hb : IsPathFraming e L b)
    (hf : f.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hf' : f'.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ r : ℝ in atBot,
      relSign (switchOperator L (0, r)) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder b f (0, r))
          (gluedBorder b f' (0, r)) =
        relSign Dm (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e)
          (evalForms M) f f' := by
  obtain ⟨d, ⟨F, a, B, Xm, Xp, h⟩, h₁, h₂, h₃⟩ := ((hm 2 le_rfl).and
    ((eventually_exists_isBorderReading le_rfl f hf.1 hf.2.1).and
      ((eventually_exists_isBorderReading le_rfl f' hf'.1 hf'.2.1).and
        (eventually_exists_isBorderReading le_rfl b hb.2.1 hb.2.2.1)))).exists
  have hF := isRestingPath_const (M := M) e (F (-a))
  obtain ⟨Ψ, Q, hr⟩ := h₁ _ 0 hF
  obtain ⟨Ψ', Q', hr'⟩ := h₂ _ 0 hF
  obtain ⟨Ψb, Qb, hrb⟩ := h₃ F a h.rest
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h.early hr hf
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h.early hr' hf'
  obtain ⟨pz, -, -, hpz⟩ := exists_gluingPiece h.linearised hrb hb.2
  have hs := h.isSplicedModel_early
  have hT := isSplicedTerm_switch_left hs 0
  simp only [id_eq, add_zero] at hT
  have h0 : Tendsto (0 : ℝ →ᵇ Completion (PairFields e)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds
  obtain ⟨mz, kz, ψ, R, N⟩ := b
  refine eventually_relSign_append_moved le_rfl
    (.of_forall fun r => h.isLinearMap_switched r) h.isLinearMap_ends.1
    (φ := fun _ j => shift 0 (ψ j)) (R := fun _ u => R (shift (-0) u)) (N := fun _ => N)
    (c := id) hr hr' hf hf' h.early p'
    (P' := Fin mz → ℝ) (Y' := Fin kz → ℝ) ?_ fun w hw y δ hδ ρ => ?_
  · filter_upwards [
      eventually_exists_spliced_pieces le_rfl hs hF h.rest (.of_forall fun _ => h.rest) p hp pz hpz
        hT h0 h0 0 0 one_pos 0,
      eventually_exists_spliced_pieces le_rfl hs hF h.rest (.of_forall fun _ => h.rest) p' hp' pz
        hpz hT h0 h0 0 0 one_pos 0] with r hq hq'
    obtain ⟨q, -⟩ := hq.1
    obtain ⟨q', -⟩ := hq'.1
    exact ⟨q.isFraming (h.switched _), q'.isFraming (h.switched _)⟩
  · filter_upwards [eventually_exists_spliced_pieces le_rfl hs hF h.rest
      (.of_forall fun _ => h.rest) p' hp' pz hpz hT hw h0 y 0 hδ ρ] with r hq
    exact ⟨_, _, h.switched _, hq.1⟩

/-- **Two framings of the late end**, glued to a complex framing of the path with the switch far
after, keep their relative sign. -/
theorem eventually_relSign_late_end (hm : HasSwitchModels e L Dm Dp)
    (hc : IsPathComplexFraming e L c)
    (hf : f.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hf' : f'.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ r : ℝ in atTop,
      relSign (switchOperator L (0, r)) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder c f (0, r))
          (gluedBorder c f' (0, r)) =
        relSign Dp (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e)
          (evalForms M) f f' := by
  obtain ⟨-, -, -, -, -, -, -, hcf⟩ := hc
  obtain ⟨d, ⟨F, a, B, Xm, Xp, h⟩, h₁, h₂, h₃⟩ := ((hm 2 le_rfl).and
    ((eventually_exists_isBorderReading le_rfl f hf.1 hf.2.1).and
      ((eventually_exists_isBorderReading le_rfl f' hf'.1 hf'.2.1).and
        (eventually_exists_isBorderReading le_rfl c hcf.1 hcf.2.1)))).exists
  have hF := isRestingPath_const (M := M) e (F a)
  obtain ⟨Ψ, Q, hr⟩ := h₁ _ 0 hF
  obtain ⟨Ψ', Q', hr'⟩ := h₂ _ 0 hF
  obtain ⟨Ψc, Qc, hrc⟩ := h₃ F a h.rest
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h.late hr hf
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h.late hr' hf'
  obtain ⟨pz, -, -, hpz⟩ := exists_gluingPiece h.complexLinear hrc hcf
  have hs := h.isSplicedModel_late
  have hT := isSplicedTerm_switch_right hs 0
  simp only [id_eq, add_zero] at hT
  have h0 : Tendsto (0 : ℝ →ᵇ Completion (PairFields e)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds
  obtain ⟨mz, kz, ψ, R, N⟩ := c
  refine eventually_relSign_append_moved le_rfl
    (.of_forall fun r => h.isLinearMap_switched r) h.isLinearMap_ends.2
    (φ := fun _ j => shift 0 (ψ j)) (R := fun _ u => R (shift (-0) u)) (N := fun _ => N)
    (c := id) hr hr' hf hf' h.late p'
    (P' := Fin mz → ℝ) (Y' := Fin kz → ℝ) ?_ fun w hw y δ hδ ρ => ?_
  · filter_upwards [
      eventually_exists_spliced_pieces le_rfl hs h.rest hF (.of_forall fun _ => h.rest) pz hpz p hp
        hT h0 h0 0 0 one_pos 0,
      eventually_exists_spliced_pieces le_rfl hs h.rest hF (.of_forall fun _ => h.rest) pz hpz p'
        hp' hT h0 h0 0 0 one_pos 0] with r hq hq'
    obtain ⟨q, -⟩ := hq.2
    obtain ⟨q', -⟩ := hq'.2
    exact ⟨q.isFraming (h.switched _), q'.isFraming (h.switched _)⟩
  · filter_upwards [eventually_exists_spliced_pieces le_rfl hs h.rest hF
      (.of_forall fun _ => h.rest) pz hpz p' hp' hT h0 hw 0 y hδ ρ] with r hq
    exact ⟨_, _, h.switched _, hq.2⟩

end FarTopology.InstantonClosed

namespace GaugeAnalysis

variable {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  {bA c fα fα' fβ fβ' : Border (PairPath M) (PairPath M)} {σ : ℤ}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- Signs of glued borders depend on the time between the path and the switch. -/
theorem relSign_gluedBorder_centred (L : ℝ → Pair M → Pair M)
    (x y x' y' : Border (PairPath M) (PairPath M)) (p : ℝ × ℝ) :
    relSign (switchOperator L p) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (gluedBorder x y p) (gluedBorder x' y' p) =
      relSign (switchOperator L (0, p.2 - p.1)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (gluedBorder x y (0, p.2 - p.1))
        (gluedBorder x' y' (0, p.2 - p.1)) := by
  rw [gluedBorder_centred x y p, gluedBorder_centred x' y' p,
    relSign_transport_shift p.1 (switchOperator_shift L p)]

omit [T2Space M] [ConnectedSpace M] in
/-- The relative sign of two framings of a point is a unit and does not see their order. -/
theorem isUnit_relSign_end (hα : IsEndFraming P π α fα) (hα' : IsEndFraming P π α fα') :
    IsUnit (relSign (endOperator P π α) (orientationSections e) (orientationSections e)
        (evalForms M) fα fα') ∧
      relSign (endOperator P π α) (orientationSections e) (orientationSections e) (evalForms M)
          fα' fα =
        relSign (endOperator P π α) (orientationSections e) (orientationSections e) (evalForms M)
          fα fα' := by
  have hlin := isLinearMap_pathOperator (P := P) (π := π) (fun _ => hα.1.1)
    (fun t => Real.smoothTransition (-t)) (orientationSubmodule_le_smoothPaths (e := e))
  rw [← coe_orientationSubmodule]
  exact ⟨isUnit_relSign hlin hα.2.2 hα'.2.2, SingularInstanton.relSign_comm hlin⟩

/-- **Other framings of the ends** multiply the sign with which an auxiliary pair glues by their
relative signs. -/
theorem gluesWithSign_mul_relSign (hα : IsEndFraming P π α fα) (hα' : IsEndFraming P π α fα')
    (hβ : IsEndFraming P π β fβ) (hβ' : IsEndFraming P π β fβ') (hndα : IsNondegenerate P π α)
    (hndβ : IsNondegenerate P π β) (h : IsFlowLine P π α β A) (hp : IsAuxiliaryPair P π bA c A)
    (hσ : GluesWithSign P π bA c fα fβ A σ) :
    GluesWithSign P π bA c fα' fβ' A
      (relSign (endOperator P π α) (orientationSections e) (orientationSections e) (evalForms M)
          fα fα' * σ *
        relSign (endOperator P π β) (orientationSections e) (orientationSections e) (evalForms M)
          fβ fβ') := by
  obtain ⟨hL, hm⟩ := isLocallyFramed_and_hasSwitchModels hα hβ hndα hndβ h
  obtain ⟨hb, hc⟩ := isPathFraming_of_isAuxiliaryPair hp
  obtain ⟨T₀, hσ⟩ := hσ
  obtain ⟨hα1, -⟩ := isUnit_relSign_end hα' hα
  obtain ⟨hβ1, -⟩ := isUnit_relSign_end hβ hβ'
  rw [(isUnit_relSign_end hα' hα).2]
  rw [← coe_orientationSubmodule] at hα1 hβ1
  have ht : Tendsto (fun T : ℝ => -T - T) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_neg_atTop_atBot.atBot_add_atBot (tendsto_neg_atTop_atBot (G := ℝ))
  have ht' : Tendsto (fun T : ℝ => T - -T) atTop atTop := by
    simpa only [sub_neg_eq_add, id_eq] using tendsto_id.atTop_add_atTop (l := atTop) tendsto_id
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((ht.eventually (eventually_relSign_early_end hm hb hα'.2.2 hα.2.2)).and
      (ht'.eventually (eventually_relSign_late_end hm hc hβ.2.2 hβ'.2.2)))
  refine ⟨max T₀ T₁, fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hT₁ T ((le_max_right _ _).trans hT)
  rw [← relSign_gluedBorder_centred _ _ _ _ _ (T, -T)] at h1
  rw [← relSign_gluedBorder_centred _ _ _ _ _ (-T, T)] at h2
  have f0 := SingularInstanton.isFraming_of_relSign_ne_zero
    (h1.trans_ne hα1.ne_zero)
  have f1 := SingularInstanton.isFraming_of_relSign_ne_zero
    (h2.trans_ne hβ1.ne_zero)
  have e0 : switchOperator (fun t => hessian P π (A t)) (T, -T) =
      pathOperator (fun t => hessian P π (A (switchTime T 0 t)))
        fun t => Real.smoothTransition (-switchTime (-T) 0 t) := by
    simp [switchOperator, switchTime]
  have e1 : switchOperator (fun t => hessian P π (A t)) (-T, T) =
      pathOperator (fun t => hessian P π (A (switchTime T 1 t)))
        fun t => Real.smoothTransition (-switchTime (-T) 1 t) := by
    simp only [switchOperator, switchTime]
    congr 1
    · funext t; congr 2; ring
    · funext t; congr 1; ring
  rw [e0] at h1 f0
  rw [e1] at h2 f1
  have hσT := hσ T ((le_max_left _ _).trans hT)
  rw [← coe_orientationSubmodule] at hσT ⊢
  rw [← h1, ← h2]
  simp only [gluedBorder, neg_neg] at f0 f1 ⊢
  exact transportSign_change_ends hσT f0.2.1 f0.1 f1.1 f1.2.1

/-- **Other framings of the ends** multiply the sign of a trajectory by their relative signs. -/
theorem isTrajectorySign_mul_relSign (hα : IsEndFraming P π α fα) (hα' : IsEndFraming P π α fα')
    (hβ : IsEndFraming P π β fβ) (hβ' : IsEndFraming P π β fβ') (hndα : IsNondegenerate P π α)
    (hndβ : IsNondegenerate P π β) (h : IsFlowLine P π α β A)
    (hσ : IsTrajectorySign P π fα fβ A σ) :
    IsTrajectorySign P π fα' fβ' A
      (relSign (endOperator P π α) (orientationSections e) (orientationSections e) (evalForms M)
          fα fα' * σ *
        relSign (endOperator P π β) (orientationSections e) (orientationSections e) (evalForms M)
          fβ fβ') := by
  obtain ⟨hu, ⟨bA, c, hp, hg⟩, huniq⟩ := hσ
  obtain ⟨hu₁, hc₁⟩ := isUnit_relSign_end hα hα'
  obtain ⟨hu₂, hc₂⟩ := isUnit_relSign_end hβ hβ'
  refine ⟨(hu₁.mul hu).mul hu₂,
    ⟨bA, c, hp, gluesWithSign_mul_relSign hα hα' hβ hβ' hndα hndβ h hp hg⟩,
    fun bA' c' hp' τ hτ hg' => ?_⟩
  have k := gluesWithSign_mul_relSign hα' hα hβ' hβ hndα hndβ h hp' hg'
  rw [hc₁, hc₂] at k
  rw [← huniq bA' c' hp' _ ((hu₁.mul hτ).mul hu₂) k,
    show ∀ x y : ℤ, x * (x * τ * y) * y = x * x * τ * (y * y) from fun x y => by ring,
    Int.isUnit_mul_self hu₁, Int.isUnit_mul_self hu₂, one_mul, mul_one]

omit [T2Space M] [ConnectedSpace M] in
/-- A gauge transformation carries the framings of a point to those of its transform. -/
theorem isEndFraming_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (h : IsEndFraming P π α fα) :
    IsEndFraming P π (gaugeTransform e g α) (fα.transport (gaugeConj g) (gaugeConj g⁻¹)) := by
  refine ⟨gaugeTransform_mem_criticalSet P π hg h.1, isIrreducible_gaugeTransform h.2.1 hg, ?_⟩
  rw [← push_gaugeBorderEquiv (e := e) hg]
  exact ((gaugeBorderEquiv e hg).isFraming_push_on
    (Closed.pathOperator_push hg (A := fun _ => α) (fun _ => h.1.1) _) _).2 h.2.2

omit [T2Space M] [ConnectedSpace M] in
/-- A gauge transformation keeps the relative signs of framings. -/
theorem relSign_endOperator_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hα : IsConnection α) (f f' : Border (PairPath M) (PairPath M)) :
    relSign (endOperator P π (gaugeTransform e g α)) (orientationSections e)
        (orientationSections e) (evalForms M) (f.transport (gaugeConj g) (gaugeConj g⁻¹))
        (f'.transport (gaugeConj g) (gaugeConj g⁻¹)) =
      relSign (endOperator P π α) (orientationSections e) (orientationSections e) (evalForms M)
        f f' := by
  rw [← push_gaugeBorderEquiv (e := e) hg, ← push_gaugeBorderEquiv (e := e) hg,
    ← coe_orientationSubmodule]
  exact (gaugeBorderEquiv e hg).relSign_push_on (fun w hw w' hw' => Submodule.sub_mem _ hw hw')
    (Submodule.zero_mem _) (Closed.pathOperator_push hg (A := fun _ => α) (fun _ => hα) _) f f'

/-- **The sign of an orbit depends on the framings of its two ends through their orientations
alone**: other framings of the representatives multiply it by their relative signs. -/
theorem isOrbitSign_mul_relSign (d d' : OrientationData P π)
    (hrep : d'.representative = d.representative) {a b : IrreducibleCriticalClass P π}
    (ha : IsNondegenerate P π (d.rep a)) (hb : IsNondegenerate P π (d.rep b))
    {O : Set (ℝ → Form M)} (h : IsOrbitSign d a b O σ) :
    IsOrbitSign d' a b O
      (relSign (endOperator P π (d.rep a)) (orientationSections e) (orientationSections e)
          (evalForms M) (d.framing a) (d'.framing a) * σ *
        relSign (endOperator P π (d.rep b)) (orientationSections e) (orientationSections e)
          (evalForms M) (d.framing b) (d'.framing b)) := by
  have hr : d'.rep = d.rep := funext fun a => by rw [OrientationData.rep, hrep]; rfl
  have ht : indexOneTrajectories d' a b = indexOneTrajectories d a b := by
    rw [indexOneTrajectories, indexOneTrajectories, hr]
  have hd : ∀ x, IsEndFraming P π (d.rep x) (d'.framing x) := fun x =>
    hr ▸ isEndFraming_framing d' x
  refine ⟨ht ▸ h.1, fun p hp hpO => ?_⟩
  rw [ht] at hp
  have hc : IsConnection (d.rep b) := (hd b).1.1
  rw [← relSign_endOperator_gaugeTransform hp.1 hc]
  exact isTrajectorySign_mul_relSign (isEndFraming_framing d a) (hd a)
    (isEndFraming_gaugeTransform hp.1 (isEndFraming_framing d b))
    (isEndFraming_gaugeTransform hp.1 (hd b)) ha
    (FurtherNotions.InstantonFloer.isNondegenerate_gaugeTransform P π hp.1 hc hb) hp.2.1 (h.2 p hp hpO)

end GaugeAnalysis

end
