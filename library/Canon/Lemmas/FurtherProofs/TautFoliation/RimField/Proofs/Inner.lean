/-
The orbits through the middle disc of a box.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowChart
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Pieces
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Flow

/-!
# The orbits through the middle disc of a box

In each box of a changed flow the orbits through the open middle disc run from the source to the
sink and stay in the open unit ball.  On the surface between the graphs their feet are an open disc,
one of the regions into which the feet of the saddles cut the surface.  The only orbits between
saddles with feet in its closure are those on the rim.

## Main definitions

* `RimField.FlowBoxes.middleFeet`: the feet of the orbits through a part of a middle disc.

## Main results

* `RimField.FlowBoxes.exists_isOpenEmbedding_middleFeet`: the feet are an open disc.
* `RimField.FlowBoxes.norm_eq_one_of_unitBall`: the orbits between saddles in the closure.
-/

noncomputable section

open Set Filter Topology Complex
open Canon
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

section Model

variable {ε M : ℝ} {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ} (hε : 0 < ε)
  (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ)
include hε hγ

/-- An orbit through the open middle disc stays in the open unit ball, and goes down for ever. -/
theorem level_lt_one_of_middle {a : ℝ} (h0 : (γ a).2 = 0) (hn : ‖(γ a).1‖ < 1) (τ : ℝ) :
    level (toPlane (γ τ)) < 1 ∧ (a ≤ τ → (γ τ).2 ≤ 0) ∧ (τ ≤ a → 0 ≤ (γ τ).2) := by
  have hl : level (toPlane (γ a)) < 1 := by
    simp only [level, toPlane, h0, normSq_eq_norm_sq]
    nlinarith [norm_nonneg (γ a).1]
  have hp : ∀ τ, HasDerivAt (fun σ => toPlane (γ σ)) (planeField ε M (toPlane (γ τ))) τ :=
    fun τ => hasDerivAt_plane (hγ τ)
  rcases le_total a τ with h | h
  · obtain ⟨h1, h2⟩ := stay hp hε (fun σ => normSq_nonneg _) (a := a) h0.le hl h
    refine ⟨h2, fun _ => h1, fun h' => ?_⟩
    rw [le_antisymm h' h, h0]
  · obtain ⟨h1, h2⟩ := stay (hasDerivAt_reverse hp) hε (fun σ => normSq_nonneg _) (a := -a)
      (by simp [toPlane, h0]) (by simpa [level, toPlane, h0] using hl) (neg_le_neg h)
    have h3 : 0 ≤ (γ τ).2 := by simpa [toPlane] using h1
    refine ⟨by simpa [level, toPlane] using h2, fun h' => ?_, fun _ => h3⟩
    rw [le_antisymm h h', h0]

/-- In the open unit ball the orbits go down. -/
theorem strictAnti_height (h : ∀ τ, level (toPlane (γ τ)) < 1) : StrictAnti fun τ => (γ τ).2 :=
  strictAnti_of_hasDerivAt_neg (fun τ => hasDerivAt_snd (fun σ => hasDerivAt_plane (hγ σ)) τ)
    fun τ => lift_neg hε (h τ)

/-- An orbit through the open middle disc comes from the source and goes to the sink. -/
theorem tendsto_of_middle (hM : 0 < M) {a : ℝ} (h0 : (γ a).2 = 0) (hn : ‖(γ a).1‖ < 1) :
    Tendsto γ atBot (𝓝 (0, 1)) ∧ Tendsto γ atTop (𝓝 (0, -1)) := by
  have hl := (level_lt_one_of_middle hε hγ h0 hn a).1
  have hp : ∀ τ, HasDerivAt (fun σ => toPlane (γ σ)) (planeField ε M (toPlane (γ τ))) τ :=
    fun τ => hasDerivAt_plane (hγ τ)
  refine ⟨tendsto_axis ?_, tendsto_axis (tendsto_sink hp hε hM (fun τ => normSq_nonneg _)
    (a := a) h0.le hl)⟩
  have h1 := tendsto_sink (hasDerivAt_reverse hp) hε hM (fun σ => normSq_nonneg _) (a := -a)
      (by simp [toPlane, h0]) (by simpa [level, toPlane, h0] using hl)
  have h2 : Continuous fun p : ℝ × ℝ => (p.1, -p.2) := by fun_prop
  have h3 := ((h2.tendsto _).comp h1).comp tendsto_neg_atBot_atTop
  simp only [neg_neg] at h3
  exact h3.congr fun τ => by simp

end Model

namespace FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} (B : FlowBoxes M.carrier N)

/-- The closed unit ball of the `i`-th box. -/
def unitBall (i : Fin N) : Set M.carrier := B.point i '' {p | level (toPlane p) ≤ 1}

variable {B}

theorem mem_box_of_level_le_one {p : ℂ × ℝ} (hp : level (toPlane p) ≤ 1) : p ∈ box B.thickness :=
  B.mem_box_of_level_le (by linarith [B.thickness_pos])

theorem level_middle_lt {w : ℂ} (hw : ‖w‖ < 1) : level (toPlane (w, (0 : ℝ))) < 1 := by
  simp only [level, toPlane, normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

theorem isCompact_unitBall (i : Fin N) : IsCompact (B.unitBall i) := by
  refine IsCompact.image_of_continuousOn ((isCompact_box B.thickness).of_isClosed_subset
    (isClosed_le (contDiff_level.comp contDiff_toPlane).continuous continuous_const)
      fun p hp => mem_box_of_level_le_one hp) fun p hp =>
    (B.continuousAt_point i (mem_box_of_level_le_one hp)).continuousWithinAt

/-- The unit balls of different boxes are disjoint. -/
theorem eq_of_point_mem_unitBall {i j : Fin N} {p : ℂ × ℝ} (hp : p ∈ box B.thickness)
    (h : B.point j p ∈ B.unitBall i) : j = i := by
  obtain ⟨q, hq, h⟩ := h
  by_contra hne
  exact disjoint_left.1 (B.disjoint hne) (B.point_mem_source j hp)
    (h ▸ B.point_mem_source i (mem_box_of_level_le_one hq))

/-- A curve in the closed unit ball that tends to a point does so in the coordinates. -/
theorem tendsto_of_tendsto_point {i : Fin N} {γ : ℝ → ℂ × ℝ} (hγ : ∀ τ, level (toPlane (γ τ)) ≤ 1)
    {p : ℂ × ℝ} (hp : p ∈ box B.thickness) {l : Filter ℝ}
    (h : Tendsto (fun τ => B.point i (γ τ)) l (𝓝 (B.point i p))) : Tendsto γ l (𝓝 p) := by
  have h1 := ((B.continuousOn_coord i).continuousAt ((B.chart i).open_source.mem_nhds
    (B.point_mem_source i hp))).tendsto.comp h
  rw [B.coord_point i hp] at h1
  exact h1.congr fun τ => B.coord_point i (mem_box_of_level_le_one (hγ τ))

/-- In a chart the orbits of the changed flow are those of the model. -/
theorem hasDerivAt_coord {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) (i : Fin N)
    {x : M.carrier} {t : ℝ} (ht : ψ t x ∈ (B.chart i).source) :
    HasDerivAt (fun s => B.coord i (ψ s x))
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (B.coord i (ψ t x))) t := by
  have h1 := (toModel B.radius B.halfHeight).hasFDerivAt.comp_hasDerivAt t
    (Canon.Sutured.hasDerivAt_chart_orbit hψ (B.chart_mem i) ht)
  have h2 := congrArg (toModel B.radius B.halfHeight) (B.differential_newField i ht)
  rw [toModel_ofModel B.radius_pos.ne' B.halfHeight_pos.ne'] at h2
  exact h1.congr_deriv h2

/-- An orbit through the open middle disc is one of the model. -/
theorem exists_orbit_of_middle {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField)
    (i : Fin N) {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) : ∃ γ : ℝ → ℂ × ℝ,
      (∀ τ, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ) ∧
        γ t = (w, 0) ∧ ∀ τ, ψ (τ - t) (B.point i (w, 0)) = B.point i (γ τ) := by
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  set γ : ℝ → ℂ × ℝ := fun τ => Θ (τ - t) (w, 0) with hγdef
  have hγ : ∀ τ, HasDerivAt γ
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ := fun τ =>
    (hΘ (τ - t) (w, 0)).comp_sub_const τ t
  have hγt : γ t = (w, 0) := by rw [hγdef]; simp [hΘ0]
  have hl := level_lt_one_of_middle B.thickness_pos hγ (a := t) (by rw [hγt]) (by rwa [hγt])
  have hb : ∀ τ, γ τ ∈ box B.thickness := fun τ => mem_box_of_level_le_one (hl τ).1.le
  refine ⟨γ, hγ, hγt, fun τ => ?_⟩
  rcases le_total t τ with ht | ht
  · rw [← hγt]
    exact B.flow_point hψ i hγ ht fun σ _ => hb σ
  · rw [← hγt, ← B.flow_point hψ i hγ ht fun σ _ => hb σ, ← neg_sub, hψ.neg_apply]

/-- An orbit through the open middle disc comes from the source and goes to the sink of the box. -/
theorem tendsto_point_of_middle {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField)
    (i : Fin N) {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (fun t => ψ t (B.point i (w, 0))) atBot (𝓝 (B.point i (0, 1))) ∧
      Tendsto (fun t => ψ t (B.point i (w, 0))) atTop (𝓝 (B.point i (0, -1))) := by
  obtain ⟨γ, hγ, hγ0, h⟩ := exists_orbit_of_middle hψ i hw 0
  obtain ⟨h1, h2⟩ := tendsto_of_middle B.thickness_pos hγ B.speed_pos (a := 0) (by rw [hγ0])
    (by rwa [hγ0])
  simp only [sub_zero] at h
  simp only [h]
  exact ⟨(B.continuousAt_point i (B.mem_box_axis (by norm_num))).tendsto.comp h1,
    (B.continuousAt_point i (B.mem_box_axis (by norm_num))).tendsto.comp h2⟩

/-- The open middle disc is off the graphs. -/
theorem notMem_graphs_of_middle (h : B.Settles) (h' : B.reverse.Settles) (i : Fin N) {w : ℂ}
    (hw : ‖w‖ < 1) : B.point i (w, 0) ∉ (toLinearZeroFlow h h').lowGraph ∪
      (toLinearZeroFlow h h').highGraph := by
  obtain ⟨h1, h2⟩ := tendsto_point_of_middle (toLinearZeroFlow h h').isFlow i hw
  have h3 : B.point i (0, 1) ∈ (toLinearZeroFlow h h').zeros 0 :=
    (B.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩
  have h4 : B.point i (0, -1) ∈ (toLinearZeroFlow h h').zeros 3 :=
    (B.finite_zerosOf 3).mem_toFinset.2 ⟨i, rfl⟩
  rintro ((h5 | ⟨q, hq, h5⟩) | (h5 | ⟨q, hq, h5⟩))
  · refine LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by norm_num) h5 ?_
    exact tendsto_nhds_unique h2 (LinearZeroFlow.tendsto_atTop_self h5) ▸ h4
  · exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl (show 2 ≤ 3 by norm_num) hq
      (tendsto_nhds_unique h2 h5 ▸ h4)
  · refine LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by norm_num) h3 ?_
    exact tendsto_nhds_unique h1 (LinearZeroFlow.tendsto_atBot_self h5) ▸ h5
  · exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one le_rfl h3
      (tendsto_nhds_unique h1 h5 ▸ hq)

section Feet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} {C : X × ℝ → M.carrier}

variable (B C) in
/-- The feet of the orbits through the part `V` of the middle disc of the `i`-th box. -/
def middleFeet (i : Fin N) (V : Set ℂ) : Set X :=
  {z | ∃ t, ∃ w ∈ V, C (z, t) = B.point i (w, 0)}

variable [TopologicalSpace X] [ChartedSpace E X] {h : B.Settles} {h' : B.reverse.Settles}
  (hC : IsFlowCollar E (toLinearZeroFlow h h') C)
include hC

/-- An orbit through the open middle disc, over its foot. -/
theorem exists_line_of_middle {i : Fin N} {z : X} {t : ℝ} {w : ℂ} (hw : ‖w‖ < 1)
    (hz : C (z, t) = B.point i (w, 0)) : ∃ γ : ℝ → ℂ × ℝ,
      (∀ τ, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ) ∧
        γ t = (w, 0) ∧ ∀ τ, C (z, τ) = B.point i (γ τ) := by
  obtain ⟨γ, hγ, hγt, h1⟩ := exists_orbit_of_middle (toLinearZeroFlow h h').isFlow i hw t
  refine ⟨γ, hγ, hγt, fun τ => ?_⟩
  rw [← h1, ← hz]
  exact ((hC.flow_collar z t (τ - t)).trans (by rw [sub_add_cancel])).symm

/-- An orbit through the open middle disc comes from the source and goes to the sink of the box. -/
theorem mem_comingFrom_of_middle {i : Fin N} {z : X} (hz : z ∈ B.middleFeet C i (Metric.ball 0 1)) :
    z ∈ comingFrom C (B.point i (0, 1)) ∧ z ∈ goingTo C (B.point i (0, -1)) := by
  obtain ⟨t, w, hw, hz⟩ := hz
  have h1 := tendsto_point_of_middle (toLinearZeroFlow h h').isFlow i (mem_ball_zero_iff.1 hw)
  rw [← hz] at h1
  exact h1.imp hC.tendsto_atBot_iff.1 hC.tendsto_atTop_iff.1

/-- The feet of the orbits through an open part of the open middle disc are an open set. -/
theorem isOpen_middleFeet (i : Fin N) {V : Set ℂ} (hV : IsOpen V) (hV1 : V ⊆ Metric.ball 0 1) :
    IsOpen (B.middleFeet C i V) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨t, w, hw, hz⟩ := hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hV1 hw)
  obtain ⟨γ, hγ, hγt, hCγ⟩ := exists_line_of_middle hC hw1 hz
  have hl := fun τ => (level_lt_one_of_middle B.thickness_pos hγ (a := t) (by rw [hγt])
    (by rwa [hγt]) τ).1
  have hanti := strictAnti_height B.thickness_pos hγ hl
  -- the points of the chart over `V`
  set O : Set M.carrier := (B.chart i).source ∩ B.coord i ⁻¹' (Prod.fst ⁻¹' V)
  have hO : IsOpen O := (B.continuousOn_coord i).isOpen_inter_preimage (B.chart i).open_source
    (hV.preimage continuous_fst)
  have hcoord : ∀ τ, B.coord i (C (z, τ)) = γ τ := fun τ => by
    rw [hCγ, B.coord_point i (mem_box_of_level_le_one (hl τ).le)]
  have hsrc : ∀ τ, C (z, τ) ∈ (B.chart i).source := fun τ => by
    rw [hCγ]
    exact B.point_mem_source i (mem_box_of_level_le_one (hl τ).le)
  have hCz : Continuous fun τ => C (z, τ) := hC.continuous.comp (by fun_prop)
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ τ ∈ Icc (t - δ) (t + δ), C (z, τ) ∈ O := by
    have h1 : (fun τ => C (z, τ)) ⁻¹' O ∈ 𝓝 t := hCz.continuousAt.preimage_mem_nhds
      (hO.mem_nhds ⟨hsrc t, by rw [mem_preimage, mem_preimage, hcoord, hγt]; exact hw⟩)
    obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨δ, hδ, fun τ hτ => h2 (Real.closedBall_eq_Icc ▸ hτ)⟩
  have hnear : ∀ᶠ z' in 𝓝 z, ∀ τ ∈ Icc (t - δ) (t + δ), C (z', τ) ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ =>
      hC.continuous.continuousAt.eventually (hO.mem_nhds (hδO τ hτ))
  have hheight : ∀ τ, ContinuousAt (fun z' => (B.coord i (C (z', τ))).2) z := fun τ =>
    continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun z' => C (z', τ))
      ((B.continuousOn_coord i).continuousAt ((B.chart i).open_source.mem_nhds (hsrc τ)))
        (hC.continuous.comp (by fun_prop : Continuous fun z' : X => (z', τ))).continuousAt)
  have hγt2 : (γ t).2 = 0 := by rw [hγt]
  have hpos : 0 < (B.coord i (C (z, t - δ))).2 := by
    rw [hcoord, ← hγt2]
    exact hanti (by linarith)
  have hneg : (B.coord i (C (z, t + δ))).2 < 0 := by
    rw [hcoord, ← hγt2]
    exact hanti (by linarith)
  filter_upwards [hnear, (hheight _).eventually (lt_mem_nhds hpos),
    (hheight _).eventually (gt_mem_nhds hneg)] with z' h1 h2 h3
  have hc : ContinuousOn (fun τ => (B.coord i (C (z', τ))).2) (Icc (t - δ) (t + δ)) :=
    continuous_snd.comp_continuousOn (ContinuousOn.comp (g := B.coord i)
      (f := fun τ => C (z', τ)) (B.continuousOn_coord i)
      (hC.continuous.comp (by fun_prop : Continuous fun τ : ℝ => (z', τ))).continuousOn
        fun τ hτ => (h1 τ hτ).1)
  obtain ⟨τ, hτ, h4⟩ := intermediate_value_Icc' (by linarith) hc ⟨h3.le, h2.le⟩
  refine ⟨τ, (B.coord i (C (z', τ))).1, (h1 τ hτ).2, ?_⟩
  rw [← B.point_coord i (h1 τ hτ).1]
  exact congrArg (B.point i) (Prod.ext (by rw [B.point_coord i (h1 τ hτ).1]) h4)

/-- **The feet of the open middle disc** are an open disc. -/
theorem exists_isOpenEmbedding_middleFeet (i : Fin N) : ∃ F : Metric.ball (0 : ℂ) 1 → X,
    IsOpenEmbedding F ∧ range F = B.middleFeet C i (Metric.ball 0 1) ∧
      ∀ w : Metric.ball (0 : ℂ) 1, ∃ t, C (F w, t) = B.point i (w, 0) := by
  have h1 : ∀ w : Metric.ball (0 : ℂ) 1, B.point i (w, 0) ∈ range C := fun w => by
    rw [hC.range_eq]
    exact notMem_graphs_of_middle h h' i (mem_ball_zero_iff.1 w.2)
  have hX : Nonempty X := ⟨(h1 ⟨0, by simp⟩).choose.1⟩
  set F : Metric.ball (0 : ℂ) 1 → X := fun w => (coords C (B.point i (w, 0))).1
  have hF : ∀ w : Metric.ball (0 : ℂ) 1, ∃ t, C (F w, t) = B.point i (w, 0) := fun w =>
    ⟨(coords C (B.point i (w, 0))).2, IsFlowCollar.collar_coords (h1 w)⟩
  have himage : ∀ V : Set (Metric.ball (0 : ℂ) 1),
      F '' V = B.middleFeet C i (Subtype.val '' V) := fun V => by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := hF w
      exact ⟨t, w, ⟨w, hw, rfl⟩, ht⟩
    · rintro ⟨t, _, ⟨w, hw, rfl⟩, ht⟩
      obtain ⟨t', ht'⟩ := hF w
      exact ⟨w, hw, congrArg Prod.fst (hC.injective (ht'.trans ht.symm))⟩
  refine ⟨F, .of_continuous_injective_isOpenMap ?_ (fun w w' hww => ?_) fun V hV => ?_, ?_, hF⟩
  · refine continuous_iff_continuousAt.2 fun w => continuous_fst.continuousAt.comp
      (ContinuousAt.comp (f := fun w : Metric.ball (0 : ℂ) 1 => B.point i (w, 0))
        (hC.contMDiffAt_coords (h1 w)).continuousAt (ContinuousAt.comp
          (f := fun w : Metric.ball (0 : ℂ) 1 => ((w : ℂ), (0 : ℝ))) (B.continuousAt_point i ?_)
            (by fun_prop)))
    exact mem_box_of_level_le_one (level_middle_lt (mem_ball_zero_iff.1 w.2)).le
  · obtain ⟨t, ht⟩ := hF w
    obtain ⟨t', ht'⟩ := hF w'
    have hw := mem_ball_zero_iff.1 w.2
    have hw' := mem_ball_zero_iff.1 w'.2
    obtain ⟨γ, hγ, hγt, hCγ⟩ := exists_line_of_middle hC hw ht
    have hl := fun τ => (level_lt_one_of_middle B.thickness_pos hγ (a := t) (by rw [hγt])
      (by rwa [hγt]) τ).1
    have h2 : γ t' = ((w' : ℂ), 0) := by
      rw [← hww, hCγ] at ht'
      rw [← B.coord_point i (mem_box_of_level_le_one (hl t').le), ht',
        B.coord_point i (mem_box_of_level_le_one (level_middle_lt hw').le)]
    have h3 : t = t' := (strictAnti_height B.thickness_pos hγ hl).injective (by
      simp only [hγt, h2])
    rw [← h3, hγt] at h2
    exact Subtype.ext (congrArg Prod.fst h2)
  · rw [himage]
    refine isOpen_middleFeet hC i (Metric.isOpen_ball.isOpenMap_subtype_val V hV) ?_
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  · rw [← image_univ, himage, image_univ, Subtype.range_coe]

/-- The orbits with feet near those of the middle disc stay in the closed unit ball. -/
theorem mem_unitBall_of_mem_closure {i : Fin N} {z : X}
    (hz : z ∈ closure (B.middleFeet C i (Metric.ball 0 1))) (t : ℝ) : C (z, t) ∈ B.unitBall i := by
  refine closure_minimal (t := (fun z => C (z, t)) ⁻¹' B.unitBall i) (fun z hz => ?_)
    ((isCompact_unitBall i).isClosed.preimage (hC.continuous.comp (by fun_prop))) hz
  obtain ⟨s, w, hw, hz⟩ := hz
  rw [mem_ball_zero_iff] at hw
  obtain ⟨γ, hγ, hγs, hCγ⟩ := exists_line_of_middle hC hw hz
  exact ⟨γ t, (level_lt_one_of_middle B.thickness_pos hγ (a := s) (by rw [hγs])
    (by rwa [hγs]) t).1.le, (hCγ t).symm⟩

/-- The orbits that stay in the closed unit ball of a box are orbits of the model. -/
theorem exists_line_of_unitBall {i : Fin N} {z : X} (hz : ∀ t, C (z, t) ∈ B.unitBall i) :
    ∃ γ : ℝ → ℂ × ℝ,
      (∀ τ, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ) ∧
        (∀ τ, level (toPlane (γ τ)) ≤ 1) ∧ ∀ τ, C (z, τ) = B.point i (γ τ) := by
  choose γ hγl hγ using hz
  have h1 : ∀ τ, γ τ = B.coord i ((toLinearZeroFlow h h').flow τ (C (z, 0))) := fun τ => by
    rw [hC.flow_eq, ← hγ τ, B.coord_point i (mem_box_of_level_le_one (hγl τ))]
  refine ⟨γ, fun τ => ?_, hγl, fun τ => (hγ τ).symm⟩
  have h2 := hasDerivAt_coord (toLinearZeroFlow h h').isFlow i (x := C (z, 0)) (t := τ) (by
    rw [hC.flow_eq, ← hγ τ]
    exact B.point_mem_source i (mem_box_of_level_le_one (hγl τ)))
  simp only [← h1] at h2
  exact h2

/-- An orbit that stays in the closed unit ball of a box and comes from a source and goes to a sink
crosses the open middle disc. -/
theorem mem_middleFeet_of_unitBall {i : Fin N} {z : X} (hz : ∀ t, C (z, t) ∈ B.unitBall i)
    (hl : z ∉ lowerFeet (toLinearZeroFlow h h') C) (hu : z ∉ upperFeet (toLinearZeroFlow h h') C) :
    z ∈ B.middleFeet C i (Metric.ball 0 1) := by
  obtain ⟨γ, hγ, hγl, hCγ⟩ := exists_line_of_unitBall hC hz
  have hbot : Tendsto γ atBot (𝓝 (0, 1)) := by
    obtain ⟨p, hp | hp, h1⟩ := hC.exists_mem_comingFrom z
    · obtain ⟨j, rfl⟩ := (B.finite_zerosOf 0).mem_toFinset.1 hp
      obtain rfl := eq_of_point_mem_unitBall (B.mem_box_axis (by norm_num))
        ((isCompact_unitBall i).isClosed.mem_of_tendsto h1 (.of_forall hz))
      exact tendsto_of_tendsto_point hγl (B.mem_box_axis (by norm_num)) (h1.congr hCγ)
    · exact absurd ⟨p, hp, h1⟩ hl
  have htop : Tendsto γ atTop (𝓝 (0, -1)) := by
    obtain ⟨p, hp | hp, h1⟩ := LinearZeroFlow.exists_tendsto_atTop_of_notMem_lowGraph
      (hC.mem_range_iff.1 (mem_range_self (z, 0))).1
    · obtain ⟨j, rfl⟩ := (B.finite_zerosOf 3).mem_toFinset.1 hp
      have h1 := hC.tendsto_atTop_iff.1 h1
      obtain rfl := eq_of_point_mem_unitBall (B.mem_box_axis (by norm_num))
        ((isCompact_unitBall i).isClosed.mem_of_tendsto h1 (.of_forall hz))
      exact tendsto_of_tendsto_point hγl (B.mem_box_axis (by norm_num)) (h1.congr hCγ)
    · exact absurd ⟨p, hp, hC.tendsto_atTop_iff.1 h1⟩ hu
  have hc : Continuous fun τ => (γ τ).2 :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt)
  have hbot2 : Tendsto (fun τ => (γ τ).2) atBot (𝓝 1) := (continuous_snd.tendsto _).comp hbot
  have htop2 : Tendsto (fun τ => (γ τ).2) atTop (𝓝 (-1)) := (continuous_snd.tendsto _).comp htop
  obtain ⟨t, ht : (γ t).2 = 0⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) hc
    ((htop2.eventually (gt_mem_nhds (by norm_num))).exists.imp fun _ => le_of_lt)
    ((hbot2.eventually (lt_mem_nhds (by norm_num))).exists.imp fun _ => le_of_lt)
  have h1 : normSq (γ t).1 + (γ t).2 ^ 2 ≤ 1 := hγl t
  rw [ht, normSq_eq_norm_sq] at h1
  refine ⟨t, (γ t).1, mem_ball_zero_iff.2 (lt_of_le_of_ne (by nlinarith [norm_nonneg (γ t).1])
    fun h2 => ?_), (hCγ t).trans (congrArg _ (Prod.ext rfl ht))⟩
  -- on the rim squared radius and height stand still
  have h3 : toPlane (γ t) = (1, 0) := Prod.ext (by simp [toPlane, normSq_eq_norm_sq, h2]) ht
  have h4 := eq_of_field_eq_zero (fun τ => hasDerivAt_plane (hγ τ)) (a := t) (by
    rw [h3]
    simp [planeField, level, lift_eq B.thickness_pos (show (1 : ℝ) ≤ 1 + B.thickness by
      linarith [B.thickness_pos])])
  have h5 : ∀ τ, (γ τ).2 = 0 := fun τ => (congrArg Prod.snd (h4 τ)).trans ht
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr fun τ => (h5 τ).symm) hbot2)

/-- An orbit between saddles that stays in the closed unit ball of a box runs on the rim. -/
theorem norm_eq_one_of_unitBall {i : Fin N} {z : X} (hz : ∀ t, C (z, t) ∈ B.unitBall i)
    (hl : z ∈ lowerFeet (toLinearZeroFlow h h') C) (hu : z ∈ upperFeet (toLinearZeroFlow h h') C)
    (t : ℝ) : ∃ w : ℂ, ‖w‖ = 1 ∧ C (z, t) = B.point i (w, 0) := by
  obtain ⟨γ, hγ, hγl, hCγ⟩ := exists_line_of_unitBall hC hz
  have hrim : ∀ {l : Filter ℝ} [l.NeBot] {p : M.carrier} {σ : ℝ},
      p ∈ ⋃ j, (fun w => B.point j (w, 0)) '' rimZeros (B.turning j) σ →
      Tendsto (fun t => C (z, t)) l (𝓝 p) → Tendsto (fun τ => (γ τ).2) l (𝓝 0) := by
    intro l _ p σ hp h1
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hp
    obtain rfl := eq_of_point_mem_unitBall (B.mem_box_rim hw.1)
      ((isCompact_unitBall i).isClosed.mem_of_tendsto h1 (.of_forall hz))
    exact (continuous_snd.tendsto _).comp
      (tendsto_of_tendsto_point hγl (B.mem_box_rim hw.1) (h1.congr hCγ))
  obtain ⟨p, hp, h1⟩ := hl
  obtain ⟨q, hq, h2⟩ := hu
  have hbot := hrim ((B.finite_zerosOf 1).mem_toFinset.1 hp) h1
  have htop := hrim ((B.finite_zerosOf 2).mem_toFinset.1 hq) h2
  have hd := hasDerivAt_snd fun τ => hasDerivAt_plane (hγ τ)
  have hlift : ∀ {u : ℝ}, u ≤ 1 → lift B.thickness (2 / B.halfHeight) u ≤ 0 := fun {u} hu => by
    rw [lift_eq B.thickness_pos (by linarith [B.thickness_pos])]
    linarith
  have hanti : Antitone fun τ => (γ τ).2 :=
    antitone_of_hasDerivAt_nonpos hd fun τ => hlift (hγl τ)
  have h3 : ∀ τ, (γ τ).2 = 0 := fun τ =>
    le_antisymm (hanti.ge_of_tendsto hbot τ) (hanti.le_of_tendsto htop τ)
  have h4 := (hd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall h3))
  have h5 : level (toPlane (γ t)) = 1 := (hγl t).antisymm (not_lt.1 fun h5 =>
    (lift_neg B.thickness_pos h5).ne h4)
  have h6 : normSq (γ t).1 + (γ t).2 ^ 2 = 1 := h5
  rw [h3, normSq_eq_norm_sq] at h6
  refine ⟨(γ t).1, ?_, (hCγ t).trans (congrArg _ (Prod.ext rfl (h3 t)))⟩
  nlinarith [norm_nonneg (γ t).1]

/-- Orbits through the open middle disc are between no saddles. -/
theorem middleFeet_subset (i : Fin N) : B.middleFeet C i (Metric.ball 0 1) ⊆
    (lowerFeet (toLinearZeroFlow h h') C ∪ upperFeet (toLinearZeroFlow h h') C)ᶜ := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_comingFrom_of_middle hC hz
  rintro (⟨q, hq, h3⟩ | ⟨q, hq, h3⟩)
  · exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq
      (eq_of_mem_comingFrom h1 h3 ▸ (B.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩)
  · refine LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one (H := (toLinearZeroFlow h h').reverse)
      (p := q) ?_ ?_
    · rwa [(toLinearZeroFlow h h').reverse_zeros (by omega)]
    · rw [(toLinearZeroFlow h h').reverse_zeros (by omega)]
      exact tendsto_nhds_unique h2 h3 ▸ (B.finite_zerosOf 3).mem_toFinset.2 ⟨i, rfl⟩

end Feet

end FlowBoxes

end FurtherProofs.TautFoliation.RimField
