/-
The orbits of a flow changed near discs converge.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insert

/-!
# The orbits of the changed flow

Between the boxes an orbit of the changed flow is one of the old flow.  When it comes into a box
within the threshold disc it tends to a zero; otherwise it passes beside the rim of the disc, turned
within an arc.  If it cannot pass for ever, it converges.

## Main definitions

* `RimField.FlowBoxes.core`: where the field is changed;
* `RimField.FlowBoxes.Enters`: an orbit of the old flow comes to the bottom of a box;
* `RimField.FlowBoxes.Passes`: the next point at the top of a box that an orbit passes;
* `RimField.FlowBoxes.newZeros`: the zeros of the changed field.

## Main results

* `RimField.FlowBoxes.exists_tendsto`: if no orbit passes for ever, every orbit tends to a zero.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (B : FlowBoxes M N)

/-- The open set where the field is changed. -/
def core : Set M := ⋃ i, {x ∈ (B.chart i).source |
  level (toPlane (B.coord i x)) < 1 + 2 * B.thickness}

/-- The orbit of `x` comes to the point `p` at the bottom of the `i`-th box, without meeting the
part where the field is changed. -/
def Enters (x : M) (i : Fin N) (p : ℂ × ℝ) : Prop :=
  p.2 = -2 ∧ normSq p.1 ≤ 1 + 2 * B.thickness ∧ ∃ s, 0 ≤ s ∧ B.flow s x = B.point i p ∧
    ∀ σ ∈ Icc 0 s, B.flow σ x ∉ B.core

/-- The orbit of `x` comes to a box beside its disc, and `y` is a point at the top of the box at the
same radius and over the same arc. -/
def Passes (x y : M) : Prop :=
  ∃ i p q, B.Enters x i p ∧ B.radius < ‖p.1‖ ∧ q.2 = 2 ∧ ‖q.1‖ = ‖p.1‖ ∧
    q.1 / (‖q.1‖ : ℂ) ∈ arc (B.turning i) (p.1 / (‖p.1‖ : ℂ)) ∧ y = B.point i q

/-- The points outside the boxes or on the top of one. -/
def outer : Set M := B.boxesᶜ ∪ ⋃ i, B.point i '' {p | p.2 = 2 ∧ normSq p.1 ≤ 1 + 2 * B.thickness}

/-- The zeros of the changed field. -/
def newZeros : Set M := ⋃ i, B.point i '' zeros (B.turning i)

theorem point_mem_source (i : Fin N) {p : ℂ × ℝ} (hp : p ∈ box B.thickness) :
    B.point i p ∈ (B.chart i).source :=
  (B.chart i).map_target (B.subset_target i ⟨p, hp, rfl⟩)

theorem coord_point (i : Fin N) {p : ℂ × ℝ} (hp : p ∈ box B.thickness) :
    B.coord i (B.point i p) = p := by
  rw [coord, point, (B.chart i).right_inv (B.subset_target i ⟨p, hp, rfl⟩),
    toModel_ofModel B.radius_pos.ne' B.halfHeight_pos.ne']

theorem point_coord (i : Fin N) {x : M} (hx : x ∈ (B.chart i).source) :
    B.point i (B.coord i x) = x := by
  rw [coord, point, ofModel_toModel B.radius_pos.ne' B.halfHeight_pos.ne', (B.chart i).left_inv hx]

theorem continuousOn_coord (i : Fin N) : ContinuousOn (B.coord i) (B.chart i).source :=
  (toModel B.radius B.halfHeight).continuous.comp_continuousOn (B.chart i).continuousOn

/-- A point of the `i`-th box is in the core when its level is small. -/
theorem point_mem_core_iff (i : Fin N) {p : ℂ × ℝ} (hp : p ∈ box B.thickness) :
    B.point i p ∈ B.core ↔ level (toPlane p) < 1 + 2 * B.thickness := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, B.point_mem_source i hp, by
    rwa [B.coord_point i hp]⟩⟩
  obtain ⟨j, hj, hl⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint hne) hj (B.point_mem_source i hp)
  rwa [B.coord_point j hp] at hl

/-- Off the core the field is unchanged. -/
theorem newField_eq_of_notMem_core {x : M} (hx : x ∉ B.core) : B.newField x = B.field x := by
  by_cases h : ∃ i, x ∈ (B.chart i).source
  · obtain ⟨i, hi⟩ := h
    have h1 := B.differential_newField i hi
    rw [spaceField_eq B.thickness_pos (not_lt.1 fun h => hx (mem_iUnion.2 ⟨i, hi, h⟩)),
      B.ofModel_vertical, ← B.vertical i x hi] at h1
    have h2 := congrArg (differential (𝓡 3) (𝓡 3) (B.chart i).symm (B.chart i x)) h1
    rwa [mfderiv_symm_differential (B.chart_mem i) hi,
      mfderiv_symm_differential (B.chart_mem i) hi] at h2
  · push Not at h
    exact B.newField_eq fun h' => by
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 h'
      exact h i ((B.chart i).map_target (B.subset_target i hy))

/-- A point of the model at low level lies in the box. -/
theorem mem_box_of_level_le {p : ℂ × ℝ} (h : level (toPlane p) ≤ 1 + 2 * B.thickness) :
    p ∈ box B.thickness := by
  have h1 : normSq p.1 + p.2 ^ 2 ≤ 1 + 2 * B.thickness := h
  have h2 : p.2 ^ 2 ≤ 2 ^ 2 := by nlinarith [normSq_nonneg p.1, B.thickness_le_one]
  exact ⟨by nlinarith [sq_nonneg p.2], abs_le.1 (abs_le_of_sq_le_sq h2 (by norm_num))⟩

variable [T2Space M]

/-- The core does not come near the points outside the boxes and those at height `± 2`. -/
theorem eventually_notMem_core {x : M} (hx : x ∈ B.boxesᶜ ∪ ⋃ i, B.point i ''
    {p | (p.2 = 2 ∨ p.2 = -2) ∧ normSq p.1 ≤ 1 + 2 * B.thickness}) :
    ∀ᶠ y in 𝓝 x, y ∉ B.core := by
  set K : Set M := ⋃ i, B.point i '' {p | level (toPlane p) ≤ 1 + 2 * B.thickness}
  have hK : IsClosed K := by
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    have hc : IsCompact {p : ℂ × ℝ | level (toPlane p) ≤ 1 + 2 * B.thickness} :=
      (isCompact_box B.thickness).of_isClosed_subset
        (isClosed_le (contDiff_level.comp contDiff_toPlane).continuous continuous_const)
        fun p hp => B.mem_box_of_level_le hp
    refine hc.image_of_continuousOn ((B.chart i).continuousOn_symm.comp
      (ofModel B.radius B.halfHeight).continuous.continuousOn fun p hp =>
        B.subset_target i ⟨p, B.mem_box_of_level_le hp, rfl⟩)
  have hxK : x ∉ K := fun h => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    have hpb := B.mem_box_of_level_le hp
    rcases hx with hx | hx
    · exact hx (mem_iUnion.2 ⟨i, _, ⟨p, hpb, rfl⟩, rfl⟩)
    · obtain ⟨j, q, ⟨hq, hqn⟩, hqp⟩ := mem_iUnion.1 hx
      have hqb : q ∈ box B.thickness := ⟨hqn, by rcases hq with h | h <;> rw [h] <;> norm_num⟩
      obtain rfl : j = i := by
        by_contra hne
        refine disjoint_left.1 (B.disjoint hne) (B.point_mem_source j hqb) ?_
        rw [hqp]
        exact B.point_mem_source i hpb
      have h1 : q = p := by rw [← B.coord_point j hqb, hqp, B.coord_point j hpb]
      have h2 : normSq p.1 + p.2 ^ 2 ≤ 1 + 2 * B.thickness := hp
      have h3 : p.2 ^ 2 = 4 := by rcases hq with h | h <;> rw [← h1, h] <;> norm_num
      linarith [normSq_nonneg p.1, B.thickness_le_one]
  filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy hyc
  obtain ⟨i, hi, hl⟩ := mem_iUnion.1 hyc
  exact hy (mem_iUnion.2 ⟨i, B.coord i y, hl.le, B.point_coord i hi⟩)

/-- An orbit of the old flow off the core is an orbit of the changed flow. -/
theorem flow_eq {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) {x : M} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ σ ∈ Icc 0 s, B.flow σ x ∉ B.core) (hx : ∀ᶠ y in 𝓝 x, y ∉ B.core)
    (hx' : ∀ᶠ y in 𝓝 (B.flow s x), y ∉ B.core) : ψ s x = B.flow s x := by
  have hc : Continuous fun t => B.flow t x :=
    B.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), B.flow t x ∉ B.core :=
    (hc.tendsto 0).eventually (by simpa only [B.isFlow.map_zero] using hx)
  have h1 : ∀ᶠ t in 𝓝 s, B.flow t x ∉ B.core := (hc.tendsto s).eventually hx'
  obtain ⟨η, hη, h0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨η', hη', h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine B.isFlow.eqOn_of_forall_eq hψ B.contMDiff_newField (a := -η) (b := s + η')
    ⟨by linarith, by linarith⟩ (fun t ht => B.newField_eq_of_notMem_core ?_)
    ⟨by linarith, by linarith⟩
  rcases lt_or_ge t 0 with h2 | h2
  · exact h0 (by rw [Real.dist_eq, sub_zero, abs_of_neg h2]; linarith [ht.1])
  · rcases le_or_gt t s with h3 | h3
    · exact h t ⟨h2, h3⟩
    · exact h1 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2])

omit [T2Space M] in
/-- The map to a point of the box is continuous. -/
theorem continuousAt_point (i : Fin N) {p : ℂ × ℝ} (hp : p ∈ box B.thickness) :
    ContinuousAt (B.point i) p :=
  ContinuousAt.comp (f := ofModel B.radius B.halfHeight)
    ((B.chart i).continuousAt_symm (B.subset_target i ⟨p, hp, rfl⟩))
    (ofModel B.radius B.halfHeight).continuous.continuousAt

/-- A point of a box whose orbit in the model converges has a convergent orbit. -/
theorem tendsto_point {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) (i : Fin N) {γ : ℝ → ℂ × ℝ}
    (hγ : ∀ τ, HasDerivAt γ
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ)
    (h0 : γ 0 ∈ box B.thickness) {z : ℂ × ℝ} (hz : Tendsto γ atTop (𝓝 z)) :
    Tendsto (fun t => ψ t (B.point i (γ 0))) atTop (𝓝 (B.point i z)) := by
  have hb : ∀ τ, 0 ≤ τ → γ τ ∈ box B.thickness := fun τ hτ =>
    mem_box_of_tendsto B.thickness_pos B.thickness_le_one B.speed_pos (B.isTurning i).contDiff hγ
      hz h0 hτ
  have hzb : z ∈ box B.thickness := (isCompact_box B.thickness).isClosed.mem_of_tendsto hz
    ((eventually_ge_atTop 0).mono hb)
  refine ((B.continuousAt_point i hzb).tendsto.comp hz).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with τ hτ
  have h1 := B.flow_point hψ i hγ hτ fun σ hσ => hb σ hσ.1
  rw [sub_zero] at h1
  exact h1.symm

omit [T2Space M] in
/-- The orbit of a point converges if it does from a later time on. -/
theorem tendsto_of_flow {ψ : ℝ → M → M} {Y : M → Space} (hψ : IsFlowOf ψ Y) {x q : M} {s : ℝ}
    (h : Tendsto (fun t => ψ t (ψ s x)) atTop (𝓝 q)) : Tendsto (fun t => ψ t x) atTop (𝓝 q) := by
  refine (h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr fun t => ?_
  rw [Function.comp_apply, ← hψ.map_add]
  simp

/-- **Every orbit of the changed flow tends to a zero** if every orbit of the old flow comes to a
box and no orbit passes for ever. -/
theorem exists_tendsto {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField)
    (hE : ∀ x ∈ B.outer, ∃ i p, B.Enters x i p)
    (hT : ∀ f : ℕ → M, ¬∀ k, B.Passes (f k) (f (k + 1))) (x : M) :
    ∃ q ∈ B.newZeros, Tendsto (fun t => ψ t x) atTop (𝓝 q) := by
  have hε := B.thickness_pos
  have hε1 := B.thickness_le_one
  have hM := B.speed_pos
  have hzero : ∀ i, ∀ z ∈ zeros (B.turning i), B.point i z ∈ B.newZeros := fun i z hz =>
    mem_iUnion.2 ⟨i, z, hz, rfl⟩
  have hW : WellFounded fun y x => B.Passes x y :=
    wellFounded_iff_isEmpty_descending_chain.2 ⟨fun f => hT f.1 f.2⟩
  have hout : ∀ x, x ∈ B.outer → ∃ q ∈ B.newZeros, Tendsto (fun t => ψ t x) atTop (𝓝 q) := by
    intro x
    induction x using hW.induction with
    | h x ih =>
    intro hx
    obtain ⟨i, p, hp⟩ := hE x hx
    obtain ⟨hp2, hpn, s, hs, hsx, hcore⟩ := id hp
    have hpb : p ∈ box B.thickness := ⟨hpn, by rw [hp2]; norm_num⟩
    have hψs : ψ s x = B.point i p := by
      rw [← hsx]
      refine B.flow_eq hψ hs hcore (B.eventually_notMem_core ?_) (B.eventually_notMem_core ?_)
      · exact hx.imp id fun h => by
          obtain ⟨j, q, hq, hqx⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨j, q, ⟨.inl hq.1, hq.2⟩, hqx⟩
      · exact .inr (mem_iUnion.2 ⟨i, p, ⟨.inr hp2, hpn⟩, hsx.symm⟩)
    obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow hε (2 / B.halfHeight) (B.isTurning i).contDiff
    set γ : ℝ → ℂ × ℝ := fun τ => Θ τ p
    have hγ : ∀ τ, HasDerivAt γ
        (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ := fun τ => hΘ τ p
    have hγ0 : γ 0 = p := hΘ0 p
    have hconv : ∀ z ∈ zeros (B.turning i), Tendsto γ atTop (𝓝 z) →
        ∃ q ∈ B.newZeros, Tendsto (fun t => ψ t x) atTop (𝓝 q) := fun z hz h => by
      refine ⟨_, hzero i z hz, tendsto_of_flow hψ (s := s) ?_⟩
      have h1 := B.tendsto_point hψ i hγ (hγ0 ▸ hpb) h
      rwa [hγ0, ← hψs] at h1
    have hγ2 : (γ 0).2 = -2 := by rw [hγ0, hp2]
    rcases lt_trichotomy ‖(γ 0).1‖ B.radius with h | h | h
    · exact hconv _ (.inl (.inr rfl)) (B.isThreshold.tendsto_sink (B.isTurning i) hγ hγ2 h)
    · obtain ⟨w, hw, hcw, h1⟩ := B.isThreshold.tendsto_rim (B.isTurning i) hγ hγ2 h
      exact hconv _ (.inr ⟨w, ⟨hw, hcw⟩, rfl⟩) h1
    · obtain ⟨b, hb, hb2, hbn, h1⟩ := B.isThreshold.exists_top (B.isTurning i) hγ hγ2 h
      have hbox : ∀ τ ∈ Icc 0 b, γ τ ∈ box B.thickness := fun τ hτ =>
        ⟨normSq_le hε hε1 (B.isTurning i).contDiff hγ (σ := 0) (hγ0 ▸ hpn) τ,
          le_height hε hε1 hM (B.isTurning i).contDiff hγ hγ2.ge hτ.1,
          height_le hε hε1 hM (B.isTurning i).contDiff hγ hb2.le hτ.2⟩
      have hy := B.flow_point hψ i hγ hb.le hbox
      rw [sub_zero, hγ0, ← hψs] at hy
      obtain ⟨q, hq, hlim⟩ := ih (B.point i (γ b))
        ⟨i, p, γ b, hp, hγ0 ▸ h, hb2, hγ0 ▸ hbn, by
          have h2 := mem_arc (B.isTurning i) hγ hb.le fun τ _ =>
            (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (h1 τ)
          rwa [hγ0] at h2, rfl⟩
        (.inr (mem_iUnion.2 ⟨i, γ b, ⟨hb2, (hbox b ⟨hb.le, le_rfl⟩).1⟩, rfl⟩))
      refine ⟨q, hq, tendsto_of_flow hψ (s := s) (tendsto_of_flow hψ (s := b) ?_)⟩
      rwa [hy]
  by_cases hx : x ∈ B.boxes
  · obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow hε (2 / B.halfHeight) (B.isTurning i).contDiff
    set γ : ℝ → ℂ × ℝ := fun τ => Θ τ p
    have hγ : ∀ τ, HasDerivAt γ
        (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ := fun τ => hΘ τ p
    have hγ0 : γ 0 = p := hΘ0 p
    rcases fate_box hε hε1 hM hγ (B.isTurning i) (a := 0) (hγ0 ▸ hp) with
      ⟨b, hb, hb2, hbox⟩ | ⟨z, hz, hlim, -⟩
    · have hy := B.flow_point hψ i hγ hb hbox
      rw [sub_zero, hγ0] at hy
      obtain ⟨q, hq, hlim⟩ := hout (B.point i (γ b))
        (.inr (mem_iUnion.2 ⟨i, γ b, ⟨hb2, (hbox b ⟨hb, le_rfl⟩).1⟩, rfl⟩))
      exact ⟨q, hq, tendsto_of_flow hψ (s := b) (hy ▸ hlim)⟩
    · have h1 := B.tendsto_point hψ i hγ (hγ0 ▸ hp) hlim
      rw [hγ0] at h1
      exact ⟨_, hzero i z hz, h1⟩
  · exact hout x (.inl hx)

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
