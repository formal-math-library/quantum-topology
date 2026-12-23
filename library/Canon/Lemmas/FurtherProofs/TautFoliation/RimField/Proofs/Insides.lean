/-
The insides of the boxes of a changed flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Inner

/-!
# The insides of the boxes

Inside the unit cylinder of a box the orbits of the changed flow go to the sink from the lower half
and come from the source in the upper half.  Those in the double cone over the middle disc cross it.

## Main results

* `RimField.FlowBoxes.tendsto_sink_of_norm_lt`, `RimField.FlowBoxes.tendsto_source_of_norm_lt`: the
  two halves;
* `RimField.FlowBoxes.exists_middle`: the orbits through the double cone;
* `RimField.FlowBoxes.tendsto_sink_of_add_lt`, `RimField.FlowBoxes.tendsto_source_of_lt_add`: the
  parts under and over it;
* `RimField.FlowBoxes.exists_point_of_lower`: the orbits in the lower half.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

section Plane

variable {ε M : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ∀ τ, HasDerivAt γ (planeField ε M (γ τ)) τ)
include hγ

/-- In the plane model an orbit from the upper half of the double cone comes to the middle disc. -/
theorem exists_height_eq_zero (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ (γ a).2) (ha1 : (γ a).2 < 1)
    (h : (γ a).1 < (1 - (γ a).2) ^ 2) : ∃ σ, a ≤ σ ∧ (γ σ).2 = 0 ∧ (γ σ).1 < 1 := by
  by_contra! hno
  set m : ℝ → ℝ := fun τ => (1 - (γ τ).2) ^ 2 - (γ τ).1
  have hc := continuous_orbit hγ
  have hmc : Continuous m := by fun_prop
  have hm0 : 0 < m a := sub_pos.2 h
  have hlev : ∀ z, level (γ z) = 1 - 2 * (γ z).2 * (1 - (γ z).2) - m z := fun z => by
    simp only [level, m]
    ring
  have hS : ∀ τ, a ≤ τ → τ ∈ {τ | 0 ≤ (γ τ).2 ∧ (γ τ).2 ≤ (γ a).2 ∧ m a ≤ m τ} := fun τ hτ => by
    refine forall_ge_of_closed ((isClosed_le continuous_const (continuous_snd.comp hc)).inter
      ((isClosed_le (continuous_snd.comp hc) (continuous_const (y := (γ a).2))).inter
        (isClosed_le (continuous_const (y := m a)) hmc))) ⟨ha, le_refl (γ a).2, le_refl (m a)⟩
      (fun x ⟨hx, hxa, hxm⟩ hax => ?_) hτ
    have hx0 : 0 < (γ x).2 := lt_of_le_of_ne hx fun h0 => by
      have h1 := hno x hax h0.symm
      have h2 : m a ≤ (1 - (γ x).2) ^ 2 - (γ x).1 := hxm
      rw [← h0] at h2
      linarith
    have hx1 : (γ x).2 < 1 := lt_of_le_of_lt hxa ha1
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
      ((continuous_snd.comp hc).continuousAt.eventually (lt_mem_nhds hx0)).and
        (((continuous_snd.comp hc).continuousAt.eventually (gt_mem_nhds hx1)).and
          (hmc.continuousAt.eventually (lt_mem_nhds (hm0.trans_le hxm))))
    have hl : ∀ y ∈ Ioo x δ, ∀ z ∈ Ioo x y, 0 < (γ z).2 ∧ 0 < m z ∧ level (γ z) < 1 :=
      fun y hy z hz => by
        obtain ⟨h1 : 0 < (γ z).2, h2 : (γ z).2 < 1, h3 : 0 < m z⟩ := hsub ⟨hz.1, hz.2.trans hy.2⟩
        exact ⟨h1, h3, by rw [hlev]; nlinarith⟩
    refine ⟨δ, hδ, fun y hy => ⟨(hsub hy).1.le,
      show (γ y).2 ≤ (γ a).2 from le_trans (neg_le_neg_iff.1 ?_) hxa,
      show m a ≤ m y from le_trans hxm ?_⟩⟩
    · exact le_of_hasDerivAt_nonneg (f := fun σ => -(γ σ).2) hy.1.le
        (fun σ => (hasDerivAt_snd hγ σ).neg) fun σ hσ =>
          neg_nonneg.2 (lift_neg hε (hl y hy σ hσ).2.2).le
    · refine le_of_hasDerivAt_nonneg (f := m) hy.1.le (fun σ =>
        (((hasDerivAt_snd hγ σ).const_sub 1).pow 2).sub (hasDerivAt_fst hγ σ)) fun σ hσ => ?_
      obtain ⟨h1, h2, h3⟩ := hl y hy σ hσ
      rw [lift_eq hε (by linarith), cut_eq_one hε (by linarith)]
      have h4 : 0 ≤ (1 + (γ σ).2) * m σ := by positivity
      refine h4.trans_eq ?_
      simp only [level, m]
      push_cast
      ring
  have hfall : ∀ τ, a ≤ τ → lift ε M (level (γ τ)) ≤ -(m a / 2) := fun τ hτ => by
    obtain ⟨h1, h2, h3⟩ := hS τ hτ
    have h4 : 0 ≤ (γ τ).2 * (1 - (γ τ).2) := mul_nonneg h1 (by linarith)
    have h5 := hlev τ
    rw [lift_eq hε (by linarith)]
    linarith
  have h1 := le_of_hasDerivAt_nonneg (a := a) (b := a + 2 * ((γ a).2 + 1) / m a)
    (f := fun σ => -(γ σ).2 - m a / 2 * σ) (by
      have : 0 ≤ 2 * ((γ a).2 + 1) / m a := by positivity
      linarith) (fun σ => (hasDerivAt_snd hγ σ).neg.sub ((hasDerivAt_id σ).const_mul (m a / 2)))
    fun σ hσ => by linarith [hfall σ hσ.1.le]
  have h2 := (hS (a + 2 * ((γ a).2 + 1) / m a) (by
      have : 0 ≤ 2 * ((γ a).2 + 1) / m a := by positivity
      linarith)).1
  have h3 : m a / 2 * (a + 2 * ((γ a).2 + 1) / m a) = m a / 2 * a + ((γ a).2 + 1) := by
    field_simp
  simp only [h3] at h1
  linarith

/-- In the lower half of the plane model an orbit does not go away from the axis, as long as it
starts inside the unit cylinder, and does not go down below level one. -/
theorem fst_le_of_lower (hε : 0 < ε) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a b : ℝ}
    (ha : (γ a).2 ∈ Icc b 0) (hb : b < -1) (h1 : (γ a).1 < 1) {τ : ℝ} (hτ : a ≤ τ) :
    (γ τ).1 ≤ (γ a).1 ∧ (γ τ).2 ∈ Icc b 0 := by
  have hc := continuous_orbit hγ
  refine forall_ge_of_closed (S := {τ | (γ τ).1 ≤ (γ a).1 ∧ (γ τ).2 ∈ Icc b 0})
    ((isClosed_le (continuous_fst.comp hc) continuous_const).inter
      (isClosed_Icc.preimage (continuous_snd.comp hc))) ⟨le_refl (γ a).1, ha⟩
      (fun x ⟨hx1, hx2⟩ _ => ?_) hτ
  have hx1' : (γ x).1 < 1 := hx1.trans_lt h1
  -- soon the height is still at most zero
  have hup : ∃ δ > x, ∀ y ∈ Ioo x δ, (γ y).2 ≤ 0 := by
    rcases hx2.2.lt_or_eq with h2 | h2
    · exact ((mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
        (continuous_snd.comp hc).continuousAt.eventually (gt_mem_nhds h2)).imp fun δ h =>
          ⟨h.1, fun y hy => (h.2 hy).le⟩
    · have h3 : level (γ x) < 1 := by
        simp only [level, h2]
        linarith
      exact ⟨x + 1, by simp, fun y hy => (stay hγ hε h0 h2.le h3 hy.1.le).1⟩
  have hdown : ∃ δ > x, ∀ y ∈ Ioo x δ, b ≤ (γ y).2 := by
    rcases hx2.1.lt_or_eq with h2 | h2
    · exact ((mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
        (continuous_snd.comp hc).continuousAt.eventually (lt_mem_nhds h2)).imp fun δ h =>
          ⟨h.1, fun y hy => (h.2 hy).le⟩
    · have h3 : 1 < level (γ x) := by
        simp only [level, ← h2]
        nlinarith [h0 x]
      obtain ⟨δ, hδ, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
        (continuous_level hγ).continuousAt.eventually (lt_mem_nhds h3)
      exact ⟨δ, hδ, fun y hy => h2.le.trans <| le_of_hasDerivAt_nonneg hy.1.le (hasDerivAt_snd hγ)
        fun σ hσ => (lift_pos hM (h4 ⟨hσ.1, hσ.2.trans hy.2⟩)).le⟩
  obtain ⟨δ, hδ, h2⟩ := hup
  obtain ⟨δ', hδ', h3⟩ := hdown
  refine ⟨min δ δ', lt_min hδ hδ', fun y hy => ⟨?_, h3 y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩,
    h2 y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩⟩⟩
  refine show (γ y).1 ≤ (γ a).1 from le_trans (neg_le_neg_iff.1 ?_) hx1
  exact le_of_hasDerivAt_nonneg (f := fun σ => -(γ σ).1) hy.1.le
    (fun σ => (hasDerivAt_fst hγ σ).neg) fun σ hσ => neg_nonneg.2 <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg two_pos.le (cut_nonneg _ _))
        (h2 σ ⟨hσ.1, hσ.2.trans (hy.2.trans_le (min_le_left _ _))⟩)) (h0 σ)

end Plane

namespace FlowBoxes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {N : ℕ} {B : FlowBoxes M N} {ψ : ℝ → M → M}
  (hψ : IsFlowOf ψ B.newField) (i : Fin N) {p : ℂ × ℝ}
include hψ

/-- In the lower half of a box the points inside the unit cylinder go to the sink. -/
theorem tendsto_sink_of_norm_lt (hp : ‖p.1‖ < 1) (h : p.2 ∈ Icc (-2) 0) :
    Tendsto (fun t => ψ t (B.point i p)) atTop (𝓝 (B.point i (0, -1))) := by
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  have hn : normSq p.1 < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg p.1]
  have h1 := B.tendsto_point hψ i (γ := fun τ => Θ τ p) (fun τ => hΘ τ p)
    (by rw [hΘ0]; exact ⟨by linarith [B.thickness_pos], h.1, by linarith [h.2]⟩)
    (tendsto_axis (tendsto_sink_of_lt (fun τ => hasDerivAt_plane (hΘ τ p)) B.thickness_pos
      B.speed_pos (fun τ => normSq_nonneg _) (a := 0) (by rw [hΘ0]; exact h.2) (by rwa [hΘ0])))
  rwa [hΘ0] at h1

/-- In the upper half of a box the points inside the unit cylinder come from the source. -/
theorem tendsto_source_of_norm_lt (hp : ‖p.1‖ < 1) (h : p.2 ∈ Icc 0 2) :
    Tendsto (fun t => ψ t (B.point i p)) atBot (𝓝 (B.point i (0, 1))) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  have h1 := tendsto_sink_of_norm_lt (B := B.reverse) (hn ▸ hψ.reverse) i (p := (p.1, -p.2)) hp
    ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [B.point_reverse, B.point_reverse] at h1
  simp only [neg_neg] at h1
  exact (h1.comp tendsto_neg_atBot_atTop).congr fun t => by simp

/-- The orbits through the double cone over the middle disc cross the middle disc. -/
theorem exists_middle (hp : ‖p.1‖ + |p.2| < 1) :
    ∃ t w, ‖w‖ < 1 ∧ ψ t (B.point i p) = B.point i (w, 0) := by
  have key : ∀ {B : FlowBoxes M N} {ψ : ℝ → M → M}, IsFlowOf ψ B.newField → ∀ {p : ℂ × ℝ},
      ‖p.1‖ + |p.2| < 1 → 0 ≤ p.2 → ∃ t w, ‖w‖ < 1 ∧ ψ t (B.point i p) = B.point i (w, 0) :=
    fun {B ψ} hψ {p} hp h0 => by
      rw [abs_of_nonneg h0] at hp
      obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
        (B.isTurning i).contDiff
      have hγ : ∀ τ, HasDerivAt (fun τ => Θ τ p)
        (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (Θ τ p)) τ := fun τ => hΘ τ p
      obtain ⟨σ, hσ, h1, h2⟩ := exists_height_eq_zero (fun τ => hasDerivAt_plane (hγ τ))
        B.thickness_pos (a := 0) (by simpa [hΘ0, toPlane] using h0)
        (by simp only [hΘ0, toPlane]; linarith [norm_nonneg p.1]) (by
          simp only [hΘ0, toPlane, normSq_eq_norm_sq]
          nlinarith [norm_nonneg p.1])
      have h3 : ‖(Θ σ p).1‖ < 1 := by
        have h4 : normSq (Θ σ p).1 < 1 := h2
        rw [normSq_eq_norm_sq] at h4
        nlinarith [norm_nonneg (Θ σ p).1]
      have h4 := B.flow_point hψ i hγ hσ fun τ _ => B.mem_box_of_level_le (by
        linarith [(level_lt_one_of_middle B.thickness_pos hγ (a := σ) h1 h3 τ).1, B.thickness_pos])
      rw [sub_zero, hΘ0] at h4
      exact ⟨σ, _, h3, h4.trans (congrArg (B.point i) (Prod.ext rfl h1))⟩
  rcases le_total 0 p.2 with h0 | h0
  · exact key hψ hp h0
  · have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
    obtain ⟨t, w, hw, h1⟩ := key (B := B.reverse) (hn ▸ hψ.reverse) (p := (p.1, -p.2))
      (by rwa [abs_neg]) (neg_nonneg.2 h0)
    rw [B.point_reverse, B.point_reverse] at h1
    simp only [neg_neg, neg_zero] at h1
    exact ⟨-t, w, hw, h1⟩

/-- Inside the unit cylinder the points under the double cone go to the sink. -/
theorem tendsto_sink_of_add_lt (hp : ‖p.1‖ < 1) (h2 : -2 ≤ p.2) (h : ‖p.1‖ + p.2 < 1) :
    Tendsto (fun t => ψ t (B.point i p)) atTop (𝓝 (B.point i (0, -1))) := by
  rcases le_total p.2 0 with h0 | h0
  · exact tendsto_sink_of_norm_lt hψ i hp ⟨h2, h0⟩
  · obtain ⟨t, w, hw, h1⟩ := exists_middle hψ i (p := p) (by rwa [abs_of_nonneg h0])
    exact tendsto_of_flow hψ (s := t)
      (h1 ▸ tendsto_sink_of_norm_lt hψ i (p := (w, 0)) hw (by norm_num))

/-- Inside the unit cylinder the points over the double cone come from the source. -/
theorem tendsto_source_of_lt_add (hp : ‖p.1‖ < 1) (h2 : p.2 ≤ 2) (h : ‖p.1‖ < 1 + p.2) :
    Tendsto (fun t => ψ t (B.point i p)) atBot (𝓝 (B.point i (0, 1))) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  have h1 := tendsto_sink_of_add_lt (B := B.reverse) (hn ▸ hψ.reverse) i (p := (p.1, -p.2)) hp
    (by linarith) (by linarith)
  rw [B.point_reverse, B.point_reverse] at h1
  simp only [neg_neg] at h1
  exact (h1.comp tendsto_neg_atBot_atTop).congr fun t => by simp

/-- In the lower half of a box the orbits inside the unit cylinder do not go away from the axis and
stay in this half. -/
theorem exists_point_of_lower (hp : ‖p.1‖ < 1) {b : ℝ} (hb : b ∈ Ico (-2) (-1)) (h : p.2 ∈ Icc b 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : ℂ × ℝ, ‖q.1‖ ≤ ‖p.1‖ ∧ q.2 ∈ Icc b 0 ∧ ψ t (B.point i p) = B.point i q := by
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  have hγ : ∀ τ, HasDerivAt (fun τ => Θ τ p)
    (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (Θ τ p)) τ := fun τ => hΘ τ p
  have hn : normSq p.1 < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg p.1]
  have h1 : ∀ τ, 0 ≤ τ → normSq (Θ τ p).1 ≤ normSq p.1 ∧ (Θ τ p).2 ∈ Icc b 0 := fun τ hτ => by
    have h2 := fst_le_of_lower (fun τ => hasDerivAt_plane (hγ τ)) B.thickness_pos B.speed_pos
      (fun τ => normSq_nonneg _) (a := 0) (b := b) (by rwa [hΘ0]) hb.2 (by rwa [hΘ0]) hτ
    rwa [hΘ0] at h2
  have h2 := B.flow_point hψ i hγ ht fun τ hτ =>
    ⟨by linarith [(h1 τ hτ.1).1, B.thickness_pos], by linarith [(h1 τ hτ.1).2.1, hb.1],
      by linarith [(h1 τ hτ.1).2.2]⟩
  rw [sub_zero, hΘ0] at h2
  refine ⟨_, ?_, (h1 t ht).2, h2⟩
  have h3 := (h1 t ht).1
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h3
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
