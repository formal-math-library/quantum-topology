/-
Pushes read in charts which see only the cap and the wall.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Capsule
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Squeeze
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Divide

/-!
# Pushing across a pocket

A push chart of a cut is that of the cut near the neck and carries the puck onto the pocket. It is
clear when, in the region, it sees nothing of the other ball but the cap and the wall; then the
model push read in it carries the other ball onto the whole one. Squeezing the region makes every
path of charts clear, so pushes in charts joined by such a path give equivalent markings.

## Main definitions and results

* `HandleCalculus.Gamma4.IsPushChart`, `HandleCalculus.Gamma4.IsClearOn`,
  `HandleCalculus.Gamma4.pushBy`
* `HandleCalculus.Gamma4.IsPushChart.pushBy_image`
* `HandleCalculus.Gamma4.markingEquiv_of_chartPath`
* `HandleCalculus.Gamma4.IsPush.image_eq`, `HandleCalculus.Gamma4.IsPush.map`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (capProfile cylinder capAbove capBelow cutBox)

/-- A chart for pushes along a cut: that of the cut near the neck, carrying the puck onto the
pocket. -/
structure IsPushChart (c : Cut) (B₁ : Set (ℂ × ℝ)) (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop where
  /-- Near the neck it is the chart of the cut. -/
  eventually_eq : ∀ᶠ p in 𝓝ˢ pushNeck, Ψ p = c.map p
  /-- It carries the puck onto the pocket. -/
  image_puck : Ψ '' puckBall = B₁

/-- In the region the chart sees only the cap and the wall of the other ball. -/
def IsClearOn (B₂ : Set (ℂ × ℝ)) (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  Ψ ⁻¹' frontier B₂ ∩ pushRegion = pushWall ∩ pushRegion

/-- The map read in a chart. -/
def pushBy (Ψ χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  (Ψ.symm.trans χ).trans Ψ

/-- The map read in a chart, in the chart. -/
theorem pushBy_apply (Ψ χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) :
    pushBy Ψ χ (Ψ p) = Ψ (χ p) := by
  simp [pushBy]

/-- The boundary of the puck. -/
theorem frontier_puckBall :
    frontier puckBall = capBelow (-3) ∪ cylinder (Icc (-3) (-2)) ∪ capAbove (-2) := by
  rw [← capsule_eq_puckBall, frontier_capsule (by norm_num)]

/-- The cap below `2` is in the neck. -/
theorem capBelow_subset_pushNeck : capBelow 2 ⊆ pushNeck := fun p hp => by
  obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hp
  exact ⟨mem_closedBall_zero_iff.2 h2, by linarith [h1.1], by linarith [h1.2]⟩

/-- A piece of the cylinder in the neck. -/
theorem cylinder_subset_pushNeck {I : Set ℝ} (hI : I ⊆ Icc (-2) (5 / 2)) :
    cylinder I ⊆ pushNeck :=
  fun _ hp => ⟨mem_closedBall_zero_iff.2 hp.1.le, hI hp.2⟩

namespace IsPushChart

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {Ψ χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- On the neck a chart is that of the cut. -/
theorem apply_eq (h : IsPushChart c B₁ Ψ) {p : ℂ × ℝ} (hp : p ∈ pushNeck) : Ψ p = c.map p :=
  h.eventually_eq.self_of_nhdsSet p hp

/-- A point sent by the chart to the image of a point of the neck is that point. -/
theorem eq_of_map_eq (h : IsPushChart c B₁ Ψ) {p q : ℂ × ℝ} (hq : q ∈ pushNeck)
    (e : Ψ p = c.map q) : p = q :=
  Ψ.injective (e.trans (h.apply_eq hq).symm)

/-- **A clear push carries the other ball onto the whole one.** -/
theorem pushBy_image (h : IsPushChart c B₁ Ψ) (hs : c.Splits B B₁ B₂) (hc : IsClearOn B₂ Ψ)
    (hχ : IsPushModel χ) : pushBy Ψ χ '' B₂ = B := by
  obtain ⟨hB, -, hB₂, -, κ, hκ, P, Q, -, -, -, hPb, hQb, e, e1, e2⟩ := hs
  obtain ⟨hχ1, hχm, hχf, hχd⟩ := hχ
  have hB₂' : IsBall (pushBy Ψ χ '' B₂) := by
    obtain ⟨ψ, -, rfl⟩ := hB₂
    rw [← image_trans]
    exact isBall_image _
  refine hB₂'.eq_of_frontier_eq hB ?_
  have hfr : frontier (pushBy Ψ χ '' B₂) = pushBy Ψ χ '' frontier B₂ :=
    ((pushBy Ψ χ).toHomeomorph.image_frontier B₂).symm
  rw [hfr]
  -- membership in the three boundaries, read in the two charts
  have m : ∀ y, c.map y ∈ frontier B ↔ y ∈ P ∪ cylinder (Icc (-2) 2) ∪ Q := fun y =>
    Set.ext_iff.1 e y
  have m1 : ∀ y, c.map y ∈ frontier B₁ ↔ y ∈ Q ∪ capAbove (-2) := fun y => Set.ext_iff.1 e1 y
  have m2 : ∀ y, c.map y ∈ frontier B₂ ↔ y ∈ P ∪ capBelow 2 := fun y => Set.ext_iff.1 e2 y
  have hfr1 : frontier B₁ = Ψ '' frontier puckBall := by
    rw [← h.image_puck]
    exact (Ψ.toHomeomorph.image_frontier puckBall).symm
  have hbox : ∀ {y : ℂ × ℝ}, y ∈ pushNeck → y ∈ cutBox κ := fun {y} hy =>
    Canon.Alexander.mem_cutBox hκ.le (mem_closedBall_zero_iff.1 hy.1) (by linarith [hy.2.1])
      (by linarith [hy.2.2])
  have hneckP : ∀ {y : ℂ × ℝ}, y ∈ pushNeck → y ∈ P → y ∈ cylinder (Icc 2 5) := fun hy hP =>
    hPb ▸ ⟨hP, hbox hy⟩
  have hS : ∀ z, Ψ z ∈ frontier B₂ ↔ c.map.symm (Ψ z) ∈ P ∨ z ∈ capBelow 2 := fun z => by
    conv_lhs => rw [← c.map.apply_symm_apply (Ψ z)]
    rw [m2]
    refine or_congr Iff.rfl ⟨fun hq => ?_, fun hq => ?_⟩
    · rw [h.eq_of_map_eq (capBelow_subset_pushNeck hq) (c.map.apply_symm_apply (Ψ z)).symm]
      exact hq
    · rwa [h.apply_eq (capBelow_subset_pushNeck hq), c.map.symm_apply_apply]
  have hT : ∀ z, Ψ z ∈ frontier B ↔
      c.map.symm (Ψ z) ∈ P ∨ z ∈ capBelow (-3) ∪ cylinder (Icc (-3) 2) := fun z => by
    set q := c.map.symm (Ψ z)
    have hq : c.map q = Ψ z := c.map.apply_symm_apply _
    rw [← hq, m]
    constructor
    · rintro ((hP | hC) | hQ)
      · exact Or.inl hP
      · have hzq : z = q := h.eq_of_map_eq
          (cylinder_subset_pushNeck (Icc_subset_Icc le_rfl (by norm_num)) hC) hq.symm
        refine Or.inr (Or.inr ?_)
        rw [hzq]
        exact ⟨hC.1, by linarith [hC.2.1], hC.2.2⟩
      · have h1 : Ψ z ∈ frontier B₁ := hq ▸ (m1 q).2 (Or.inl hQ)
        rw [hfr1] at h1
        replace h1 : z ∈ frontier puckBall := Ψ.injective.mem_set_image.1 h1
        rw [frontier_puckBall] at h1
        rcases h1 with (h1 | h1) | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩)
        · obtain ⟨hz, hn⟩ := Canon.Alexander.mem_capAbove_bounds h1
          have hK : z ∈ pushNeck :=
            ⟨mem_closedBall_zero_iff.2 hn, hz.1, by linarith [hz.2]⟩
          have hzq : q = z := by
            simp only [q]
            rw [h.apply_eq hK, c.map.symm_apply_apply]
          rw [hzq] at hQ
          obtain ⟨h2, h3⟩ : z ∈ cylinder (Icc (-5) (-2)) := hQb ▸ ⟨hQ, hbox hK⟩
          exact Or.inr (Or.inr ⟨h2, by linarith [hz.1], by linarith [h3.2]⟩)
    · rintro (hP | hz)
      · exact Or.inl (Or.inl hP)
      by_cases hK : z ∈ cylinder (Icc (-2) 2)
      · have hzq : q = z := by
          simp only [q]
          rw [h.apply_eq (cylinder_subset_pushNeck (Icc_subset_Icc le_rfl (by norm_num)) hK),
            c.map.symm_apply_apply]
        exact Or.inl (Or.inr (hzq ▸ hK))
      have hz2 : z.2 < -2 := by
        rcases hz with hz | hz
        · linarith [(Canon.Alexander.mem_capBelow_bounds hz).1.2]
        · exact lt_of_not_ge fun hge => hK ⟨hz.1, hge, hz.2.2⟩
      have hfp : z ∈ frontier puckBall := by
        rw [frontier_puckBall]
        rcases hz with hz | hz
        · exact Or.inl (Or.inl hz)
        · exact Or.inl (Or.inr ⟨hz.1, hz.2.1, hz2.le⟩)
      have h1 : c.map q ∈ frontier B₁ := by
        rw [hq, hfr1]
        exact mem_image_of_mem Ψ hfp
      refine Or.inr (((m1 q).1 h1).resolve_right fun hcap => ?_)
      obtain ⟨hb, hn⟩ := Canon.Alexander.mem_capAbove_bounds hcap
      have hzq : z = q := h.eq_of_map_eq
        (⟨mem_closedBall_zero_iff.2 hn, hb.1, by linarith [hb.2]⟩ : q ∈ pushNeck) hq.symm
      rw [hzq] at hz2
      linarith [hb.1]
  -- the push exchanges them
  have key : ∀ y, Ψ y ∈ frontier B₂ ↔ Ψ (χ y) ∈ frontier B := fun y => by
    by_cases hy : y ∈ pushRegion
    swap
    · rw [hχf y hy, hS, hT]
      refine or_congr Iff.rfl (iff_of_false (fun hc' => hy ?_) fun hc' => hy ?_)
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hc'
        exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩
      · rcases hc' with hc' | hc'
        · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hc'
          exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩
        · exact ⟨mem_ball_zero_iff.2 (by rw [hc'.1]; norm_num), by linarith [hc'.2.1],
            by linarith [hc'.2.2]⟩
    obtain ⟨x, z⟩ := y
    have hχy : χ (x, z) ∈ pushRegion := by
      by_contra hout
      exact hout ((χ.injective (hχf _ hout)).symm ▸ hy)
    have hxy : χ (x, z) = (x, (χ (x, z)).2) := Prod.ext (hχ1 _) rfl
    -- in the region only the wall and the bottom of the lowered cap
    have hin : ∀ w ∈ pushRegion, Ψ w ∈ frontier B ↔
        w ∈ capBelow (-3) ∪ cylinder (Ico (-3) (5 / 2)) := fun w hw => by
      rw [hT]
      constructor
      · rintro (hP | hw' | hw')
        · rcases ((Set.ext_iff.1 hc w).1 ⟨(hS w).2 (Or.inl hP), hw⟩).1 with hw' | hw'
          · have hK := capBelow_subset_pushNeck hw'
            rw [h.apply_eq hK, c.map.symm_apply_apply] at hP
            have hcyl := hneckP hK hP
            exact Or.inr ⟨hcyl.1, by linarith [hcyl.2.1], hw.2.2⟩
          · exact Or.inr ⟨hw'.1, by linarith [show (2 : ℝ) ≤ w.2 from hw'.2], hw.2.2⟩
        · exact Or.inl hw'
        · exact Or.inr ⟨hw'.1, hw'.2.1, hw.2.2⟩
      · rintro (hw' | hw')
        · exact Or.inr (Or.inl hw')
        · rcases le_or_gt w.2 2 with h2 | h2
          · exact Or.inr (Or.inr ⟨hw'.1, hw'.2.1, h2⟩)
          · have hK : w ∈ pushNeck :=
              ⟨mem_closedBall_zero_iff.2 hw'.1.le, by linarith, hw'.2.2.le⟩
            refine Or.inl ?_
            rw [h.apply_eq hK, c.map.symm_apply_apply]
            exact (hPb.ge ⟨hw'.1, h2.le, by linarith [hw'.2.2]⟩).1
    have hsee : Ψ (x, z) ∈ frontier B₂ ↔ (x, z) ∈ pushWall :=
      ⟨fun hh => ((Set.ext_iff.1 hc _).1 ⟨hh, hy⟩).1,
        fun hh => ((Set.ext_iff.1 hc _).2 ⟨hh, hy⟩).1⟩
    rw [hin _ hχy, hsee]
    constructor
    · rintro (hcap | hcyl)
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hcap
        refine Or.inl ?_
        rw [hχd _ h2 ⟨by linarith [h1.1], h1.2⟩]
        exact ⟨by linarith [h1.2], hcap.2.trans (congrArg capProfile (by ring))⟩
      · have hx : ‖x‖ = 1 := hcyl.1
        have hlo := (hχm x).monotone (show (2 : ℝ) ≤ z from hcyl.2)
        simp only [hχd (x, 2) hx.le ⟨by norm_num, le_rfl⟩] at hlo
        refine Or.inr ⟨by rw [hxy]; exact hx, ?_, hχy.2.2⟩
        linarith
    · rintro (hcap | hcyl)
      · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hcap
        rw [hχ1] at h2
        have hup := hχd (x, (χ (x, z)).2 + 5) h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
        rw [add_sub_cancel_right, ← hxy] at hup
        have hz : z = (χ (x, z)).2 + 5 := (congrArg Prod.snd (χ.injective hup)).symm
        refine Or.inl ⟨show z ≤ 2 by linarith [h1.2], ?_⟩
        have hp := hcap.2
        rw [hχ1] at hp
        exact hp.trans (congrArg capProfile (show -3 - (χ (x, z)).2 = 2 - z by linarith))
      · have hx : ‖x‖ = 1 := by rw [← hcyl.1, hχ1]
        refine Or.inr ⟨hx, show (2 : ℝ) ≤ z from not_lt.1 fun hlt => ?_⟩
        have hlo := hχm x hlt
        simp only [hχd (x, 2) hx.le ⟨by norm_num, le_rfl⟩] at hlo
        linarith [hcyl.2.1]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨y, rfl⟩ := Ψ.surjective q
    show pushBy Ψ χ (Ψ y) ∈ frontier B
    rw [pushBy_apply]
    exact (key y).1 hq
  · intro hp
    obtain ⟨q, rfl⟩ := Ψ.surjective p
    obtain ⟨y, rfl⟩ := χ.surjective q
    exact ⟨Ψ y, (key y).2 hp, pushBy_apply Ψ χ y⟩

end IsPushChart

/-- The wall is seen through every chart. -/
theorem IsPushChart.wall_subset {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)}
    {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsPushChart c B₁ Ψ) (hs : c.Splits B B₁ B₂) :
    pushWall ∩ pushRegion ⊆ Ψ ⁻¹' frontier B₂ := by
  obtain ⟨-, -, -, -, κ, hκ, P, Q, -, -, -, hPb, -, -, -, e2⟩ := hs
  rintro p ⟨hp | hp, hr⟩
  · show Ψ p ∈ frontier B₂
    rw [h.apply_eq (capBelow_subset_pushNeck hp)]
    exact (Set.ext_iff.1 e2 p).2 (Or.inr hp)
  · have h2 : (2 : ℝ) ≤ p.2 := hp.2
    show Ψ p ∈ frontier B₂
    rw [h.apply_eq ⟨mem_closedBall_zero_iff.2 hp.1.le, by linarith, hr.2.2.le⟩]
    exact (Set.ext_iff.1 e2 p).2 (Or.inl (hPb.ge ⟨hp.1, h2, by linarith [hr.2.2]⟩).1)

/-- A squeeze of the region fixed about the neck and the puck keeps charts. -/
theorem IsPushChart.squeeze {c : Cut} {B₁ : Set (ℂ × ℝ)} {Ψ σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsPushChart c B₁ Ψ) {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hBU : pushBody ⊆ U)
    (hσ : ∀ p ∈ U, σ p = p) : IsPushChart c B₁ (σ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hU.mem_nhdsSet.2 (fun p hp => hBU (Or.inl hp) : pushNeck ⊆ U),
      h.eventually_eq] with p hp hp'
    show Ψ (σ p) = c.map p
    rw [hσ p hp, hp']
  · rw [image_trans, ← h.image_puck]
    congr 1
    exact (image_congr fun p hp => hσ p (hBU (Or.inr hp))).trans (image_id _)

/-- A squeeze keeping the wall makes a chart clear when it sees only the wall in the image of the
region. -/
theorem IsPushChart.isClearOn_squeeze {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)}
    {Ψ σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsPushChart c B₁ (σ.trans Ψ)) (hs : c.Splits B B₁ B₂)
    (hw : ∀ p ∈ pushWall, σ p = p)
    (hσ : ∀ p ∈ pushRegion, Ψ (σ p) ∈ frontier B₂ → σ p ∈ pushWall) :
    IsClearOn B₂ (σ.trans Ψ) := by
  refine Subset.antisymm (fun p hp => ⟨?_, hp.2⟩) fun p hp => ⟨h.wall_subset hs hp, hp.2⟩
  have hp' : σ p ∈ pushWall := hσ p hp.2 hp.1
  rwa [show σ p = p from σ.injective (hw _ hp')] at hp'

/-- Near the neck and the puck, uniformly along a path of charts, only the wall is seen. -/
theorem exists_clear_nhd {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} (hs : c.Splits B B₁ B₂)
    {Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΨ : IsDiffeoPath Ψ)
    (hch : ∀ t ∈ Icc (0 : ℝ) 1, IsPushChart c B₁ (Ψ t)) {N : Set (ℂ × ℝ)} (hN : IsOpen N)
    (hKN : pushNeck ⊆ N) (hΨN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N, Ψ t p = c.map p) :
    ∃ O, IsOpen O ∧ pushBody ⊆ O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, Ψ t p ∈ frontier B₂ → p ∈ pushWall := by
  obtain ⟨hd, hn⟩ := Cut.splits_iff.1 hs
  have hout : frontier B₂ ⊆ B₁ᶜ := hd.frontier_subset.2 hn
  obtain ⟨-, -, hB₂, -, κ, hκ, P, Q, -, -, -, hPb, -, -, -, e2⟩ := hs
  set W : Set (ℂ × ℝ) := (N ∩ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 / 2) 5)
  have hW : IsOpen W := hN.inter (isOpen_ball.prod isOpen_Ioo)
  have hKW : pushNeck ⊆ W := fun p hp => ⟨hKN hp,
    mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hp.1]), by linarith [hp.2.1],
    by linarith [hp.2.2]⟩
  set F : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => Ψ q.1 q.2
  set O' : Set (ℝ × (ℂ × ℝ)) := (univ ×ˢ W) ∪ F ⁻¹' (frontier B₂)ᶜ
  have hO' : IsOpen O' :=
    (isOpen_univ.prod hW).union (isClosed_frontier.isOpen_compl.preimage hΨ.contDiff.continuous)
  have hsub : Icc (0 : ℝ) 1 ×ˢ pushBody ⊆ O' := by
    rintro ⟨t, p⟩ ⟨ht, hp | hp⟩
    · exact Or.inl ⟨mem_univ _, hKW hp⟩
    · exact Or.inr fun hf => hout hf ((hch t ht).image_puck.le ⟨p, hp, rfl⟩)
  obtain ⟨U, V, -, hV, hIU, hBV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_pushBody hO' hsub
  refine ⟨V, hV, hBV, fun t ht p hp hf => ?_⟩
  rcases hUV (mk_mem_prod (hIU ht) hp) with h | h
  · obtain ⟨-, hpN, hb, hz⟩ := h
    rw [hΨN t ht p hpN] at hf
    rcases (Set.ext_iff.1 e2 p).1 hf with hP | hcap
    · have hcyl : p ∈ cylinder (Icc 2 5) :=
        hPb ▸ ⟨hP, ball_subset_closedBall hb, by linarith [hz.1], hz.2.le⟩
      exact Or.inr ⟨hcyl.1, hcyl.2.1⟩
    · exact Or.inl hcap
  · exact absurd hf h

/-- **Pushes in charts joined by a path give equivalent markings.** -/
theorem markingEquiv_of_chartPath {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} (hs : c.Splits B B₁ B₂)
    {Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΨ : IsDiffeoPath Ψ)
    (hch : ∀ t ∈ Icc (0 : ℝ) 1, IsPushChart c B₁ (Ψ t)) {N : Set (ℂ × ℝ)} (hN : IsOpen N)
    (hKN : pushNeck ⊆ N) (hΨN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N, Ψ t p = c.map p)
    (h0 : IsClearOn B₂ (Ψ 0)) (h1 : IsClearOn B₂ (Ψ 1)) {χ₀ χ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hχ₀ : IsPushModel χ₀) (hχ₁ : IsPushModel χ₁) {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hφ : φ '' unitBall = B₂) :
    MarkingEquiv (φ.trans (pushBy (Ψ 0) χ₀)) (φ.trans (pushBy (Ψ 1) χ₁)) := by
  obtain ⟨O, hO, hBO, hOw⟩ := exists_clear_nhd hs hΨ hch hN hKN hΨN
  obtain ⟨S, hS, ⟨U, hU, hBU, hSU⟩, hSw, hSr, hS0, hS1⟩ := exists_regionSqueeze hO hBO
  obtain ⟨X, hX, hXm, hX0, hX1⟩ := hχ₀.exists_path hχ₁
  have hchart : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, IsPushChart c B₁ ((S s).trans (Ψ t)) :=
    fun s t ht => (hch t ht).squeeze hU hBU (hSU s)
  have hclear : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (∀ p ∈ pushRegion, Ψ t (S s p) ∈ frontier B₂ →
      S s p ∈ pushWall) → IsClearOn B₂ ((S s).trans (Ψ t)) :=
    fun s t ht => (hchart s t ht).isClearOn_squeeze hs (hSw s)
  have himg : ∀ (s : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsClearOn B₂ ((S s).trans (Ψ t)) → ∀ v,
      φ.trans (pushBy ((S s).trans (Ψ t)) (X v)) '' unitBall = B := fun s t ht h v => by
    rw [image_trans, hφ]
    exact (hchart s t ht).pushBy_image hs h (hXm v)
  have hpath : ∀ {a : ℝ → ℝ} {b : ℝ → ℝ} {d : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ d → IsDiffeoPath fun u =>
        φ.trans (pushBy ((S (a u)).trans (Ψ (b u))) (X (d u))) :=
    fun ha hb hd => IsDiffeoPath.const_trans φ
      ((((hS.reparam ha).trans (hΨ.reparam hb)).symm.trans (hX.reparam hd)).trans
        ((hS.reparam ha).trans (hΨ.reparam hb)))
  -- squeeze at the start, move, and release at the end
  have hrel : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → IsClearOn B₂ (Ψ t) → ∀ v,
      MarkingEquiv (φ.trans (pushBy (Ψ t) (X v))) (φ.trans (pushBy ((S 1).trans (Ψ t)) (X v))) := by
    intro t ht hc v
    have h := MarkingEquiv.of_path (hpath (contDiff_id (𝕜 := ℝ) (E := ℝ))
      (contDiff_const (c := t)) (contDiff_const (c := v))) fun u _ => by
        rw [himg _ t ht (hclear _ t ht fun p hp hf =>
          ((Set.ext_iff.1 hc _).1 ⟨hf, hSr _ hp⟩).1) v, himg _ t ht (hclear _ t ht fun p hp hf =>
          ((Set.ext_iff.1 hc _).1 ⟨hf, hSr _ hp⟩).1) v]
    have e : (S 0).trans (Ψ t) = Ψ t := Diffeomorph.ext fun p => congrArg (Ψ t) (hS0 p)
    simpa only [id_eq, e] using h
  have hmid := MarkingEquiv.of_path (hpath (contDiff_const (c := (1 : ℝ)))
    (contDiff_id (𝕜 := ℝ) (E := ℝ)) (contDiff_id (𝕜 := ℝ) (E := ℝ))) fun u hu => by
      simp only [id_eq]
      rw [himg _ _ hu (hclear _ _ hu fun p hp hf => hOw _ hu _ (hS1 hp) hf),
        himg _ _ ⟨le_rfl, zero_le_one⟩
          (hclear _ _ ⟨le_rfl, zero_le_one⟩ fun p hp hf =>
            hOw _ ⟨le_rfl, zero_le_one⟩ _ (hS1 hp) hf)]
  have e0 := hrel ⟨le_rfl, zero_le_one⟩ h0 0
  have e1 := hrel ⟨zero_le_one, le_rfl⟩ h1 1
  rw [hX0] at e0
  rw [hX1] at e1
  simp only [id_eq, hX0, hX1] at hmid
  exact e0.trans (hmid.trans e1.symm)

/-- A push is given by a clear chart. -/
theorem IsPush.exists_chart {c : Cut} {B₁ B₂ : Set (ℂ × ℝ)} {φ₁ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsPush c B₂ φ₁ R) (hφ₁ : φ₁ '' unitBall = B₁) :
    ∃ Ψ χ G, IsPushChart c B₁ Ψ ∧ IsClearOn B₂ Ψ ∧ IsPushModel χ ∧ IsPuck G ∧
      MarkingEquiv (G.trans Ψ) φ₁ ∧ R = pushBy Ψ χ := by
  obtain ⟨Ψ, χ, G, hχ, hG, he, hm, hc, hR⟩ := h
  refine ⟨Ψ, χ, G, ⟨he, ?_⟩, hc, hχ, hG, hm, hR⟩
  rw [← hG.2.2, ← image_trans, hm.image_eq, hφ₁]

/-- A push carries the other ball onto the whole one. -/
theorem IsPush.image_eq {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {φ₁ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsPush c B₂ φ₁ R) (hs : c.Splits B B₁ B₂) (hφ₁ : φ₁ '' unitBall = B₁) : R '' B₂ = B := by
  obtain ⟨Ψ, χ, G, hch, hc, hχ, -, -, rfl⟩ := h.exists_chart hφ₁
  exact hch.pushBy_image hs hc hχ

/-- A push preserves the orientation. -/
theorem IsPush.isPositive {c : Cut} {B₂ : Set (ℂ × ℝ)} {φ₁ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsPush c B₂ φ₁ R) : IsPositive R := by
  obtain ⟨Ψ, χ, G, hχ, -, -, -, -, rfl⟩ := h
  obtain ⟨X, hX, -, hX0, hX1⟩ := hχ.exists_path_refl
  have h0 : IsPositive ((Ψ.symm.trans (X 0)).trans Ψ) := by
    rw [show (Ψ.symm.trans (X 0)).trans Ψ = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ from
      Diffeomorph.ext fun p => by simp [hX0]]
    exact .refl
  have h1 := IsPositive.of_path ((IsDiffeoPath.const_trans Ψ.symm hX).trans_const Ψ) h0 1
  rwa [hX1] at h1

/-- **Equivariance.** A diffeomorphism which near the neck carries one cut to another carries
pushes to pushes. -/
theorem IsPush.map {c c' : Cut} {B₂ : Set (ℂ × ℝ)} {φ₁ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsPush c B₂ φ₁ R) (Q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (hQ : ∀ᶠ p in 𝓝ˢ pushNeck, Q (c.map p) = c'.map p) :
    IsPush c' (Q '' B₂) (φ₁.trans Q) ((Q.symm.trans R).trans Q) := by
  obtain ⟨Ψ, χ, G, hχ, hG, he, hm, hc, rfl⟩ := h
  refine ⟨Ψ.trans Q, χ, G, hχ, hG, ?_, ?_, ?_, ?_⟩
  · filter_upwards [he, hQ] with p hp hp'
    show Q (Ψ p) = _
    rw [hp, hp']
  · exact (hm.comp_left Q : MarkingEquiv ((G.trans Ψ).trans Q) (φ₁.trans Q))
  · rw [← hc]
    have hfr : frontier (Q '' B₂) = Q '' frontier B₂ := (Q.toHomeomorph.image_frontier B₂).symm
    rw [hfr]
    congr 1
    ext p
    exact Q.injective.mem_set_image
  · exact Diffeomorph.ext fun p => rfl

end HandleCalculus.Gamma4

end
