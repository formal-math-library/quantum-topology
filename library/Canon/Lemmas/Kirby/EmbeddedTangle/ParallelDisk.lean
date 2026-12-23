/-
A piece of a surface that meets a flat disk in a segment.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.EmbeddedDisc

/-!
# A disk parallel to a given one

A piece of a surface meets a flat disk in a segment.  An arc in this piece, which crosses the
segment, is cut off close to it, and a parallel disk is found which meets neither the new arc nor the
part of the piece between the two arcs.

## Main results

* `Kirby.exists_cut_off`: the arc that is cut off.
* `Kirby.exists_parallel_disk`: the parallel disk.
-/

open Filter Function Manifold Metric Set Topology
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

/-- A function which is less than `-τ` near the ends of an interval is cut off between `-τ` and
`-τ / 2`. -/
theorem exists_cut_off {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {τ : ℝ} (hτ : 0 < τ)
    (hgτ : ∀ x ∈ Icc (-1 : ℝ) 1, 1 / 2 ≤ |x| → g x < -τ) :
    ∃ (h : ℝ → ℝ) (J : Set ℝ), ContDiff ℝ ∞ h ∧ IsClosed J ∧ J ⊆ Icc (-(1 / 2)) (1 / 2) ∧
      (∀ x ∉ J, h x = g x) ∧ (∀ x ∈ Icc (-1 : ℝ) 1, x ∉ J → g x < -τ) ∧
        ∀ x ∈ J, -τ ≤ g x ∧ h x ∈ Icc (-τ) (-(τ / 2)) := by
  obtain ⟨ρ, hρ, -, hρ1, C, hC, hCU, hρ0⟩ := exists_contDiff_eq_one_near
    (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2)) (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let β : ℝ → ℝ := fun y => Real.smoothTransition ((y + τ) / (τ / 2))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  let h : ℝ → ℝ := fun x => g x - ρ x * β (g x) * (g x + τ / 2)
  have hβ0 : ∀ y ≤ -τ, β y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hβ1 : ∀ y, -(τ / 2) ≤ y → β y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  refine ⟨h, Icc (-(1 / 2)) (1 / 2) ∩ {x | -τ ≤ g x}, hg.sub ((hρ.mul (hβ.comp hg)).mul
    (hg.add contDiff_const)), isClosed_Icc.inter (isClosed_le continuous_const hg.continuous),
    inter_subset_left, fun x hx => ?_, fun x hx hx' => ?_, fun x hx => ⟨hx.2, ?_⟩⟩
  · have h0 : ρ x = 0 ∨ β (g x) = 0 := by
      by_cases hxC : x ∈ C
      · refine Or.inr (hβ0 _ ?_)
        by_contra! h1
        refine hx ⟨?_, h1.le⟩
        by_contra h2
        have h3 := hgτ x (Ioo_subset_Icc_self (hCU hxC)) (by
          by_contra! h3
          exact h2 (abs_le.1 h3.le))
        linarith
      · exact Or.inl (hρ0 x hxC)
    show g x - ρ x * β (g x) * (g x + τ / 2) = g x
    rcases h0 with h0 | h0 <;> rw [h0] <;> ring
  · by_contra! h1
    refine hx' ⟨?_, h1⟩
    by_contra h2
    have h3 := hgτ x hx (by
      by_contra! h3
      exact h2 (abs_le.1 h3.le))
    linarith
  · show g x - ρ x * β (g x) * (g x + τ / 2) ∈ _
    rw [hρ1.self_of_nhdsSet x hx.1, one_mul]
    have h1 : -τ ≤ g x := hx.2
    rcases le_total (-(τ / 2)) (g x) with h2 | h2
    · rw [hβ1 _ h2]
      constructor <;> linarith
    · have h3 : 0 ≤ β (g x) := Real.smoothTransition.nonneg _
      have h4 : β (g x) ≤ 1 := Real.smoothTransition.le_one _
      constructor <;> nlinarith

/-- A piece of a surface meets a flat disk in a segment.  Close to the disk there is a parallel disk
which does not meet the part of the piece on one side of the segment, and the points of the piece
close to the segment lie closer to the first disk. -/
theorem exists_parallel_disk {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : Continuous P) {H r : ℝ} {x : ℂ}
    (hseg : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ u ∈ ball x r, P (s, 0) = discCoords (H, u))
    (hoff : ∀ q ∈ Icc (-1 : ℝ × ℝ) 1, q.2 ≠ 0 → ∀ u ∈ closedBall x r, P q ≠ discCoords (H, u))
    {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) :
    ∃ H' τ : ℝ, H' ≠ H ∧ |H' - H| < δ ∧ τ ∈ Ioo 0 m ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (∀ t ∈ Icc (-τ) 0, (discCoords.symm (P (s, t))).2 ∈ ball x r ∧
        |(P (s, t)).2.2 - H| < |H' - H| / 2) ∧
      ∀ t ∈ Icc (-τ) 1, ∀ u ∈ closedBall x r, P (s, t) ≠ discCoords (H', u) := by
  let c : ℝ × ℝ → ℝ × ℂ := fun q => discCoords.symm (P q)
  have hc : Continuous c := discCoords.symm.continuous.comp hP
  have hc0 : ∀ s ∈ Icc (-1 : ℝ) 1, (c (s, 0)).1 = H ∧ (c (s, 0)).2 ∈ ball x r := fun s hs => by
    obtain ⟨u, hu, e⟩ := hseg s hs
    have h : c (s, 0) = (H, u) := by simp only [c, e, ContinuousLinearEquiv.symm_apply_apply]
    rw [h]
    exact ⟨rfl, hu⟩
  have hcz : ∀ {q z u}, P q = discCoords (z, u) ↔ c q = (z, u) := fun {q z u} =>
    (discCoords.symm_apply_eq (x := P q) (y := (z, u))).symm
  have hswap : Continuous fun z : ℝ × ℝ => c (z.2, z.1) := hc.comp continuous_swap
  -- close to the segment the piece lies over the open disk
  obtain ⟨η, hη, hη1, hηb⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ t, |t| ≤ η → ∀ s ∈ Icc (-1 : ℝ) 1,
      (c (s, t)).2 ∈ ball x r := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (c (s, t)).2 ∈ ball x r :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
        hswap.snd.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hc0 s hs).2)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun t ht => h ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [ht.trans (min_le_left _ _)]
  -- on one side of the segment it lies on one side of the disk
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ioc 0 η,
      0 < σ * ((c (s, t)).1 - H) := by
    have h := (isPreconnected_Icc.prod isPreconnected_Ioc).mapsTo_Ioi_or_Iio
      (s := Icc (-1 : ℝ) 1 ×ˢ Ioc 0 η) (f := fun q => (c q).1) (b := H) hc.fst.continuousOn
      fun q hq e => hoff q ⟨⟨hq.1.1, (neg_one_lt_zero.trans hq.2.1).le⟩, hq.1.2, hq.2.2.trans hη1⟩
        hq.2.1.ne' (c q).2 (ball_subset_closedBall
          (hηb q.2 (by rw [abs_of_pos hq.2.1]; exact hq.2.2) q.1 hq.1)) (hcz.2 (Prod.ext e rfl))
    obtain h | h := h
    · exact ⟨1, by simp, fun s hs t ht => by simpa using h (mk_mem_prod hs ht)⟩
    · exact ⟨-1, by simp, fun s hs t ht => by simpa using h (mk_mem_prod hs ht)⟩
  -- far from the segment it misses all disks close to the given one
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ z, |z - H| < ρ → ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc η 1,
      ∀ u ∈ closedBall x r, c (s, t) ≠ (z, u) := by
    have h : ∀ᶠ z in 𝓝 H, ∀ q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc η 1) ×ˢ closedBall x r, c q.1 ≠ (z, q.2) :=
      ((isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_closedBall x r)).eventually_forall_of_forall_eventually fun q hq => by
          refine IsOpen.eventually_mem (s := {z : ℝ × (ℝ × ℝ) × ℂ | c z.2.1 ≠ (z.1, z.2.2)})
            (isOpen_ne_fun (by fun_prop) (by fun_prop)) fun e => ?_
          have h0 := hη.trans_le hq.1.2.1
          exact hoff q.1 ⟨⟨hq.1.1.1, (neg_one_lt_zero.trans h0).le⟩, hq.1.1.2, hq.1.2.2⟩ h0.ne' q.2
            hq.2 (hcz.2 e)
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ρ, hρ, fun z hz s hs t ht u hu => h hz ((s, t), u) ⟨⟨hs, ht⟩, hu⟩⟩
  obtain ⟨e, he, heδ⟩ := exists_between (lt_min hδ hρ)
  obtain ⟨heδ, heρ⟩ := lt_min_iff.1 heδ
  -- close to the segment it is close to the disk
  obtain ⟨τ, hτ, hτm, hτη, hnear⟩ : ∃ τ > 0, τ < m ∧ τ ≤ η ∧ ∀ t, |t| ≤ τ → ∀ s ∈ Icc (-1 : ℝ) 1,
      |(c (s, t)).1 - H| < e / 2 := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, |(c (s, t)).1 - H| < e / 2 :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
        refine IsOpen.eventually_mem (s := {z : ℝ × ℝ | |(c (z.2, z.1)).1 - H| < e / 2})
          (isOpen_lt (by fun_prop) continuous_const) ?_
        simp only [mem_ofPred_eq, (hc0 s hs).1, sub_self, abs_zero]
        positivity
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨τ, hτ, h'⟩ := exists_between (lt_min hε (lt_min hm hη))
    simp only [lt_min_iff] at h'
    refine ⟨τ, hτ, h'.2.1, h'.2.2.le, fun t ht => h ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt h'.1
  have hH : |H - σ * e - H| = e := by
    rw [sub_sub_cancel_left, abs_neg, abs_mul, hσ, one_mul, abs_of_pos he]
  refine ⟨H - σ * e, τ, fun h => he.ne' (by rw [← hH, h, sub_self, abs_zero]), by rwa [hH],
    ⟨hτ, hτm⟩, fun s hs => ⟨fun t ht => ?_, fun t ht u hu h => ?_⟩⟩
  · have ht' : |t| ≤ τ := abs_le.2 ⟨ht.1, ht.2.trans hτ.le⟩
    rw [hH]
    exact ⟨hηb t (ht'.trans hτη) s hs, hnear t ht' s hs⟩
  · have h' := hcz.1 h
    have h1 : (c (s, t)).1 = H - σ * e := by rw [h']
    rcases le_or_gt t 0 with h2 | h2
    · have h3 := hnear t (abs_le.2 ⟨ht.1, h2.trans hτ.le⟩) s hs
      rw [h1, hH] at h3
      linarith
    · rcases le_or_gt t η with h3 | h3
      · have h4 := hside s hs t ⟨h2, h3⟩
        rw [h1] at h4
        have h5 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
        nlinarith
      · exact hfar (H - σ * e) (by rwa [hH]) s hs t ⟨h3.le, ht.2⟩ u hu h'

end Kirby

end
