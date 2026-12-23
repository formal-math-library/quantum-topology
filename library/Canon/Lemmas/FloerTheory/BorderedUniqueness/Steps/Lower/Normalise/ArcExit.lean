/-
The place where a glued arc leaves the right piece for good.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.PieceMap

/-!
# The exit of an arc

When the part of an arc of the right piece in the closure of the chart at the puncture is
connected, the glued arc, followed from a point off the fixed side towards the neck, stays there
once it has entered the fixed side: a piece between two points off it would cut that part.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_arc_exit`: the exit.
-/

open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {K : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- A point of an arc outside the open disc of radius `1/2` whose image is no neck point of radius
`1/8` is outside the closed disc. -/
theorem notMem_closedBall_of_ne_neckPoint {l : Fin (2 * 1)} {x : H.Surface}
    (hx : x ∈ range (H.arc l)) (hd : x ∉ H.endChart.symm '' ball 0 (1 / 2))
    (hne : ∀ q, W.reverse.matching q = l → right L H x ≠ neckPoint L H q (1 / 8)) :
    x ∉ H.endChart.symm '' closedBall 0 (1 / 2) := by
  rintro ⟨z, hz, rfl⟩
  have hz' : ‖z‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hz)
    (not_lt.1 fun h => hd ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
  have ht : z ∈ H.endChart.target := mem_endChart_target H (hz'.trans_lt (by norm_num))
  obtain ⟨q, hq, -, he⟩ := exists_rayPoint H hx (H.endChart.map_target ht)
    fun h => hd (h.symm ▸ puncture_mem H (by norm_num))
  rw [H.endChart.right_inv ht, hz'] at he
  refine hne q.rev (show W.matching q.rev.rev = l by rwa [Fin.rev_rev]) ?_
  rw [neckPoint_eq_right L H q.rev ⟨by norm_num, by norm_num⟩, Fin.rev_rev, he]
  norm_num

/-- A point of a glued arc on the right side that is no neck point of radius in `[1/8, 1/4]` is a
point of the arc outside the closed disc of radius `1/2`. -/
theorem exists_arc_point_of_mem_rightPart {l : Fin (2 * 1)} {p : GluedSurface L H}
    (hp : p ∈ gluedArc L H l) (hR : p ∈ rightPart L H)
    (hne : ∀ q, W.reverse.matching q = l → ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 4),
      neckPoint L H q r ≠ p) :
    ∃ x ∈ range (H.arc l), x ∉ H.endChart.symm '' closedBall 0 (1 / 2) ∧
      x ∈ (right L H).source ∧ right L H x = p := by
  rcases (mem_gluedArc_iff L H l p).1 hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨q, hq, r, hr, rfl⟩
  · exact absurd hR (disjoint_left.1 (disjoint_leftPart_rightPart L H)
      ⟨x, notMem_disc_of_ball (by norm_num) hx.2, rfl⟩)
  · exact ⟨x, hx.1, notMem_closedBall_of_ne_neckPoint hx.1 hx.2
      (fun q hq h => hne q hq _ ⟨le_rfl, by norm_num⟩ h.symm), mem_piece' L H hx.2, rfl⟩
  · rcases le_or_gt r (1 / 4) with h | h
    · exact absurd rfl (hne q hq r ⟨hr.1.le, h⟩)
    · refine absurd hR (disjoint_left.1 (disjoint_leftPart_rightPart L H) ⟨_, fun h' => ?_, rfl⟩)
      have hn := norm_neck L H q (show (0 : ℝ) < r by linarith [hr.1])
      rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h'
      linarith

/-- **The exit of an arc.** -/
theorem exists_arc_exit (hG : IsNeckBands L H K G) (l : Fin (2 * 1))
    (hpre : IsPreconnected (range (H.arc l) ∩ closure H.endChart.source)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo π (2 * π)) (h0 : G (arcPlace L H l) (u₀, 0) ∉ fixedSide L H) :
    ∃ u₁ ∈ Ioc u₀ (2 * π), (∀ u ∈ Ico u₀ u₁, G (arcPlace L H l) (u, 0) ∉ fixedSide L H) ∧
      ∀ u ∈ Icc u₁ (2 * π), G (arcPlace L H l) (u, 0) ∈ fixedSide L H := by
  set g : ℝ → GluedSurface L H := fun u => G (arcPlace L H l) (u, 0)
  set F := fixedSide L H
  have hband := hG.bands.isBand (arcPlace L H l)
  have hgc : Continuous g := hband.contMDiff.continuous.comp (by fun_prop)
  have hper : Periodic g (2 * π) := fun u => hband.periodic u 0
  have hF : IsClosed F := Glue.isClosed_fixedSide L H
  have hrange : range g = gluedArc L H l := by
    rw [show range g = _ from hG.core (arcPlace L H l), arcPlace, Equiv.apply_symm_apply]
    exact range_gluedArcCircle L H l
  obtain ⟨q, -, hq0, -⟩ := hG.crossing l
  have h2π : g (2 * π) ∈ F := by
    rw [show g (2 * π) = g 0 from hper.eq, show g 0 = _ from hq0]
    exact Glue.neckPoint_mem_fixedSide ⟨by norm_num, by norm_num⟩
  obtain ⟨hu₁, hfirst⟩ : sInf (Icc u₀ (2 * π) ∩ g ⁻¹' F) ∈ Icc u₀ (2 * π) ∩ g ⁻¹' F ∧
      ∀ u ∈ Icc u₀ (2 * π) ∩ g ⁻¹' F, sInf (Icc u₀ (2 * π) ∩ g ⁻¹' F) ≤ u :=
    ⟨(isClosed_Icc.inter (hF.preimage hgc)).csInf_mem ⟨2 * π, ⟨hu₀.2.le, le_rfl⟩, h2π⟩
      (bddBelow_Icc.mono inter_subset_left),
      fun u hu => csInf_le (bddBelow_Icc.mono inter_subset_left) hu⟩
  set u₁ := sInf (Icc u₀ (2 * π) ∩ g ⁻¹' F)
  refine ⟨u₁, ⟨hu₁.1.1.lt_of_ne fun h => h0 (h ▸ hu₁.2), hu₁.1.2⟩,
    fun u hu h => absurd (hfirst u ⟨⟨hu.1, hu.2.le.trans hu₁.1.2⟩, h⟩) hu.2.not_ge, fun v hv => ?_⟩
  by_contra hvF
  have hu₀v : u₀ ≤ v := hu₁.1.1.trans hv.1
  have hv2 : v < 2 * π := hv.2.lt_of_ne fun h => hvF (h ▸ h2π)
  have hwindow : ∀ u ∈ Icc u₀ v, u ∈ Ioo π (2 * π) := fun u hu =>
    ⟨hu₀.1.trans_le hu.1, hu.2.trans_lt hv2⟩
  -- the rest of the circle meets the window only off the fixed side
  set B₁ := g '' Icc u₀ v
  set B₂ := g '' Icc v (u₀ + 2 * π)
  have hB₁ : IsClosed B₁ := (isCompact_Icc.image hgc).isClosed
  have hB₂ : IsClosed B₂ := (isCompact_Icc.image hgc).isClosed
  have hcover : gluedArc L H l ⊆ B₁ ∪ B₂ := by
    rw [← hrange]
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw, hgw⟩ := hper.exists_mem_Ico Real.two_pi_pos u u₀
    rcases le_total w v with h | h
    · exact .inl ⟨w, ⟨hw.1, h⟩, hgw.symm⟩
    · exact .inr ⟨w, ⟨h, hw.2.le⟩, hgw.symm⟩
  have hboth : ∀ p ∈ B₁, p ∈ B₂ → p ∉ F := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain ⟨-, n, hn⟩ := hband.injective (b, 0) (a, 0) (by simp) (by simp) hab
    simp only at hn
    rcases eq_or_lt_of_le hb.2 with rfl | hlt
    · rw [← hab, show g (u₀ + 2 * π) = g u₀ from hper u₀]
      exact h0
    · have hn0 : (n : ℝ) * (2 * π) ∈ Ico 0 (2 * π) :=
        ⟨by linarith [hb.1, ha.2], by linarith [ha.1]⟩
      have h1 : (0 : ℤ) ≤ n := by
        exact_mod_cast nonneg_of_mul_nonneg_left hn0.1 Real.two_pi_pos
      have h2 : n < 1 := by
        have := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hn0.2
        exact_mod_cast this
      obtain rfl : n = 0 := by omega
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hn
      rw [show a = v by linarith [ha.2, hb.1]]
      exact hvF
  -- no neck point of radius in `[1/8, 1/4]` lies in the window
  have hneck : ∀ q, W.reverse.matching q = l → ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 4),
      ∀ u ∈ Icc u₀ v, neckPoint L H q r ≠ g u := by
    intro q' hq' r hr u hu he
    set S := neckPoint L H q' '' Icc (1 / 8 : ℝ) (1 / 4)
    have hS : IsPreconnected S := isPreconnected_Icc.image _ fun s hs =>
      ((neck_regular L H q' (η := fun x => x) (t := s) contDiffAt_id (by simp)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.continuousAt).continuousWithinAt
    have hSF : S ⊆ F := image_subset_iff.2 fun s hs =>
      Glue.neckPoint_mem_fixedSide ⟨hs.1, by linarith [hs.2]⟩
    have hSc : S ⊆ B₁ ∪ B₂ := image_subset_iff.2 fun s hs => hcover
      (show neckPoint L H q' s ∈ gluedArc L H l from
        .inr ⟨q', hq', s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩)
    have hquarter : neckPoint L H q' (1 / 4) ∈ S :=
      mem_image_of_mem _ ⟨by norm_num, le_rfl⟩
    obtain ⟨p, hp, hp1, hp2⟩ := isPreconnected_closed_iff.1 hS B₁ B₂ hB₁ hB₂ hSc
      ⟨_, mem_image_of_mem _ hr, u, hu, he.symm⟩
      ⟨_, hquarter, (hSc hquarter).resolve_left fun ⟨w, hw, hwe⟩ =>
        (neckPoint_notMem_parts L H q').2 (hwe ▸ hG.mem_rightPart l w (hwindow w hw))⟩
    exact hboth p hp1 hp2 (hSF hp)
  have hpoint : ∀ u ∈ Icc u₀ v, ∃ x ∈ range (H.arc l),
      x ∉ H.endChart.symm '' closedBall 0 (1 / 2) ∧ x ∈ (right L H).source ∧
        right L H x = g u := fun u hu =>
    exists_arc_point_of_mem_rightPart (hrange ▸ mem_range_self u)
      (hG.mem_rightPart l u (hwindow u hu)) fun q' hq' r hr => hneck q' hq' r hr u hu
  -- the window cuts the arc in the closure of the chart
  set Y := (right L H).symm '' B₁
  have hY : IsClosed Y := ((isCompact_Icc.image hgc).image_of_continuousOn
    ((right L H).continuousOn_symm.mono (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨x, -, -, hxs, hxe⟩ := hpoint u hu
      exact hxe ▸ (right L H).map_source hxs))).isClosed
  have hYmem : ∀ u ∈ Icc u₀ v, ∀ x ∈ (right L H).source, right L H x = g u → x ∈ Y :=
    fun u hu x hxs hxe => ⟨g u, mem_image_of_mem g hu, by rw [← hxe, (right L H).left_inv hxs]⟩
  set U := ((right L H).source ∩ right L H ⁻¹' B₂ᶜ) ∩
    (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ
  have hU : IsOpen U := ((right L H).isOpen_inter_preimage hB₂.isOpen_compl).inter
    (isCompact_disc H (by norm_num)).isClosed.isOpen_compl
  set A := range (H.arc l) ∩ closure H.endChart.source
  have hAU : ∀ x ∈ A, x ∈ U → x ∈ Y := by
    rintro x ⟨hxa, -⟩ ⟨⟨hxs, hx2⟩, hxd⟩
    have hmem : right L H x ∈ gluedArc L H l := (mem_gluedArc_iff L H l _).2
      (.inr (.inl ⟨x, ⟨hxa, fun h => hxd (image_mono ball_subset_closedBall h)⟩, rfl⟩))
    obtain ⟨u, hu, hue⟩ := (hcover hmem).resolve_right hx2
    exact hYmem u hu x hxs hue.symm
  have hAY : ∀ x ∈ A, x ∈ Y → x ∈ U := by
    rintro x ⟨-, hxc⟩ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨x, -, hxd, hxs, hxe⟩ := hpoint u hu
    rw [← hxe, (right L H).left_inv hxs] at hxc ⊢
    exact ⟨⟨hxs, fun h => hboth _ ⟨u, hu, hxe.symm⟩ h (right_mem_fixedSide hxs hxc)⟩, hxd⟩
  obtain ⟨x₁, hx₁a, -, hx₁s, hx₁e⟩ := hpoint u₁ ⟨hu₁.1.1, hv.1⟩
  have hx₁ : x₁ ∈ A ∧ x₁ ∈ U := by
    have h : x₁ ∈ A := ⟨hx₁a, by_contra fun h =>
      right_notMem_fixedSide (L := L) h (hx₁e ▸ hu₁.2)⟩
    exact ⟨h, hAY _ h (hYmem u₁ ⟨hu₁.1.1, hv.1⟩ x₁ hx₁s hx₁e)⟩
  have hp : H.puncture ∈ A ∧ H.puncture ∉ Y := by
    have h : H.puncture ∈ A := ⟨⟨1, (H.arc_spec.1 l).2.1⟩, subset_closure H.endChart_spec.1⟩
    exact ⟨h, fun hY' => (hAY _ h hY').2
      (image_mono ball_subset_closedBall (puncture_mem H (by norm_num)))⟩
  obtain ⟨x, hxA, hxU, hxY⟩ := hpre U Yᶜ hU hY.isOpen_compl
    (fun x hx => (em (x ∈ Y)).imp (hAY x hx) id) ⟨x₁, hx₁⟩ ⟨_, hp⟩
  exact hxY (hAU x hxA hxU)

end FloerTheory.BorderedUniqueness.Lower

end
