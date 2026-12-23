/-
The right pieces with small charts at the puncture that carry given β-circles.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.FurtherProofs.BorderedGlue.Fingers

/-!
# Small charts at the puncture

The β-circles of a diagram are a system of its glued surface once the closure of the chart at the
puncture misses them, and the glued lower circles cross them.  Shrinking the chart keeps
provincial admissibility, since every region at the puncture reaches into the smaller disc.  The
closed disc of a shrunk chart is an end of the shrunk diagram.

## Main results

* `FurtherProofs.BorderedGlue.isRightSystem_self`: the β-circles as a system.
* `FurtherProofs.BorderedGlue.crossesLower_self`: they cross the glued lower circles.
* `FurtherProofs.BorderedGlue.isProvinciallyAdmissible_shrinkTo`: shrinking keeps
  provincial admissibility.
* `FurtherProofs.BorderedGlue.isDiscEnd_shrinkTo`: the end of a shrunk diagram.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves endDisc endDisc_subset_source ray_iff_scaled)

noncomputable section

namespace FurtherProofs.BorderedGlue

/-! ### The β-circles as a system -/

section System

variable {k : ℕ} {W : PointedMatchedCircle k}
  (L : AnalyticBorderedDiagram W.reverse) [NeZero L.genus]
  (D : AnalyticBorderedDiagram W)

omit [NeZero L.genus] in
/-- β-circles off the closure of the chart form a system. -/
theorem isRightSystem_self (h : ∀ j, Disjoint (range (D.beta j)) (closure D.endChart.source)) :
    IsRightSystem L D fun j => right L D ∘ D.beta j := by
  refine ⟨fun j => (upperCircle_spec L D).1 (.inr j), fun i j hij => ?_, ?_, ?_⟩
  · exact (upperCircle_spec L D).2 fun he => hij (Sum.inr_injective he)
  · refine disjoint_left.2 fun p hp hm => ?_
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hm
    exact hp ⟨D.beta j u, disjoint_left.1 (h j) ⟨u, rfl⟩, rfl⟩
  · have he : ∀ j, (right L D).symm ∘ (right L D ∘ D.beta j) = D.beta j := fun j =>
      funext fun u => (right L D).left_inv
        (mem_source_of_notMem_closure L D (disjoint_left.1 (h j) ⟨u, rfl⟩))
    simp only [he]
    exact D.connected.2

/-- The glued lower circles cross the β-circles of the piece. -/
theorem crossesLower_self : CrossesLower L D fun j => right L D ∘ D.beta j := by
  intro q j u t e
  have key : ∀ a b u t,
      lowerCircle L D (lowerIndex L D a) u = upperCircle L D (upperIndex L D b) t →
        (conj (velocity (lowerCircle L D (lowerIndex L D a)) u) *
          velocity (upperCircle L D (upperIndex L D b)) t).im ≠ 0 :=
    (gluedBased L D).transverse
  obtain ⟨a, rfl⟩ := (lowerIndex L D).surjective q
  have h := key a ((upperIndex L D).symm (.inr j)) u t
  rw [Equiv.apply_symm_apply] at h
  exact h e

end System

/-! ### Shrinking -/

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A region at the puncture reaches into every smaller disc of the chart. -/
theorem exists_mem_region (D : AnalyticBorderedDiagram Z) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    {a : D.Surface} (ha : a ∈ D.endChart.source \ D.alphaSet) :
    ∃ b, b ∈ D.endChart.symm '' ball 0 t ∧ b ∉ D.alphaSet ∪ D.betaSet ∧
      b ∈ connectedComponentIn (D.alphaSet ∪ D.betaSet)ᶜ a := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := D.endChart_spec
  set z := D.endChart a with hzdef
  have hz : z ∈ ball (0 : ℂ) 1 := htgt ▸ D.endChart.map_source ha.1
  set γ : ℝ → D.Surface := fun u => D.endChart.symm ((u : ℂ) * z)
  have hball : ∀ u ∈ Icc t 1, (u : ℂ) * z ∈ ball (0 : ℂ) 1 := fun u hu =>
    AnalyticBorderedDiagram.mul_mem_ball ⟨ht.1.trans_le hu.1, hu.2⟩ hz
  have hγ1 : γ 1 = a := by
    simp only [γ, Complex.ofReal_one, one_mul]
    exact D.endChart.left_inv ha.1
  have hoff : γ '' Icc t 1 ⊆ (D.alphaSet ∪ D.betaSet)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hmem
    have hu0 : 0 < u := ht.1.trans_le hu.1
    have hmemt : (u : ℂ) * z ∈ D.endChart.target := htgt ▸ hball u hu
    have hsrc := D.endChart.map_target hmemt
    rcases hmem with ((h | h) | h) | h
    · have h' := congrArg D.endChart (mem_singleton_iff.1 h)
      rw [D.endChart.right_inv hmemt, hp0, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hu0.ne')] at h'
      exact ha.2 (Or.inl (Or.inl (D.endChart.injOn ha.1 hp (hzdef ▸ h'.trans hp0.symm))))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (D.circle_spec.2.1 i).2 hi hsrc
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine ha.2 (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))
      rw [← D.endChart.left_inv ha.1, D.arc_rays i z hz]
      rcases (D.arc_rays i _ (hball u hu)).1 hi with h0 | ⟨q, hq, hq'⟩
      · exact Or.inl ((mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 hu0.ne'))
      · exact Or.inr ⟨q, hq, (ray_iff_scaled hu0 z _).2 hq'⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (D.circle_spec.1 j).2 hj hsrc
  have hγc : ContinuousOn γ (Icc t 1) :=
    D.endChart.continuousOn_symm.comp (by fun_prop) fun u hu => htgt ▸ hball u hu
  have h1 : (1 : ℝ) ∈ Icc t 1 := ⟨ht.2, le_rfl⟩
  have h2 : t ∈ Icc t 1 := ⟨le_rfl, ht.2⟩
  refine ⟨γ t, ⟨_, ?_, rfl⟩, hoff (mem_image_of_mem γ h2),
    (isPreconnected_Icc.image γ hγc).subset_connectedComponentIn ⟨1, h1, hγ1⟩ hoff
      (mem_image_of_mem γ h2)⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact mul_lt_of_lt_one_right ht.1 (mem_ball_zero_iff.1 hz)

/-- A domain constant on regions that vanishes next to the puncture in a smaller disc vanishes in
the whole chart. -/
theorem eq_zero_of_forall_small (D : AnalyticBorderedDiagram Z) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    {n : D.Surface → ℤ}
    (hreg : ∀ a ∈ univ \ (D.alphaSet ∪ D.betaSet),
      ∀ b ∈ connectedComponentIn (univ \ (D.alphaSet ∪ D.betaSet)) a, n b = n a)
    (hend : ∀ b ∈ D.endChart.symm '' ball 0 t, b ∉ D.alphaSet → n b = 0) :
    ∀ a ∈ D.endChart.source \ D.alphaSet, n a = 0 := fun a ha => by
  obtain ⟨b, hb, hboff, hba⟩ := exists_mem_region D ht ha
  have haoff : a ∉ D.alphaSet ∪ D.betaSet := connectedComponentIn_nonempty_iff.1 ⟨b, hba⟩
  rw [← hreg a ⟨mem_univ _, haoff⟩ b (compl_eq_univ_sdiff (D.alphaSet ∪ D.betaSet) ▸ hba)]
  exact hend b hb fun h => hboff (Or.inl h)

variable {H : AnalyticBorderedDiagram Z} {r s : ℝ}

/-- A shrunk diagram is provincially admissible when the diagram is. -/
theorem isProvinciallyAdmissible_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1)
    (h : H.IsProvinciallyAdmissible) : (shrinkTo H hs).IsProvinciallyAdmissible := by
  rintro n ⟨hreg, hbase, hcorner⟩ hend hpos
  have hnear : ∀ a ∈ H.endChart.source \ H.alphaSet, n a = 0 :=
    eq_zero_of_forall_small H hs hreg fun b hb hba =>
      hend b ⟨(H.shrunkChart_source hs).symm.subset hb, hba⟩
  exact h n ⟨hreg, fun a ha => hnear a (DomainFiniteness.baseRay_subset H ha), hcorner⟩ hnear hpos

/-- The closed disc of the chart. -/
theorem closure_source_shrinkTo_subset (hs : s ∈ Ioc (0 : ℝ) 1) (hs1 : s < 1) :
    closure (shrinkTo H hs).endChart.source ⊆ H.endChart.symm '' closedBall 0 s := by
  rw [show (shrinkTo H hs).endChart.source = endDisc H s from H.shrunkChart_source hs]
  refine closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono ?_)).isClosed
  rw [H.endChart_spec.2.2.1]
  exact closedBall_subset_ball hs1

/-- Each arc meets the closed disc of a small chart in its two segments, a connected set. -/
theorem isPreconnected_arc_inter_closure (hs : s ∈ Ioc (0 : ℝ) 1) (hs1 : s < 1) (i : Fin (2 * k)) :
    IsPreconnected (range ((shrinkTo H hs).arc i) ∩ closure (shrinkTo H hs).endChart.source) := by
  have htgt := H.endChart_spec.2.2.1
  have hsrc : (shrinkTo H hs).endChart.source = endDisc H s := H.shrunkChart_source hs
  show IsPreconnected (range (H.arc i) ∩ closure (shrinkTo H hs).endChart.source)
  refine isPreconnected_of_forall H.puncture fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := closure_source_shrinkTo_subset hs hs1 hy.2
  rw [mem_closedBall_zero_iff] at hz
  set γ : ℝ → H.Surface := fun u => H.endChart.symm ((u : ℂ) * z)
  have hn : ∀ u ∈ Icc (0 : ℝ) 1, ‖(u : ℂ) * z‖ = u * ‖z‖ := fun u hu => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
  have hball : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) * z ∈ ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_ball_zero_iff, hn u hu]
    exact ((mul_le_of_le_one_left (norm_nonneg z) hu.2).trans hz).trans_lt hs1
  have hγc : ContinuousOn γ (Icc 0 1) :=
    H.endChart.continuousOn_symm.comp (by fun_prop) fun u hu => htgt ▸ hball u hu
  have h0 : γ 0 = H.puncture := by
    simp only [γ, Complex.ofReal_zero, zero_mul]
    rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  have h1 : γ 1 = H.endChart.symm z := by simp [γ]
  refine ⟨γ '' Icc 0 1, subset_inter ?_ ?_, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, h1⟩, isPreconnected_Icc.image γ hγc⟩
  · rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact ⟨1, (H.arc_spec.1 i).2.1.trans h0.symm⟩
    refine (H.arc_rays i _ (hball u hu)).2 ?_
    rcases (H.arc_rays i z (mem_ball_zero_iff.2 (hz.trans_lt hs1))).1 hy.1 with hz0 | ⟨q, hq, hq'⟩
    · exact Or.inl (by rw [hz0, mul_zero])
    · exact Or.inr ⟨q, hq, (ray_iff_scaled hu0 z _).1 hq'⟩
  · rw [hsrc, ← closure_Ico zero_ne_one]
    refine (ContinuousOn.image_closure ?_).trans (closure_mono ?_)
    · rwa [closure_Ico zero_ne_one]
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [hn u (Ico_subset_Icc_self hu)]
    exact (mul_le_mul_of_nonneg_left hz hu.1).trans_lt (mul_lt_of_lt_one_left hs.1 hu.2)

/-- **Small discs miss a closed set off the puncture.** -/
theorem exists_radius_disjoint {C : Set H.Surface} (hC : IsClosed C) (hp : H.puncture ∉ C) :
    ∃ ρ > (0 : ℝ), ∀ t < ρ, Disjoint (H.endChart.symm '' closedBall 0 t) C := by
  obtain ⟨hsrc, hp0, htgt, -, -⟩ := H.endChart_spec
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hsrc]
  have hmem : H.endChart.symm ⁻¹' Cᶜ ∈ 𝓝 (0 : ℂ) :=
    (H.endChart.continuousAt_symm (htgt ▸ mem_ball_self one_pos)).preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds (h0.symm ▸ hp))
  obtain ⟨ρ, hρ, hρC⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ρ, hρ, fun t ht => disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hρC (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt ht))

/-- **The end of a shrunk diagram.** -/
theorem isDiscEnd_shrinkTo {k : ℕ} {W : PointedMatchedCircle k} {H : AnalyticBorderedDiagram W}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs1 : s < 1) :
    IsDiscEnd (shrinkTo H hs) fun z => H.endChart.symm ((s : ℂ) * z) := by
  have htgt := H.endChart_spec.2.2.1
  have hn : ∀ z : ℂ, ‖(s : ℂ) * z‖ = s * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
  have hmul : MapsTo (fun z : ℂ => (s : ℂ) * z) (closedBall 0 1) H.endChart.target := fun z hz => by
    rw [htgt, mem_ball_zero_iff, hn]
    exact (mul_le_of_le_one_right hs.1.le (mem_closedBall_zero_iff.1 hz)).trans_lt hs1
  refine ⟨H.endChart.continuousOn_symm.comp (by fun_prop) hmul, fun z hz w hw e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.1.ne')
      (H.endChart.symm.injOn (hmul hz) (hmul hw) e),
    fun z _ => (H.shrunkChart_symm_apply hs.1.ne' z).symm, ?_, fun hA => ?_⟩
  · set g : ℝ → H.Surface := fun u => H.endChart.symm ((u : ℂ))
    have hball : ∀ u ∈ Icc s ((s + 1) / 2), ((u : ℂ)) ∈ H.endChart.target := fun u hu => by
      rw [htgt, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hs.1.le.trans hu.1)]
      linarith [hu.2]
    have hg : ContinuousOn g (Icc s ((s + 1) / 2)) :=
      H.endChart.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn hball
    have hmid : s < (s + 1) / 2 := by linarith
    have h1 : H.endChart.symm ((s : ℂ) * 1) = g s := by rw [mul_one]
    show H.endChart.symm ((s : ℂ) * 1) ∈
      closure ((fun z => H.endChart.symm ((s : ℂ) * z)) '' closedBall 0 1)ᶜ
    rw [h1]
    refine closure_mono ?_ ((hg s (left_mem_Icc.2 hmid.le)).mono Ioc_subset_Icc_self
      |>.mem_closure_image (by rw [closure_Ioc hmid.ne]; exact left_mem_Icc.2 hmid.le))
    rintro _ ⟨u, hu, rfl⟩ ⟨z, hz, e⟩
    have e' := H.endChart.symm.injOn (hmul hz) (hball u (Ioc_subset_Icc_self hu)) e
    have := congrArg norm e'
    rw [hn, Complex.norm_real, Real.norm_of_nonneg (hs.1.le.trans hu.1.le)] at this
    have hle := mul_le_of_le_one_right hs.1.le (mem_closedBall_zero_iff.1 hz)
    linarith [hu.1]
  · change H.endChart.symm ((s : ℂ) * 1) ∈ H.alphaSet at hA
    rw [mul_one] at hA
    have hb : H.endChart.symm (s : ℂ) ∈ H.baseRay := ⟨s, ⟨hs.1, hs1⟩, rfl⟩
    exact (DomainFiniteness.baseRay_subset H hb).2 hA

end FurtherProofs.BorderedGlue

end
