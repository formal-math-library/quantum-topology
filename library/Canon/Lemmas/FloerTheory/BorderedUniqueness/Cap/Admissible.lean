/-
A capped piece of a provincially admissible diagram is admissible.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.ExtraCurve
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece

/-!
# Admissibility of capped pieces

A periodic domain of a capped piece is zero on the left piece and in the neck, which are in the
region of the basepoint off the glued curves.  It is periodic also with the other glued arc among
the lower circles, so its part in the right piece is a periodic domain that vanishes at the
puncture, and provincial admissibility kills it.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.isAdmissible_cappedBased`: the admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- The left piece outside the disc of radius `1/2` is outside the interior of the right core. -/
theorem left_notMem_interior_rightCore {x : L.Surface}
    (hx : x ∉ L.endChart.symm '' ball 0 (1 / 2)) : left L H x ∉ interior (rightCore L H) := by
  intro h
  obtain ⟨y, hy, he⟩ := interior_subset h
  obtain ⟨z, hz, -, rfl, rfl⟩ := (left_eq_right_iff L H (mem_piece L H hx)
    (mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy))).1 he.symm
  have h2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
  refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
  linarith

/-- The circles of a capped piece with the other glued arc are, on the right piece outside the
disc of radius `1/2`, those of the right diagram. -/
theorem right_mem_capped_iff {y : H.Surface} (hy : y ∉ H.endChart.symm '' ball 0 (1 / 2)) :
    (right L H y ∈ circleSet (cappedBased L H i).lower ∪
        range (lowerCircle L H (.inr (Fin.rev i))) ↔ y ∈ H.alphaSet) ∧
      (right L H y ∈ circleSet (cappedBased L H i).upper ↔ y ∈ H.betaSet) := by
  rw [← right_mem_lower_iff L H hy, ← right_mem_upper_iff L H (mem_piece' L H hy)]
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨_, hk⟩
    · exact mem_iUnion.2 ⟨_, h⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    obtain ⟨c, rfl⟩ := (lowerPlace_bijective L H i).2 a
    rcases c with c | c
    · rcases hc : finSumFinEquiv.symm c with u | a
      · exact .inr (by simpa [lowerPlace, hc] using ha)
      · obtain ⟨s, hs⟩ := (by simpa [lowerPlace, hc] using ha :
          right L H y ∈ range (lowerCircle L H (.inl (.inl a))))
        exact absurd hs (left_ne_right L H (alpha_notMem L a s) (mem_piece' L H hy))
    · exact .inl (mem_iUnion.2 ⟨c, ha⟩)
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inr k, hk⟩
  · obtain ⟨j | j, hj⟩ := mem_iUnion.1 h
    · obtain ⟨s, hs⟩ := hj
      exact absurd hs (left_ne_right L H (beta_notMem L j s) (mem_piece' L H hy))
    · exact mem_iUnion.2 ⟨j, hj⟩

/-- **A capped piece of a provincially admissible diagram is admissible.** -/
theorem isAdmissible_cappedBased (h : H.IsProvinciallyAdmissible) :
    (cappedBased L H i).IsAdmissible := by
  intro P hP hpos
  set A := circleSet (cappedBased L H i).lower
  set U := circleSet (cappedBased L H i).upper
  set G := circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H)
  have hclosed : ∀ a, IsClosed (range (lowerCircle L H a)) := fun a =>
    (isCompact_range ((lowerCircle_spec L H).1 a).contMDiff.continuous).isClosed
  have hA : IsClosed A := isClosed_iUnion_of_finite fun _ => hclosed _
  have hsubA : A ⊆ circleSet (lowerCircle L H) :=
    iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _
  have hsubU : U ⊆ circleSet (upperCircle L H) :=
    iUnion_subset fun k => subset_iUnion (fun a => range (upperCircle L H a)) (Sum.inr k)
  have hoff : (univ : Set (GluedSurface L H)) \ (A ∪ U) =
      offCurves (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper) :=
    (compl_eq_univ_sdiff _).symm
  have hsub : Gᶜ ⊆ univ \ (A ∪ U) := fun p hp =>
    ⟨mem_univ _, fun h => hp (h.imp (fun h => hsubA h) fun h => hsubU h)⟩
  -- outside the core
  have hbase : ∀ p ∈ univ \ (A ∪ U), p ∉ interior (rightCore L H) → P p = 0 := by
    intro p hp hK
    have hb := mem_baseRegion_cappedBased L H i (hoff ▸ hp) hK
    rw [(cappedBased L H i).baseRegion_eq rfl 0, ← hoff] at hb
    rw [hP.1 _ ⟨mem_univ _, (cappedBased L H i).w_notMem 0⟩ p hb]
    exact hP.2.1 _ ⟨0, rfl⟩
  have hneck : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 2), ∀ θ : ℝ, neckAt L H r θ ∉ G →
      P (neckAt L H r θ) = 0 := by
    intro r hr θ hθ
    obtain ⟨θ₀, hmem, hang⟩ := exists_neck_angle L H r θ
    rw [← hang] at hθ ⊢
    obtain ⟨θ', hθ'⟩ := exists_neck_path L H hr hmem fun h => hθ (.inl h)
    rw [← hP.1 _ (hsub hθ) _ (connectedComponentIn_mono _ hsub hθ')]
    exact hbase _ (hsub (connectedComponentIn_subset _ _ hθ'))
      (left_notMem_interior_rightCore L H (halfPoint_notMem L θ'))
  -- the part in the right piece
  set E := range (lowerCircle L H (.inr (Fin.rev i)))
  have hdisj : Disjoint (E ∩ U) A := disjoint_left.2 fun p hp hpA => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpA
    refine disjoint_left.1 ((lowerCircle_spec L H).2 fun e => ?_) hp.1 hk
    have h' : lowerPlace L H i (.inl (finSumFinEquiv (.inl 0))) = lowerPlace L H i (.inr k) := by
      simpa [lowerPlace] using e
    exact Sum.inl_ne_inr ((lowerPlace_bijective L H i).1 h')
  have hd : ∀ y ∉ H.endChart.symm '' ball 0 (1 / 2), y ∈ (right L H).source :=
    fun y hy => mem_piece' L H hy
  have hL := fun y hy => (right_mem_capped_iff L H i (y := y) hy).1
  have hU := fun y hy => (right_mem_capped_iff L H i (y := y) hy).2
  have hzero : ∀ r ∈ Ico (1 / 2 : ℝ) 1, P (right L H (H.endChart.symm (r : ℂ))) = 0 := by
    intro r hr
    have hs : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rw [right_real_eq_neckAt L H hs]
    have hs' : 1 / (16 * r) ∈ Ioo (1 / 16 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
      · rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
    rw [hP.1 _ ⟨mem_univ _, (cappedBased L H i).w_notMem 0⟩ _
      (connectedComponentIn_mono _ hsub (neckAt_zero_mem_component L H hs'))]
    exact hP.2.1 _ ⟨0, rfl⟩
  have hper := isPeriodicDomain_restrict H (right L H)
    (isPeriodicDomain_union hP hA (hclosed _) hdisj) hd hL hU hzero
  have hright : ∀ y ∉ H.alphaSet ∪ H.betaSet,
      right L H (radialPush H y) ∉ A ∪ E ∪ U := fun y hy => restrict_notMem H (right L H) hL hU hy
  have hnear : ∀ y ∈ H.endChart.source \ H.alphaSet,
      restrictDomain H (right L H) P y = 0 := by
    intro y hy
    have hne : y ≠ H.puncture := fun e => hy.2 (e ▸ .inl (.inl rfl))
    have hy' : y ∉ H.alphaSet ∪ H.betaSet := fun h => h.elim hy.2 fun hB => by
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hB
      exact beta_notMem H j s (hs ▸ hy.1)
    set z := H.endChart y
    have hz : 0 < ‖z‖ := norm_pos_iff.2 (chart_ne_zero H hy.1 hne)
    have hz1 : ‖z‖ < 1 :=
      mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hy.1)
    set t : ℝ := 1 / (2 * ‖z‖)
    have ht : 0 < t := by positivity
    have htz : t * ‖z‖ = 1 / 2 := by
      simp only [t]
      field_simp
    have hmem : ∀ u ∈ uIcc t 1, 0 < u ∧ (u : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le (lt_min ht one_pos) hu.1
      refine ⟨hu0, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      rcases le_max_iff.1 hu.2 with h' | h' <;> nlinarith
    have hoffu : ∀ u ∈ uIcc t 1, H.endChart.symm ((u : ℂ) * z) ∉ H.alphaSet ∪ H.betaSet := by
      intro u hu
      rw [mem_union, alphaSet_radial H z (mem_ball_zero_iff.2 hz1) (norm_pos_iff.1 hz) u
        (hmem u hu).1 (hmem u hu).2, betaSet_radial H z (mem_ball_zero_iff.2 hz1)
        (norm_pos_iff.1 hz) u (hmem u hu).1 (hmem u hu).2, H.endChart.left_inv hy.1]
      exact hy'
    have hcomp : H.endChart.symm ((t : ℂ) * z) ∈
        connectedComponentIn (univ \ (H.alphaSet ∪ H.betaSet)) y :=
      ((isPreconnected_uIcc (a := t) (b := (1 : ℝ))).image _
        (H.endChart.continuousOn_symm.comp (by fun_prop) fun u hu => mem_endChart_target H
          (mem_ball_zero_iff.1 (hmem u hu).2))).subset_connectedComponentIn
        ⟨1, right_mem_uIcc, by simp [z, H.endChart.left_inv hy.1]⟩
        (fun _ ⟨u, hu, hue⟩ => hue ▸ ⟨mem_univ _, hoffu u hu⟩) ⟨t, left_mem_uIcc, rfl⟩
    have hn : ‖(t : ℂ) * z‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, htz]
    have hout : H.endChart.symm ((t : ℂ) * z) ∉ H.endChart.symm '' ball 0 (1 / 2) := by
      rintro ⟨w, hw, hwe⟩
      rw [mem_ball_zero_iff] at hw
      rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans (by norm_num)))
        (mem_endChart_target H (hn.trans_lt (by norm_num))) hwe, hn] at hw
      exact lt_irrefl _ hw
    rw [← hper.1 y ⟨mem_univ _, hy'⟩ _ hcomp, restrictDomain, radialPush_of_notMem H hout]
    have hn8 : ‖1 / (16 * ((t : ℂ) * z))‖ = 1 / 8 := by
      rw [norm_div, norm_one, norm_mul, hn]
      norm_num
    have hat : neckAt L H (1 / 8) (Complex.arg (1 / (16 * ((t : ℂ) * z)))) =
        right L H (H.endChart.symm ((t : ℂ) * z)) := by
      rw [neckAt, ← hn8, Complex.norm_mul_exp_arg_mul_I,
        left_symm_eq_right L H (by rw [hn8]; norm_num) (by rw [hn8]; norm_num)]
      congr 2
      field_simp
    rw [← hat]
    refine hneck _ ⟨le_rfl, by norm_num⟩ _ ?_
    rw [hat, mem_union, right_mem_lower_iff L H hout, right_mem_upper_iff L H (hd _ hout)]
    exact hoffu t left_mem_uIcc
  have hz := h _ hper hnear fun y hy => hpos _ ⟨mem_univ _, fun h' =>
    hright y hy (h'.imp_left Or.inl)⟩
  -- off all the glued curves the domain is zero, so everywhere
  have hall : ∀ p ∉ G, P p = 0 := by
    intro p hp
    rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
    · exact hbase _ (hsub hp) (left_notMem_interior_rightCore L H hx)
    · have hy' : y ∉ H.alphaSet ∪ H.betaSet := fun h' => hp (h'.imp
        (right_mem_lower_iff L H hy).2 (right_mem_upper_iff L H (hd y hy)).2)
      have := hz y hy'
      rwa [restrictDomain, radialPush_of_notMem H hy] at this
    · exact hneck r (Ioo_subset_Icc_self hr) θ hp
  intro p hp
  have : LocallyConnectedSpace (GluedSurface L H) :=
    ChartedSpace.locallyConnectedSpace ℂ (GluedSurface L H)
  have hcl : IsClosed U := isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((upperCircle_spec L H).1 (Sum.inr j)).contMDiff.continuous).isClosed
  have hopen := (hA.union hcl).isOpen_compl.connectedComponentIn (x := p)
  rw [compl_eq_univ_sdiff] at hopen
  have hdense : Dense Gᶜ := by
    show Dense (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ
    rw [compl_union]
    exact (dense_compl_lower L H).inter_of_isOpen_left (dense_compl_upper L H)
      (isClosed_iUnion_of_finite hclosed).isOpen_compl
  obtain ⟨q, hqC, hqG⟩ := hdense.inter_open_nonempty _ hopen ⟨p, mem_connectedComponentIn hp⟩
  rw [← hP.1 p hp q hqC]
  exact hall q hqG

end FloerTheory.BorderedUniqueness.Cap

end
