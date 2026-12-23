/-
Right pieces of admissible glued diagrams.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FurtherProofs.BorderedGlue.Steps

/-!
# Provincially admissible pieces

A periodic domain of a bordered diagram that vanishes near the puncture extends by zero to every
glued diagram.  So the right piece of an admissible glued diagram is provincially admissible, and
this holds for the diagrams of nodes.

## Main results

* `FurtherProofs.BorderedGlue.isProvinciallyAdmissible_of_gluedBased`: the right piece.
* `FurtherProofs.BorderedGlue.IsRightNode.isProvinciallyAdmissible`: the diagrams of nodes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k} {L : AnalyticBorderedDiagram W.reverse}
  [NeZero L.genus] {H : AnalyticBorderedDiagram W}

/-- **The right piece of an admissible glued diagram** is provincially admissible. -/
theorem isProvinciallyAdmissible_of_gluedBased (h : (gluedBased L H).IsAdmissible) :
    H.IsProvinciallyAdmissible := by
  classical
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  intro n hn hnear hpos
  set A := circleSet (lowerCircle L H) with hA
  set B := circleSet (upperCircle L H) with hB
  have hAe : circleSet (gluedBased L H).lower = A := circleSet_comp _ (lowerIndex L H)
  have hBe : circleSet (gluedBased L H).upper = B := circleSet_comp _ (upperIndex L H)
  have hoff : IsOpen (A ∪ B)ᶜ := by
    rw [← hAe, ← hBe]
    exact ((isClosed_iUnion_of_finite fun i => ((gluedBased L H).isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => ((gluedBased L H).isClosed_circles i).2)).isOpen_compl
  -- the extension by zero
  set D := fun r : ℝ => H.endChart.symm '' closedBall (0 : ℂ) r with hD
  have hDc : ∀ r < 1, IsClosed (D r) := fun r hr =>
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (H.endChart.continuousOn_symm.mono (by
      rw [H.endChart_spec.2.2.1]
      exact closedBall_subset_ball hr))).isClosed
  have hDs : ∀ y ∉ D (1 / 2), y ∉ H.endChart.symm '' ball 0 (1 / 2) := fun y hy h' =>
    hy (image_mono ball_subset_closedBall h')
  have hs : ∀ y ∉ D (1 / 2), y ∈ (right L H).source := fun y hy => mem_piece' L H (hDs y hy)
  set O := right L H '' (D (1 / 2))ᶜ with hO
  have hOo : IsOpen O := (right L H).isOpen_image_of_subset_source
    (hDc _ (by norm_num)).isOpen_compl fun y hy => hs y hy
  set P : GluedSurface L H → ℤ := fun p => if p ∈ O then n ((right L H).symm p) else 0 with hP
  have hPr : ∀ y ∉ D (1 / 2), P (right L H y) = n y := fun y hy => by
    simp only [hP]
    rw [if_pos ⟨y, hy, rfl⟩, (right L H).left_inv (hs y hy)]
  have hαo : ∀ y ∉ D (1 / 2), (right L H y ∈ A ↔ y ∈ H.alphaSet) := fun y hy =>
    right_mem_lower_iff L H (hDs y hy)
  have hβo : ∀ y ∉ D (1 / 2), (right L H y ∈ B ↔ y ∈ H.betaSet) := fun y hy =>
    right_mem_upper_iff L H (hs y hy)
  -- near the other piece it vanishes
  set C := right L H '' (H.endChart.symm '' ball (0 : ℂ) (3 / 4))ᶜ with hC
  have hCc : IsClosed C := by
    have hb : IsOpen (H.endChart.symm '' ball (0 : ℂ) (3 / 4)) :=
      H.endChart.isOpen_image_symm_of_subset_target isOpen_ball fun z hz =>
        mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))
    refine (hb.isClosed_compl.isCompact.image_of_continuousOn ((right L H).continuousOn.mono
      fun y hy => hs y fun h' => hy (image_mono (closedBall_subset_ball ?_) h'))).isClosed
    norm_num
  have hCO : C ⊆ O := image_mono (compl_subset_compl.2 (image_mono
    (closedBall_subset_ball (by norm_num))))
  have hzero : ∀ p ∉ C, p ∉ A → P p = 0 := by
    intro p hp hpA
    by_cases hpO : p ∈ O
    · obtain ⟨y, hy, rfl⟩ := hpO
      obtain ⟨z, hz, rfl⟩ : y ∈ H.endChart.symm '' ball (0 : ℂ) (3 / 4) :=
        not_not.1 fun h' => hp ⟨y, h', rfl⟩
      rw [hPr _ hy]
      exact hnear _ ⟨H.endChart.map_target (mem_endChart_target H
        ((mem_ball_zero_iff.1 hz).trans (by norm_num))), fun h' => hpA ((hαo _ hy).2 h')⟩
    · exact if_neg hpO
  have hloc : ∀ p ∈ (A ∪ B)ᶜ, ∀ᶠ q in 𝓝[(A ∪ B)ᶜ] p, P p = P q := by
    intro p hp
    by_cases hpC : p ∈ C
    · obtain ⟨y, hy, rfl⟩ := hCO hpC
      have hy' : y ∈ (H.alphaSet ∪ H.betaSet)ᶜ := fun h' =>
        hp (h'.imp (hαo y hy).2 (hβo y hy).2)
      have hV := ((DomainFiniteness.isClosed_alphaSet H).union
        (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn (x := y)
      refine mem_nhdsWithin_of_mem_nhds (mem_of_superset
        (((right L H).isOpen_image_of_subset_source (hV.inter (hDc _ (by norm_num)).isOpen_compl)
          fun y hy => hs y hy.2).mem_nhds
          ⟨y, ⟨mem_connectedComponentIn hy', hy⟩, rfl⟩) ?_)
      rintro _ ⟨y', hy1, rfl⟩
      show P _ = P _
      rw [hPr y hy, hPr y' hy1.2]
      refine (hn.1 y ⟨mem_univ _, hy'⟩ y' ?_).symm
      rw [← compl_eq_univ_sdiff]
      exact hy1.1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hCc.isOpen_compl.mem_nhds hpC),
        self_mem_nhdsWithin] with q hq hq'
      rw [hzero p hpC fun h' => hp (.inl h'), hzero q hq fun h' => hq' (.inl h')]
  have hconst : ∀ p ∉ A ∪ B, ∀ q ∈ connectedComponentIn (A ∪ B)ᶜ p, P q = P p := fun p hp q hq =>
    have hsub := connectedComponentIn_subset (A ∪ B)ᶜ p
    (isPreconnected_connectedComponentIn.induction₂ (fun a b => P a = P b)
      (fun a ha => nhdsWithin_mono a hsub (hloc a (hsub ha))) (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) (mem_connectedComponentIn hp) hq).symm
  have hper : IsPeriodicDomain univ A B (range (gluedBased L H).w) P := by
    refine ⟨fun p hp q hq => hconst p hp.2 q (by rwa [← compl_eq_univ_sdiff] at hq), ?_,
      fun p hp c hc q hq => ?_⟩
    · rintro _ ⟨_, rfl⟩
      show P (gluedBasepoint L H) = 0
      have hr : (1 / 4 : ℝ) ∈ Ioo (1 / 16 : ℝ) 1 := by norm_num
      have he : gluedBasepoint L H = right L H (H.endChart.symm ((1 / 4 : ℝ) : ℂ)) := by
        rw [right_real_eq_neckAt L H hr, gluedBasepoint]
        norm_num
      refine hzero _ ?_ fun h' => neckAt_zero_notMem L H hr (.inl h')
      rw [he]
      rintro ⟨y, hy, hye⟩
      have h4 : H.endChart.symm ((1 / 4 : ℝ) : ℂ) ∈ (right L H).source := by
        rw [right_source, symm_notMem_disc_iff H (by simp; norm_num)]
        simp
        norm_num
      refine hy ⟨_, ?_, ((right L H).injOn (hs y fun h' => hy (image_mono
        (closedBall_subset_ball (by norm_num)) h')) h4 hye).symm⟩
      simp
      norm_num
    · by_cases hpO : p ∈ O
      · exact alternatingSum_eq_zero (right L H).symm hn hOo
          (by rintro _ ⟨y, hy, rfl⟩; exact (right L H).map_source (hs y hy))
          (by rintro _ ⟨y, hy, rfl⟩; rw [(right L H).left_inv (hs y hy), hαo y hy])
          (by rintro _ ⟨y, hy, rfl⟩; rw [(right L H).left_inv (hs y hy), hβo y hy]) hconst
          (fun x hx _ => if_pos hx) hp hpO hc hq
      · have h0 : IsPeriodicDomain (univ : Set (GluedSurface L H)) A B ∅ fun _ => 0 :=
          ⟨fun _ _ _ _ => rfl, fun _ h' => h'.elim, fun _ _ _ _ _ _ => by simp⟩
        exact alternatingSum_eq_zero (OpenPartialHomeomorph.refl _) h0 hCc.isOpen_compl
          (subset_univ _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hconst
          (fun x hx hx' => hzero x hx fun h' => hx' (.inl h')) hp (fun h' => hpO (hCO h')) hc hq
  have hall := h P (by rwa [hAe, hBe])
  rw [hAe, hBe] at hall
  intro y hy
  by_cases hyD : y ∈ D (1 / 2)
  · obtain ⟨z, hz, rfl⟩ := hyD
    exact hnear _ ⟨H.endChart.map_target (mem_endChart_target H
      ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))), fun h' => hy (.inl h')⟩
  · rw [← hPr y hyD]
    refine hall (fun p hp => ?_) _ ⟨mem_univ _, fun h' => hy (h'.imp (hαo y hyD).1 (hβo y hyD).1)⟩
    by_cases hpO : p ∈ O
    · obtain ⟨y', hy', rfl⟩ := hpO
      rw [hPr y' hy']
      exact hpos y' fun h' => hp.2 (h'.imp (hαo y' hy').2 (hβo y' hy').2)
    · exact (if_neg hpO).ge

/-- The diagram of a node is provincially admissible. -/
theorem IsRightNode.isProvinciallyAdmissible {Q : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Q c) :
    h.diagram.IsProvinciallyAdmissible := by
  refine isProvinciallyAdmissible_of_gluedBased (L := L)
    (FarFloer.Based.isAdmissible_of_isCircleWitness (Q := Q) ?_)
  rw [upper_gluedBased h.system h.crosses]
  exact h.witness

end FurtherProofs.BorderedGlue

end
