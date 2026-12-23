/-
Gluing along two cuts does not depend on their order.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Basic

/-!
# Associativity of gluing

Two cuts at different circles divide a ball into a chain of three. Gluing the middle to either
end first and then to the other gives the same marking: either both ends are pockets, and their
pushes have disjoint supports, or one end holds the other neck, and its pocket is then carried
along by a push supported inside that end.

## Main definitions and results

* `HandleCalculus.Gamma4.IsGlue.flip`
* `HandleCalculus.Gamma4.IsGlueChain`: markings glued in both orders.
* `HandleCalculus.Gamma4.exists_isGlueChain`: **associativity of gluing**.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow cutBox)

variable {c c' : Cut} {B B₁ B₂ B₁' B₂' M : Set (ℂ × ℝ)} {κ κ' : ℝ} {P Q P' Q' : Set (ℂ × ℝ)}
  {φ φ₁ φ₂ φM : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

namespace Cut

/-- Flipping twice gives the cut back. -/
theorem flip_flip (c : Cut) : c.flip.flip = c := by
  obtain ⟨f, a, s, hs, hp⟩ := c
  simp only [flip, mk.injEq, neg_neg, and_true]
  exact Diffeomorph.ext fun x => by simp [conjPlane]

/-- The wall over all standard heights is that of the flipped cut. -/
theorem wall_flip_Icc (c : Cut) : c.flip.wall (Icc (-5) 5) = c.wall (Icc (-5) 5) := by
  rw [wall_flip]
  congr 1
  ext z
  simp [and_comm, neg_le]

/-- The neck of a push is in the box. -/
theorem image_pushNeck_subset_box (hκ : 0 ≤ κ) : c.map '' pushNeck ⊆ c.box κ :=
  image_mono fun _ hp => Canon.Alexander.mem_cutBox hκ (mem_closedBall_zero_iff.1 hp.1)
    (by linarith [hp.2.1]) (by linarith [hp.2.2])

/-- Boxes are connected. -/
theorem isPreconnected_box : IsPreconnected (c.box κ) :=
  ((convex_closedBall (0 : ℂ) (1 + κ)).prod
    (convex_Icc (𝕜 := ℝ) (-5 : ℝ) 5)).isPreconnected.image _ c.map.continuous.continuousOn

/-- Off the boundary of one of the two balls and the box, the boundary is that of the other
ball. -/
theorem Divides.frontier_inter_eq (h : c.Divides B B₁ B₂) (hκ : 0 ≤ κ) {O : Set (ℂ × ℝ)}
    (hO : Disjoint O (frontier B₂ ∪ c.box κ)) : frontier B₁ ∩ O = frontier B ∩ O := by
  obtain ⟨κ'', P'', Q'', hs⟩ := h.exists_sides
  have hout : ∀ {p}, p ∈ O → p ∉ frontier B₂ ∧ p ∉ c.box κ := fun hp =>
    not_or.1 fun h' => disjoint_left.1 hO hp h'
  ext p
  refine and_congr_left fun hp => ?_
  obtain ⟨hp2, hpb⟩ := hout hp
  rw [hs.frontier_eq₁, hs.frontier_eq]
  constructor
  · rintro (hq | hq)
    · exact Or.inr hq
    · exact absurd (capAbove_subset_box hκ hq) hpb
  · rintro ((hq | hq) | hq)
    · exact absurd (hs.frontier_eq₂.symm.subset (Or.inl hq)) hp2
    · exact absurd (wall_subset_box hκ (Icc_subset_Icc (by norm_num) (by norm_num)) hq) hpb
    · exact Or.inl hq

namespace Sides

/-- The box of the upper of two cuts misses the boundary of the lower end. -/
theorem disjoint_frontier_box (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P) :
    Disjoint (frontier B₁) (c'.box κ') := by
  rw [h.frontier_eq₁, disjoint_union_left]
  refine ⟨disjoint_left.2 fun p hp hb => ?_, hd.mono_left (capAbove_subset_box h.pos.le)⟩
  have hw := h'.frontier_inter_box.subset ⟨h.frontier_eq.symm.subset (Or.inr hp), hb⟩
  exact disjoint_left.1 h.disjoint (hP hw) hp

/-- **An end holding its neck** holds the other end with its box. -/
theorem ends_of_mem (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') (hn : c.map 0 ∈ B₁) :
    B₂' ∪ c'.box κ' ⊆ interior B₁ ∧ Disjoint B₂' (c.box κ) ∧ c'.map 0 ∉ B₂' := by
  have hP₁ : P ⊆ interior B₁ := fun p hp =>
    h.divides.frontier_subset.1 hn (h.frontier_eq₂.symm.subset (Or.inl hp))
  obtain ⟨w, hw⟩ : (c'.wall (Icc (-5) 5)).Nonempty := ⟨_, (1, 0), ⟨by simp, by norm_num⟩, rfl⟩
  have hwb : w ∈ c'.box κ' := wall_subset_box h'.pos.le Subset.rfl hw
  have hb : c'.box κ' ⊆ interior B₁ :=
    (h.isBall₁.subset_interior_or_compl isPreconnected_box
      (h.disjoint_frontier_box h' hd hP).symm).resolve_right fun hc =>
        hc hwb (interior_subset (hP₁ (hP hw)))
  have hfr : frontier B₂' ⊆ interior B₁ := fun p hp => by
    rcases h'.frontier_eq₂.subset hp with hq | hq
    · exact hP₁ (h.upper_subset h' hP hQ' hq)
    · exact hb (capBelow_subset_box h'.pos.le hq)
  have hC : B₂' ⊆ interior B₁ := h.isBall₁.subset_interior h'.isBall₂ hfr
  have hq₀ : c.map (1, -5) ∈ c.wall (Icc (-5) (-2)) := ⟨_, ⟨by simp, by norm_num⟩, rfl⟩
  have hq₁ : c.map (1, -5) ∈ frontier B₁ :=
    h.frontier_eq₁.symm.subset (Or.inl (h.lower_inter_box.symm.subset hq₀).1)
  refine ⟨union_subset hC hb, ?_, fun hn' => ?_⟩
  · have hbox : Disjoint (frontier B₂') (c.box κ) :=
      (h'.flip.disjoint_frontier_box h.flip (by rw [box_flip, box_flip]; exact hd.symm)
        (by rwa [wall_flip_Icc])).mono_right (box_flip.symm.subset)
    refine disjoint_left.2 fun p hp hpb => ?_
    have hin := (h'.isBall₂.subset_interior_or_compl isPreconnected_box hbox.symm).resolve_right
      fun hc => hc hpb hp
    exact hq₁.2 (hC (interior_subset (hin (wall_subset_box h.pos.le
      (Icc_subset_Icc le_rfl (by norm_num)) hq₀))))
  · have hsub : frontier B₁' ⊆ interior B₂' :=
      h'.flip.divides.frontier_subset.1 (by rwa [map_flip_zero])
    exact hq₁.2 (hC (interior_subset (hsub (h'.frontier_eq₁.symm.subset
      (Or.inl (hQ' (wall_mono (Icc_subset_Icc le_rfl (by norm_num)) hq₀)))))))

/-- **Two ends not holding their necks** are disjoint, with their boxes. -/
theorem ends_of_notMem (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') (hn : c.map 0 ∉ B₁) (hn' : c'.map 0 ∉ B₂') :
    Disjoint (B₁ ∪ c.box κ) (B₂' ∪ c'.box κ') := by
  have key : ∀ {c c' : Cut} {B₁ B₂ B₁' B₂' : Set (ℂ × ℝ)} {κ κ' : ℝ} {P Q P' Q' : Set (ℂ × ℝ)},
      c.Sides B B₁ B₂ κ P Q → c'.Sides B B₁' B₂' κ' P' Q' → Disjoint (c.box κ) (c'.box κ') →
      c'.wall (Icc (-5) 5) ⊆ P → c.map 0 ∉ B₁ → Disjoint B₁ (c'.box κ') := by
    intro c c' B₁ B₂ B₁' B₂' κ κ' P Q P' Q' h h' hd hP hn
    obtain ⟨w, hw⟩ : (c'.wall (Icc (-5) 5)).Nonempty := ⟨_, (1, 0), ⟨by simp, by norm_num⟩, rfl⟩
    have hout : w ∈ B₁ᶜ := h.divides.frontier_subset.2 hn
      (h.frontier_eq₂.symm.subset (Or.inl (hP hw)))
    refine disjoint_left.2 fun p hp hpb => ?_
    exact (h.isBall₁.subset_interior_or_compl isPreconnected_box
      (h.disjoint_frontier_box h' hd hP).symm).elim
      (fun hi => hout (interior_subset (hi (wall_subset_box h'.pos.le Subset.rfl hw))))
      fun hc => hc hpb hp
  have hA : Disjoint B₁ (c'.box κ') := key h h' hd hP hn
  have hC : Disjoint B₂' (c.box κ) := (key h'.flip h.flip
    (by rw [box_flip, box_flip]; exact hd.symm)
    (by rwa [wall_flip_Icc]) (by rwa [map_flip_zero])).mono_right box_flip.symm.subset
  have hfrA : frontier B₂' ⊆ B₁ᶜ := fun p hp => by
    rcases h'.frontier_eq₂.subset hp with hq | hq
    · exact h.divides.frontier_subset.2 hn
        (h.frontier_eq₂.symm.subset (Or.inl (h.upper_subset h' hP hQ' hq)))
    · exact fun hp₁ => disjoint_left.1 hA hp₁ (capBelow_subset_box h'.pos.le hq)
  have hpre : IsPreconnected B₁ := by
    obtain ⟨ψ, -, rfl⟩ := h.isBall₁
    exact isPreconnected_unitBall.image _ ψ.continuous.continuousOn
  have hAC : Disjoint B₁ B₂' := by
    refine disjoint_left.2 fun p hp hp' => ?_
    rcases h'.isBall₂.subset_interior_or_compl hpre
      (disjoint_left.2 fun q hq hq' => hfrA hq' hq) with hs | hs
    · have hq₀ : c.map (1, -5) ∈ c.wall (Icc (-5) (-2)) := ⟨_, ⟨by simp, by norm_num⟩, rfl⟩
      exact disjoint_left.1 hC (interior_subset (hs (h.isBall₁.frontier_subset
        (h.frontier_eq₁.symm.subset (Or.inl (h.lower_inter_box.symm.subset hq₀).1)))))
        (wall_subset_box h.pos.le (Icc_subset_Icc le_rfl (by norm_num)) hq₀)
    · exact hs hp hp'
  exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hAC, hA⟩,
    disjoint_union_right.2 ⟨hC.symm, hd⟩⟩

end Sides

end Cut

/-- A map fixing the boundary of a ball keeps the ball. -/
theorem IsBall.image_eq_of_fixed (hB : IsBall B) {K : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hK : ∀ p ∈ frontier B, K p = p) : K '' B = B := by
  refine IsBall.eq_of_frontier_eq ?_ hB ?_
  · obtain ⟨ψ, -, rfl⟩ := hB
    rw [← image_trans]
    exact isBall_image _
  · rw [show frontier (K '' B) = K '' frontier B from (K.toHomeomorph.image_frontier B).symm,
      image_congr hK, image_id']

/-- A glued marking is glued along the flipped cut. -/
theorem IsGlue.flip (h : IsGlue c B B₁ B₂ φ₁ φ₂ φ) : IsGlue c.flip B B₂ B₁ φ₂ φ₁ φ := by
  refine ⟨h.1, h.2.symm.imp ?_ ?_⟩
  · exact fun ⟨hn, hR⟩ => ⟨by rwa [Cut.map_flip_zero], hR⟩
  · exact fun ⟨hn, hR⟩ => ⟨by rwa [Cut.map_flip_zero], by rwa [Cut.flip_flip]⟩

/-- Markings of the chain of two cuts glued in both orders. -/
def IsGlueChain (c c' : Cut) (B B₁ B₂ B₁' B₂' M : Set (ℂ × ℝ))
    (φ₁ φM φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∃ ψ ψ' φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
    IsGlue c' B₂ M B₂' φM φ₂ ψ ∧ IsGlue c B B₁ B₂ φ₁ ψ φ ∧
      IsGlue c B₁' B₁ M φ₁ φM ψ' ∧ IsGlue c' B B₁' B₂' ψ' φ₂ φ

/-- The chain read from the other end. -/
theorem IsGlueChain.flip (h : IsGlueChain c'.flip c.flip B B₂' B₁' B₂ B₁ M φ₂ φM φ₁) :
    IsGlueChain c c' B B₁ B₂ B₁' B₂' M φ₁ φM φ₂ := by
  obtain ⟨ψ, ψ', φ, h1, h2, h3, h4⟩ := h
  refine ⟨ψ', ψ, φ, ?_, ?_, ?_, ?_⟩
  · simpa only [Cut.flip_flip] using h3.flip
  · simpa only [Cut.flip_flip] using h4.flip
  · simpa only [Cut.flip_flip] using h1.flip
  · simpa only [Cut.flip_flip] using h2.flip

/-- Associativity when the lower end holds its neck. -/
theorem exists_isGlueChain_of_mem (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') (hM : c'.Divides B₂ M B₂') (hM' : c.Divides B₁' B₁ M)
    (hn : c.map 0 ∈ B₁) (hpM : IsPositive φM) (hp₂ : IsPositive φ₂)
    (hi₁ : φ₁ '' unitBall = B₁) (hiM : φM '' unitBall = M) (hi₂ : φ₂ '' unitBall = B₂') :
    IsGlueChain c c' B B₁ B₂ B₁' B₂' M φ₁ φM φ₂ := by
  obtain ⟨hin, hCb, hn'⟩ := h.ends_of_mem h' hd hP hQ' hn
  have hnM : c.map 0 ∉ M := hM'.not_mem_or.resolve_left (not_not.2 hn)
  have hnB₂ : c.map 0 ∉ B₂ := h.divides.not_mem_or.resolve_left (not_not.2 hn)
  set O := interior B₁ \ c.box κ
  have hO : IsOpen O := isOpen_interior.sdiff Cut.isCompact_box.isClosed
  have hCO : B₂' ∪ c'.box κ' ⊆ O := fun p hp => ⟨hin hp, fun hb =>
    hp.elim (fun hp => disjoint_left.1 hCb hp hb) (disjoint_left.1 hd hb)⟩
  -- the push across the upper end, supported inside the lower one
  have hsC : c'.flip.Splits B₂ B₂' M := Cut.splits_iff.2 ⟨hM.flip, by rwa [Cut.map_flip_zero]⟩
  have hsC' : c'.flip.Splits B B₂' B₁' :=
    Cut.splits_iff.2 ⟨h'.divides.flip, by rwa [Cut.map_flip_zero]⟩
  obtain ⟨RC, hRC, hRCeq, X, hX, hXfix, hX0, hX1⟩ := exists_isPush_within hsC hp₂ hi₂ hO
    (subset_union_left.trans hCO)
    ((Cut.image_pushNeck_subset_box h'.pos.le).trans
      (Cut.box_flip.subset.trans (subset_union_right.trans hCO)))
  have hRC' : IsPush c'.flip B₁' φ₂ RC := hRCeq B₁' <| by
    refine (hM'.flip.frontier_inter_eq (κ := κ) h.pos.le ?_).symm
    rw [Cut.box_flip]
    exact disjoint_union_right.2 ⟨(disjoint_interior_frontier).mono_left sdiff_subset,
      disjoint_sdiff_left⟩
  -- the push across the middle, carried along
  have hsM : c.flip.Splits B₁' M B₁ := Cut.splits_iff.2 ⟨hM'.flip, by rwa [Cut.map_flip_zero]⟩
  obtain ⟨RM, hRM⟩ := exists_isPush hsM hpM hiM
  have hfix : ∀ t, X t '' B₁ = B₁ := fun t => h.isBall₁.image_eq_of_fixed fun p hp =>
    hXfix t p fun hpO => hp.2 hpO.1
  have hRCfix : ∀ p ∈ c.box κ, RC p = p := fun p hp =>
    hX1 ▸ hXfix 1 p fun hpO => hpO.2 hp
  have hev : ∀ᶠ p in 𝓝ˢ pushNeck, RC (c.flip.map p) = c.flip.map p := by
    refine eventually_nhdsSet_iff_exists.2 ⟨ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5) 5,
      isOpen_ball.prod isOpen_Ioo, fun p hp => ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩,
      fun p hp => hRCfix _ (Cut.box_flip.subset (mem_image_of_mem _
        ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩))⟩
    · linarith [mem_closedBall_zero_iff.1 hp.1, h.pos]
    · linarith [hp.2.1]
    · linarith [hp.2.2]
  have hmap := hRM.map RC hev
  rw [show RC '' B₁ = B₁ from hX1 ▸ hfix 1] at hmap
  have hψ' : (φ₁.trans RM) '' unitBall = B₁' := by rw [image_trans, hi₁, hRM.image_eq hsM hiM]
  have hφ : ((φ₁.trans RM).trans RC) '' unitBall = B := by
    rw [image_trans, hψ', hRC'.image_eq hsC' hi₂]
  refine ⟨φM.trans RC, φ₁.trans RM, (φ₁.trans RM).trans RC, ⟨?_, .inr ⟨hn', RC, hRC, .refl _⟩⟩,
    ⟨hφ, .inr ⟨hnB₂, _, hmap, ?_⟩⟩, ⟨hψ', .inr ⟨hnM, RM, hRM, .refl _⟩⟩,
    ⟨hφ, .inr ⟨hn', RC, hRC', .refl _⟩⟩⟩
  · rw [image_trans, hiM, hRC.image_eq hsC hi₂]
  · have he : MarkingEquiv (φ₁.trans RC.symm) φ₁ := by
      have hp := MarkingEquiv.of_path (hX.symm.const_trans φ₁) fun t _ => by
        rw [image_trans, image_trans, hi₁]
        conv_lhs => rw [← hfix t, symm_image_image]
        conv_rhs => rw [← hfix 0, symm_image_image]
      refine MarkingEquiv.symm (MarkingEquiv.trans (.of_eqOn fun p _ => ?_) (hX1 ▸ hp))
      show φ₁ p = (X 0).symm (φ₁ p)
      rw [hX0]
      rfl
    exact (he.comp_left RM).comp_left RC

/-- Associativity when neither end holds its neck. -/
theorem exists_isGlueChain_of_notMem (h : c.Sides B B₁ B₂ κ P Q)
    (h' : c'.Sides B B₁' B₂' κ' P' Q') (hd : Disjoint (c.box κ) (c'.box κ'))
    (hP : c'.wall (Icc (-5) 5) ⊆ P) (hQ' : c.wall (Icc (-5) 5) ⊆ Q') (hM : c'.Divides B₂ M B₂')
    (hM' : c.Divides B₁' B₁ M) (hn : c.map 0 ∉ B₁) (hn' : c'.map 0 ∉ B₂') (hp₁ : IsPositive φ₁)
    (hp₂ : IsPositive φ₂) (hi₁ : φ₁ '' unitBall = B₁) (hiM : φM '' unitBall = M)
    (hi₂ : φ₂ '' unitBall = B₂') :
    IsGlueChain c c' B B₁ B₂ B₁' B₂' M φ₁ φM φ₂ := by
  obtain ⟨U, V, hU, hV, hUA, hVC, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (h.isBall₁.isCompact.union Cut.isCompact_box) (h'.isBall₂.isCompact.union Cut.isCompact_box)
    (h.ends_of_notMem h' hd hP hQ' hn hn')
  have hsA : c.Splits B₁' B₁ M := Cut.splits_iff.2 ⟨hM', hn⟩
  have hsC : c'.flip.Splits B₂ B₂' M := Cut.splits_iff.2 ⟨hM.flip, by rwa [Cut.map_flip_zero]⟩
  obtain ⟨RA, hRA, hRAeq, X, -, hXfix, -, hX1⟩ := exists_isPush_within hsA hp₁ hi₁ hU
    (subset_union_left.trans hUA)
    ((Cut.image_pushNeck_subset_box h.pos.le).trans (subset_union_right.trans hUA))
  obtain ⟨RC, hRC, hRCeq, Y, -, hYfix, -, hY1⟩ := exists_isPush_within hsC hp₂ hi₂ hV
    (subset_union_left.trans hVC)
    ((Cut.image_pushNeck_subset_box h'.pos.le).trans
      (Cut.box_flip.subset.trans (subset_union_right.trans hVC)))
  have hRA' : IsPush c B₂ φ₁ RA := hRAeq B₂ <| Eq.symm <| hM.frontier_inter_eq h'.pos.le <|
    hUV.mono_right ((union_subset_union_left _ h'.isBall₂.frontier_subset).trans hVC)
  have hRC' : IsPush c'.flip B₁' φ₂ RC := hRCeq B₁' <| Eq.symm <|
    hM'.flip.frontier_inter_eq (κ := κ) h.pos.le <| by
      rw [Cut.box_flip]
      exact hUV.symm.mono_right ((union_subset_union_left _ h.isBall₁.frontier_subset).trans hUA)
  have hcomm : RC.trans RA = RA.trans RC := by
    have hA : ∀ p ∉ U, RA p = p := fun p hp => hX1 ▸ hXfix 1 p hp
    have hC : ∀ p ∉ V, RC p = p := fun p hp => hY1 ▸ hYfix 1 p hp
    have hkeep : ∀ {f : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {S : Set (ℂ × ℝ)}, (∀ p ∉ S, f p = p) →
        ∀ p ∈ S, f p ∈ S := fun {f S} hf p hp => by
      by_contra hq
      exact hq ((f.injective (hf _ hq)).symm ▸ hp)
    refine Diffeomorph.ext fun p => ?_
    show RA (RC p) = RC (RA p)
    by_cases hp : p ∈ U
    · rw [hC p (disjoint_left.1 hUV hp), hC _ (disjoint_left.1 hUV (hkeep hA p hp))]
    · rw [hA p hp]
      refine hA _ fun hq => ?_
      by_cases hpV : p ∈ V
      · exact disjoint_left.1 hUV hq (hkeep hC p hpV)
      · exact hp (hC p hpV ▸ hq)
  have hψ : (φM.trans RC) '' unitBall = B₂ := by rw [image_trans, hiM, hRC.image_eq hsC hi₂]
  have hψ' : (φM.trans RA) '' unitBall = B₁' := by rw [image_trans, hiM, hRA.image_eq hsA hi₁]
  have hs : c.Splits B B₁ B₂ := Cut.splits_iff.2 ⟨h.divides, hn⟩
  have hφ : ((φM.trans RC).trans RA) '' unitBall = B := by
    rw [image_trans, hψ, hRA'.image_eq hs hi₁]
  refine ⟨φM.trans RC, φM.trans RA, (φM.trans RC).trans RA,
    ⟨hψ, .inr ⟨hn', RC, hRC, .refl _⟩⟩, ⟨hφ, .inl ⟨hn, RA, hRA', .refl _⟩⟩,
    ⟨hψ', .inl ⟨hn, RA, hRA, .refl _⟩⟩, ⟨hφ, .inr ⟨hn', RC, hRC', ?_⟩⟩⟩
  refine .of_eqOn fun p _ => ?_
  exact (congrArg (fun f : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) => f (φM p)) hcomm).symm

/-- **Associativity of gluing** along a chain of two cuts. -/
theorem exists_isGlueChain (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') (hM : c'.Divides B₂ M B₂') (hM' : c.Divides B₁' B₁ M)
    (hp₁ : IsPositive φ₁) (hpM : IsPositive φM) (hp₂ : IsPositive φ₂)
    (hi₁ : φ₁ '' unitBall = B₁) (hiM : φM '' unitBall = M) (hi₂ : φ₂ '' unitBall = B₂') :
    IsGlueChain c c' B B₁ B₂ B₁' B₂' M φ₁ φM φ₂ := by
  by_cases hn : c.map 0 ∈ B₁
  · exact exists_isGlueChain_of_mem h h' hd hP hQ' hM hM' hn hpM hp₂ hi₁ hiM hi₂
  by_cases hn' : c'.map 0 ∈ B₂'
  · exact IsGlueChain.flip (exists_isGlueChain_of_mem h'.flip h.flip
      (by rw [Cut.box_flip, Cut.box_flip]; exact hd.symm) (by rwa [Cut.wall_flip_Icc])
      (by rwa [Cut.wall_flip_Icc]) hM'.flip hM.flip (by rwa [Cut.map_flip_zero]) hpM hp₁ hi₂ hiM
      hi₁)
  exact exists_isGlueChain_of_notMem h h' hd hP hQ' hM hM' hn hn' hp₁ hp₂ hi₁ hiM hi₂

end HandleCalculus.Gamma4

end
