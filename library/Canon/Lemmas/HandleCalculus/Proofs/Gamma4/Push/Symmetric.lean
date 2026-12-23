/-
Pushing either of two balls across the other gives the same marking.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Exists

/-!
# Symmetry of pushes

When both balls of a cut lie off the neck either may serve as the pocket. One chart then sees the
two of them as pucks on either side of the neck, both pushes become the stretch of one puck along
the capsule through the neck, and the flip of the capsule does not change classes. So the two
pushes give equivalent markings of the whole ball.

## Main results

* `HandleCalculus.Gamma4.exists_doubleChart`
* `HandleCalculus.Gamma4.IsPush.markingEquiv_symmetric`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (capProfile cylinder capAbove capBelow cutBox)

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)}

/-- A model push carries the capsule above the neck onto the one through it. -/
theorem IsPushModel.image_capsule {χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hχ : IsPushModel χ) :
    χ '' capsule 2 3 = capsule (-3) 3 := by
  have h := hχ.markingEquiv_capsuleMap.image_eq
  rwa [image_trans, image_capsuleMap, image_capsuleMap] at h

/-- In the region the boundary of the capsule above the neck is the wall. -/
theorem frontier_capsule_inter_pushRegion :
    frontier (capsule 2 3) ∩ pushRegion = pushWall ∩ pushRegion := by
  rw [frontier_capsule (by norm_num)]
  ext p
  refine and_congr_left fun hp => ⟨?_, ?_⟩
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.1⟩
    · linarith [(Canon.Alexander.mem_capAbove_bounds h).1.1, hp.2.2]
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h.1, h.2, by linarith [hp.2.2]⟩)

/-- A pocket has clear charts of its class, down the lengthened neck. -/
theorem exists_isPushChart_clear (hs : c.Splits B B₁ B₂) {φ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hφ₁ : IsPositive φ₁) (hi : φ₁ '' unitBall = B₁) {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hG : IsPuck G) : ∃ Ψ, IsPushChart c B₁ Ψ ∧ IsClearOn B₂ Ψ ∧
      (∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2)), Ψ p = c.map p) ∧
      MarkingEquiv (G.trans Ψ) φ₁ := by
  obtain ⟨Ψ₀, hΨ₀, hlong, hm⟩ := exists_isPushChart hs hφ₁ hi hG
  obtain ⟨N, hN, hKN, hΨN⟩ := eventually_nhdsSet_iff_exists.1 hΨ₀.eventually_eq
  obtain ⟨O, hO, hBO, hOw⟩ :=
    exists_clear_nhd hs (.const Ψ₀) (fun _ _ => hΨ₀) hN hKN fun _ _ => hΨN
  obtain ⟨S, -, ⟨U, hU, hBU, hSU⟩, hSw, -, -, hS1⟩ := exists_regionSqueeze hO hBO
  have hch := hΨ₀.squeeze hU hBU (hSU 1)
  have hsub : closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2) ⊆ U := fun p hp => hBU <|
    mem_pushBody (by linarith [hp.2.1]) hp.2.2 <| by
      rw [bodyProfile_eq_one (by linarith [hp.2.1]), sq_le_one_iff₀ (norm_nonneg _)]
      exact mem_closedBall_zero_iff.1 hp.1
  refine ⟨(S 1).trans Ψ₀, hch, hch.isClearOn_squeeze hs (hSw 1) fun p hp hf =>
    hOw 0 (left_mem_Icc.2 zero_le_one) _ (hS1 hp) hf, ?_,
    (MarkingEquiv.of_eqOn fun u hu => ?_).trans hm⟩
  · filter_upwards [hlong, hU.mem_nhdsSet.2 hsub] with p hp hp'
    show Ψ₀ (S 1 p) = c.map p
    rw [hSU 1 p hp', hp]
  · show Ψ₀ (S 1 (G u)) = Ψ₀ (G u)
    rw [hSU 1 _ (hBU (Or.inr (hG.2.2 ▸ mem_image_of_mem G hu)))]

/-- **One chart sees two balls off the neck as pucks on either side of it.** -/
theorem exists_doubleChart (h : c.Divides B B₁ B₂) (h₁ : c.map 0 ∉ B₁) (h₂ : c.map 0 ∉ B₂)
    {φ₁ φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ₁ : IsPositive φ₁) (hφ₂ : IsPositive φ₂)
    (hi₁ : φ₁ '' unitBall = B₁) (hi₂ : φ₂ '' unitBall = B₂) :
    ∃ Ψ, IsPushChart c B₁ Ψ ∧ IsClearOn B₂ Ψ ∧ IsPushChart c.flip B₂ (flipSpace.trans Ψ) ∧
      IsClearOn B₁ (flipSpace.trans Ψ) ∧
      MarkingEquiv ((capsuleMap (-3) (-2) (by norm_num)).trans Ψ) φ₁ ∧
      MarkingEquiv ((capsuleMap (-3) (-2) (by norm_num)).trans (flipSpace.trans Ψ)) φ₂ := by
  have hs : c.Splits B B₁ B₂ := Cut.splits_iff.2 ⟨h, h₁⟩
  have hs' : c.flip.Splits B B₂ B₁ :=
    Cut.splits_iff.2 ⟨h.flip, by rwa [Cut.map_flip_zero]⟩
  obtain ⟨χ, hχ⟩ := exists_isPushModel
  set G := capsuleMap (-3) (-2) (by norm_num : (-3 : ℝ) ≤ -2)
  have hG : IsPuck G := isPuck_capsuleMap
  obtain ⟨Ψ₁, hch₁, hcl₁, hlong₁, hm₁⟩ := exists_isPushChart_clear hs hφ₁ hi₁ hG
  obtain ⟨Ψ₂, hch₂, -, hlong₂, hm₂⟩ := exists_isPushChart_clear hs' hφ₂ hi₂ hG
  set R := pushBy Ψ₁ χ
  set Ψ := (χ.symm.trans (flipSpace.trans Ψ₂)).trans R
  -- it is the first chart from the bottom of the puck to the top of the neck
  have hflip : MapsTo flipSpace (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2))
      (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2)) := fun p hp => by
    refine ⟨?_, by show -5 / 2 ≤ -p.2; linarith [hp.2.2], by show -p.2 ≤ 5 / 2; linarith [hp.2.1]⟩
    simpa [Cut.flipPoint, Cut.conjPlane] using hp.1
  obtain ⟨N, hN, hKN, hNe⟩ := eventually_nhdsSet_iff_exists.1
    (hlong₁.and ((flipSpace.continuous.tendsto_nhdsSet hflip).eventually hlong₂))
  have hagree : ∀ y ∈ χ '' N, Ψ y = Ψ₁ y := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e1, e2⟩ := hNe w hw
    show R (Ψ₂ (flipSpace (χ.symm (χ w)))) = Ψ₁ (χ w)
    rw [χ.symm_apply_apply, e2, Cut.map_flip, flipSpace_apply, Cut.flipPoint_flipPoint, ← e1]
    exact pushBy_apply Ψ₁ χ w
  have hback : closedBall (0 : ℂ) 1 ×ˢ Icc (-4 : ℝ) (5 / 2) ⊆ χ '' N := fun y hy => by
    obtain ⟨⟨x, z⟩, rfl⟩ : ∃ w, χ w = y := χ.surjective y
    have hx : ‖x‖ ≤ 1 := by
      have := hy.1
      rwa [hχ.1, mem_closedBall_zero_iff] at this
    have hlow : (χ (x, 1)).2 = -4 := by
      rw [hχ.2.2.2 (x, 1) hx ⟨le_rfl, by norm_num⟩]
      norm_num
    have htop : (χ (x, 5 / 2)).2 = 5 / 2 := by
      rw [hχ.2.2.1 (x, 5 / 2) fun hm => (lt_irrefl _ hm.2.2)]
    have hz1 : 1 ≤ z := (hχ.2.1 x).le_iff_le.1 (show (χ (x, 1)).2 ≤ _ by
      rw [hlow]
      exact hy.2.1)
    have hz2 : z ≤ 5 / 2 := (hχ.2.1 x).le_iff_le.1 (show _ ≤ (χ (x, 5 / 2)).2 by
      rw [htop]
      exact hy.2.2)
    exact mem_image_of_mem χ (hKN ⟨mem_closedBall_zero_iff.2 hx, by linarith, hz2⟩)
  have hNo : IsOpen (χ '' N) := χ.toHomeomorph.isOpenMap N hN
  have hlongΨ : ∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2)),
      Ψ p = c.map p := by
    filter_upwards [hlong₁, hNo.mem_nhdsSet.2
      ((prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl)).trans hback)] with p hp hp'
    rw [hagree p hp', hp]
  have hpuck : EqOn Ψ Ψ₁ puckBall := fun p hp => by
    refine hagree p (hback ⟨?_, hp.1.1, by linarith [hp.1.2]⟩)
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
    obtain ⟨-, -, hn⟩ := of_mem_pushBody (Or.inr hp)
    exact hn.trans (Canon.Alexander.capProfile_le_one _)
  have himg₁ : Ψ '' puckBall = B₁ := (image_congr hpuck).trans hch₁.image_puck
  have hΨ : IsPushChart c B₁ Ψ := ⟨hlongΨ.filter_mono (nhdsSet_mono
    (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl))), himg₁⟩
  have hFpuck : flipSpace '' puckBall = capsule 2 3 := by
    rw [← capsule_eq_puckBall, image_flipSpace_capsule]
    norm_num
  -- the whole ball is the capsule through the neck, the other ball the one above it
  have himg : Ψ '' capsule (-3) 3 = B := by
    rw [← hχ.image_capsule, ← hFpuck]
    show ((χ.symm.trans (flipSpace.trans Ψ₂)).trans R) '' (χ '' (flipSpace '' puckBall)) = B
    rw [image_trans, image_trans, image_trans, ← image_comp χ.symm χ,
      show (χ.symm : ℂ × ℝ → ℂ × ℝ) ∘ χ = id from funext χ.symm_apply_apply, image_id,
      ← image_comp flipSpace flipSpace,
      show (flipSpace : ℂ × ℝ → ℂ × ℝ) ∘ flipSpace = id from funext Cut.flipPoint_flipPoint,
      image_id, hch₂.image_puck]
    exact hch₁.pushBy_image hs hcl₁ hχ
  have himg₂ : Ψ '' capsule 2 3 = B₂ := by
    have hball : IsBall (Ψ '' capsule 2 3) := by
      rw [← image_capsuleMap (by norm_num : (2 : ℝ) ≤ 3), ← image_trans]
      exact isBall_image _
    refine hball.eq_of_frontier_eq (hi₂ ▸ isBall_image φ₂) ?_
    have hfr : ∀ S : Set (ℂ × ℝ), frontier (Ψ '' S) = Ψ '' frontier S := fun S =>
      (Ψ.toHomeomorph.image_frontier S).symm
    have hfB : ∀ y, Ψ y ∈ frontier B ↔
        y ∈ capBelow (-3) ∪ cylinder (Icc (-3) 3) ∪ capAbove 3 := fun y => by
      rw [← himg, hfr, frontier_capsule (by norm_num)]
      exact Ψ.injective.mem_set_image
    have hfB₁ : ∀ y, Ψ y ∈ frontier B₁ ↔
        y ∈ capBelow (-3) ∪ cylinder (Icc (-3) (-2)) ∪ capAbove (-2) := fun y => by
      rw [← himg₁, hfr, frontier_puckBall]
      exact Ψ.injective.mem_set_image
    obtain ⟨-, -, hdisj⟩ := h.axis
    obtain ⟨-, -, -, κ, hκ, P, Q, -, -, -, hPb, -, e, e1, e2⟩ := id h
    obtain ⟨M, hM, hKM, hMe⟩ := eventually_nhdsSet_iff_exists.1 hlongΨ
    have hat : ∀ {y q : ℂ × ℝ}, q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2) →
        Ψ y = c.map q → y = q := fun {y q} hq hy =>
      Ψ.injective (hy.trans (hMe q (hKM hq)).symm)
    have hlongcap : ∀ {q : ℂ × ℝ}, q ∈ capBelow 2 →
        q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2) := fun {q} hq => by
      obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hq
      exact ⟨mem_closedBall_zero_iff.2 h2, by linarith [h1.1], by linarith [h1.2]⟩
    rw [hfr, frontier_capsule (by norm_num)]
    ext p
    obtain ⟨y, rfl⟩ : ∃ y, Ψ y = p := Ψ.surjective p
    obtain ⟨q, hq⟩ : ∃ q, c.map q = Ψ y := c.map.surjective _
    refine Ψ.injective.mem_set_image.trans ?_
    rw [← hq,
      show c.map q ∈ frontier B₂ ↔ q ∈ P ∪ capBelow 2 from Set.ext_iff.1 e2 q]
    constructor
    · intro hy
      rcases hy with (hy | hy) | hy
      · have hyq : y = q :=
          c.map.injective ((hMe y (hKM (hlongcap hy))).symm.trans hq.symm)
        exact Or.inr (hyq ▸ hy)
      all_goals
        have hy2 : 2 ≤ y.2 := by
          first
            | exact hy.2.1
            | linarith [(Canon.Alexander.mem_capAbove_bounds hy).1.1]
        have hB : c.map q ∈ frontier B := hq ▸ (hfB y).2 (by
          first
            | exact Or.inl (Or.inr ⟨hy.1, by linarith, hy.2.2⟩)
            | exact Or.inr hy)
        rcases (Set.ext_iff.1 e q).1 hB with (hP | hC) | hQ
        · exact Or.inl hP
        · have hyq : y = q := hat ⟨mem_closedBall_zero_iff.2 hC.1.le, by linarith [hC.2.1],
            by linarith [hC.2.2]⟩ hq.symm
          refine Or.inr ⟨hC.2.2, ?_⟩
          rw [hC.1, Canon.Alexander.capProfile_of_nonpos (by rw [← hyq]; linarith)]
          norm_num
        · rcases (hfB₁ y).1 (hq ▸ (Set.ext_iff.1 e1 q).2 (Or.inl hQ)) with (h3 | h3) | h3
          · linarith [(Canon.Alexander.mem_capBelow_bounds h3).1.2]
          · linarith [h3.2.2]
          · linarith [(Canon.Alexander.mem_capAbove_bounds h3).1.2]
    · rintro (hP | hcap)
      · have hy := (hfB y).1 (hq ▸ (Set.ext_iff.1 e q).2 (Or.inl (Or.inl hP)))
        have hlow : y.2 ≤ -2 → y ∈ capBelow (-3) ∪ cylinder (Icc (-3) (-2)) ∪ capAbove (-2) := by
          intro hle
          rcases hy with (hy | hy) | hy
          · exact Or.inl (Or.inl hy)
          · exact Or.inl (Or.inr ⟨hy.1, hy.2.1, hle⟩)
          · linarith [(Canon.Alexander.mem_capAbove_bounds hy).1.1]
        have hge : 2 ≤ y.2 := not_lt.1 fun hlt => by
          rcases le_or_gt y.2 (-2) with hle | hgt
          · exact disjoint_left.1 hdisj ((hfB₁ y).2 (hlow hle))
              (hq ▸ (Set.ext_iff.1 e2 q).2 (Or.inl hP))
          · have hn : ‖y.1‖ ≤ 1 := by
              rcases hy with (hy | hy) | hy
              · exact (Canon.Alexander.mem_capBelow_bounds hy).2
              · exact hy.1.le
              · exact (Canon.Alexander.mem_capAbove_bounds hy).2
            have hyq : y = q := c.map.injective
              ((hMe y (hKM ⟨mem_closedBall_zero_iff.2 hn, by linarith, by linarith⟩)).symm.trans
                hq.symm)
            have hc : q ∈ cylinder (Icc 2 5) := hPb ▸ ⟨hP, hyq ▸
              Canon.Alexander.mem_cutBox hκ.le hn (by linarith) (by linarith)⟩
            rw [← hyq] at hc
            linarith [hc.2.1]
        rcases hy with (hy | hy) | hy
        · linarith [(Canon.Alexander.mem_capBelow_bounds hy).1.2]
        · exact Or.inl (Or.inr ⟨hy.1, hge, hy.2.2⟩)
        · exact Or.inr hy
      · have hyq : y = q := hat (hlongcap hcap) hq.symm
        exact Or.inl (Or.inl (hyq ▸ hcap))
  have hinj : Injective ⇑Ψ := Ψ.injective
  have hclear : IsClearOn B₂ Ψ := by
    show Ψ ⁻¹' frontier B₂ ∩ pushRegion = _
    rw [← himg₂, show frontier (Ψ '' capsule 2 3) = Ψ '' frontier (capsule 2 3) from
      (Ψ.toHomeomorph.image_frontier _).symm, preimage_image_eq _ hinj,
      frontier_capsule_inter_pushRegion]
  have hclear' : IsClearOn B₁ (flipSpace.trans Ψ) := by
    show flipSpace.trans Ψ ⁻¹' frontier B₁ ∩ pushRegion = _
    rw [← himg₁, show frontier (Ψ '' puckBall) = Ψ '' frontier puckBall from
      (Ψ.toHomeomorph.image_frontier _).symm, Diffeomorph.coe_trans, preimage_comp,
      preimage_image_eq _ hinj, ← frontier_capsule_inter_pushRegion, ← hFpuck,
      show frontier (flipSpace '' puckBall) = flipSpace '' frontier puckBall from
      (flipSpace.toHomeomorph.image_frontier _).symm]
    show Cut.flipPoint ⁻¹' _ ∩ _ = Cut.flipPoint '' _ ∩ _
    rw [image_eq_preimage_of_inverse Cut.flipPoint_flipPoint Cut.flipPoint_flipPoint]
  have hΨ' : IsPushChart c.flip B₂ (flipSpace.trans Ψ) := by
    refine ⟨?_, by rw [image_trans, hFpuck, himg₂]⟩
    have hmaps : MapsTo flipSpace pushNeck
        (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2)) :=
      hflip.mono_left (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl))
    filter_upwards [(flipSpace.continuous.tendsto_nhdsSet hmaps).eventually hlongΨ] with p hp
    show Ψ (flipSpace p) = c.flip.map p
    rw [hp, Cut.map_flip, flipSpace_apply]
  have hcls₁ : MarkingEquiv (G.trans Ψ) φ₁ :=
    (MarkingEquiv.of_eqOn fun u hu => by
      show Ψ (G u) = Ψ₁ (G u)
      exact hpuck (hG.2.2 ▸ mem_image_of_mem G hu)).trans hm₁
  refine ⟨Ψ, hΨ, hclear, hΨ', hclear', hcls₁, ?_⟩
  -- the class on the other side: two pushes of one pocket
  set φ := (capsuleMap 2 3 (by norm_num)).trans Ψ
  have hφimg : φ '' unitBall = B₂ := by rw [image_trans, image_capsuleMap, himg₂]
  have hpush : IsPush c B₂ φ₁ (pushBy Ψ χ) :=
    ⟨Ψ, χ, G, hχ, hG, hΨ.eventually_eq, hcls₁, hclear, rfl⟩
  have hpush₁ : IsPush c B₂ φ₁ R :=
    ⟨Ψ₁, χ, G, hχ, hG, hch₁.eventually_eq, hm₁, hcl₁, rfl⟩
  have hGF : ∀ u, flipSpace (G u) = capsuleMap 2 3 (by norm_num) (flipSpace u) := fun u => by
    rw [capsuleMap_flip]
    norm_num
  have e₂ : (G.trans Ψ₂).trans R = flipSpace.trans (φ.trans (pushBy Ψ χ)) :=
    Diffeomorph.ext fun u => by
      show R (Ψ₂ (G u)) = pushBy Ψ χ (Ψ (capsuleMap 2 3 _ (flipSpace u)))
      rw [pushBy_apply, ← hGF]
      show R (Ψ₂ (G u)) = R (Ψ₂ (flipSpace (χ.symm (χ (flipSpace (G u))))))
      rw [χ.symm_apply_apply, flipSpace_apply, flipSpace_apply, Cut.flipPoint_flipPoint]
  have hR : MarkingEquiv (φ.trans R) ((G.trans Ψ₂).trans R) := by
    rw [e₂]
    exact (hpush₁.markingEquiv hpush hs hi₁ (.refl _) hφimg (.refl _)).trans
      (markingEquiv_flipSpace_trans _).symm
  have hback' : MarkingEquiv φ (G.trans Ψ₂) := by
    have := hR.comp_left R.symm
    exact ((MarkingEquiv.of_eqOn fun u _ => (R.symm_apply_apply (φ u)).symm).trans this).trans
      (.of_eqOn fun u _ => R.symm_apply_apply _)
  have e : G.trans (flipSpace.trans Ψ) = flipSpace.trans φ :=
    Diffeomorph.ext fun u => congrArg Ψ (hGF u)
  rw [e]
  exact (markingEquiv_flipSpace_trans φ).trans (hback'.trans hm₂)

/-- **Symmetry.** When both balls lie off the neck, pushing either across the other gives
equivalent markings. -/
theorem IsPush.markingEquiv_symmetric (h : c.Divides B B₁ B₂) (h₁ : c.map 0 ∉ B₁)
    (h₂ : c.map 0 ∉ B₂) {φ₁ φ₂ R R' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ₁ : IsPositive φ₁)
    (hφ₂ : IsPositive φ₂) (hi₁ : φ₁ '' unitBall = B₁) (hi₂ : φ₂ '' unitBall = B₂)
    (hR : IsPush c B₂ φ₁ R) (hR' : IsPush c.flip B₁ φ₂ R') :
    MarkingEquiv (φ₂.trans R) (φ₁.trans R') := by
  obtain ⟨Ψ, hΨ, hc, hΨ', hc', hm₁, hm₂⟩ := exists_doubleChart h h₁ h₂ hφ₁ hφ₂ hi₁ hi₂
  obtain ⟨χ, hχ⟩ := exists_isPushModel
  set G := capsuleMap (-3) (-2) (by norm_num : (-3 : ℝ) ≤ -2)
  set K := capsuleMap 2 3 (by norm_num : (2 : ℝ) ≤ 3)
  set C := capsuleMap (-3) 3 (by norm_num : (-3 : ℝ) ≤ 3)
  have hGF : ∀ u, flipSpace (G u) = K (flipSpace u) := fun u => by
    rw [capsuleMap_flip]
    norm_num
    rfl
  have hFF : ∀ u, flipSpace (flipSpace u) = u := Cut.flipPoint_flipPoint
  have hs : c.Splits B B₁ B₂ := Cut.splits_iff.2 ⟨h, h₁⟩
  have hs' : c.flip.Splits B B₂ B₁ :=
    Cut.splits_iff.2 ⟨h.flip, by rwa [Cut.map_flip_zero]⟩
  have hp : IsPush c B₂ φ₁ (pushBy Ψ χ) :=
    ⟨Ψ, χ, G, hχ, isPuck_capsuleMap, hΨ.eventually_eq, hm₁, hc, rfl⟩
  have hp' : IsPush c.flip B₁ φ₂ (pushBy (flipSpace.trans Ψ) χ) :=
    ⟨flipSpace.trans Ψ, χ, G, hχ, isPuck_capsuleMap, hΨ'.eventually_eq, hm₂, hc', rfl⟩
  have hK : MarkingEquiv (K.trans χ) C := hχ.markingEquiv_capsuleMap
  -- the first push
  have e₁ : (G.trans (flipSpace.trans Ψ)).trans (pushBy Ψ χ) =
      flipSpace.trans ((K.trans χ).trans Ψ) := Diffeomorph.ext fun u => by
    show pushBy Ψ χ (Ψ (flipSpace (G u))) = Ψ (χ (K (flipSpace u)))
    rw [pushBy_apply, hGF]
  have a₁ : MarkingEquiv (φ₂.trans R) (C.trans Ψ) := by
    refine (hR.markingEquiv hp hs hi₁ (.refl _) hi₂ hm₂.symm).trans ?_
    rw [e₁]
    exact (markingEquiv_flipSpace_trans _).trans (hK.comp_left Ψ)
  -- the second push
  have e₂ : (G.trans Ψ).trans (pushBy (flipSpace.trans Ψ) χ) =
      flipSpace.trans ((K.trans χ).trans (flipSpace.trans Ψ)) := Diffeomorph.ext fun u => by
    show pushBy (flipSpace.trans Ψ) χ (Ψ (G u)) = Ψ (flipSpace (χ (K (flipSpace u))))
    rw [← hGF, ← hFF (G u)]
    exact (pushBy_apply (flipSpace.trans Ψ) χ (flipSpace (G u))).trans (by rw [hFF]; rfl)
  have e₃ : C.trans (flipSpace.trans Ψ) = flipSpace.trans (C.trans Ψ) :=
    Diffeomorph.ext fun u => by
      show Ψ (flipSpace (C u)) = Ψ (C (flipSpace u))
      rw [capsuleMap_flip]
      norm_num
      rfl
  have a₂ : MarkingEquiv (φ₁.trans R') (C.trans Ψ) := by
    refine (hR'.markingEquiv hp' hs' hi₂ (.refl _) hi₁ hm₁.symm).trans ?_
    rw [e₂]
    refine (markingEquiv_flipSpace_trans _).trans ((hK.comp_left (flipSpace.trans Ψ)).trans ?_)
    rw [e₃]
    exact markingEquiv_flipSpace_trans _
  exact a₁.trans a₂.symm

end HandleCalculus.Gamma4

end
