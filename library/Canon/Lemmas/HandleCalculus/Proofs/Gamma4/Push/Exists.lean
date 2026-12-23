/-
Pushes exist and are unique up to equivalence.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Equiv
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Puck
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.RelCap

/-!
# Existence and uniqueness of pushes

A marking of a pocket is equivalent to one which, near the cap, is a puck read in the chart of
the cut; squeezing the neck to the cap makes a chart of it. So pushes exist, also within any
neighbourhood of the pocket and the neck, and any two of them act alike on markings of the other
ball.

## Main results

* `HandleCalculus.Gamma4.exists_isPush_within`, `HandleCalculus.Gamma4.exists_isPush`
* `HandleCalculus.Gamma4.IsPush.markingEquiv`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (capProfile cylinder capAbove capBelow roundSphere)

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)}

/-- A puck carries the cap of the round ball onto the zeros of the gap in the neck, lengthened
down to `β`. -/
theorem IsPuck.image_cap {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsPuck G) {β : ℝ}
    (hβ : β ∈ Icc (-5 / 2 : ℝ) (-2)) :
    G '' (roundSphere ∩ {u | 2 / 3 * (β + 5 / 2) ≤ u.2}) =
      {p | p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2) ∧ capGap p = 0} := by
  have h := frontier_image G
  rw [hG.2.2, frontier_puckBall] at h
  ext p
  constructor
  · rintro ⟨u, ⟨hu, hu2⟩, rfl⟩
    have hz : β ≤ (G u).2 := by
      rw [hG.1]
      linarith [show 2 / 3 * (β + 5 / 2) ≤ u.2 from hu2]
    rcases h.ge ⟨u, hu, rfl⟩ with (hp | hp) | hp
    · linarith [(Canon.Alexander.mem_capBelow_bounds hp).1.2, hβ.1]
    · refine ⟨⟨mem_closedBall_zero_iff.2 hp.1.le, hz, by linarith [hp.2.2]⟩, ?_⟩
      rw [capGap, hp.1, Canon.Alexander.capProfile_of_nonpos (by linarith [hp.2.2])]
      norm_num
    · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capAbove_bounds hp
      exact ⟨⟨mem_closedBall_zero_iff.2 h2, hz, by linarith [h1.2]⟩,
        by rw [capGap, hp.2, sub_neg_eq_add, sub_self]⟩
  · rintro ⟨⟨hp1, hp2, hp3⟩, hg⟩
    have hg' : ‖p.1‖ ^ 2 = capProfile (p.2 + 2) := sub_eq_zero.1 hg
    have hfr : p ∈ capBelow (-3) ∪ cylinder (Icc (-3) (-2)) ∪ capAbove (-2) := by
      rcases le_or_gt p.2 (-2) with h2 | h2
      · refine Or.inl (Or.inr ⟨?_, by linarith [hβ.1], h2⟩)
        rwa [Canon.Alexander.capProfile_of_nonpos (by linarith),
          pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hg'
      · exact Or.inr ⟨h2.le, by rw [hg', sub_neg_eq_add]⟩
    obtain ⟨u, hu, rfl⟩ := h.le hfr
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rw [hG.1] at hp2
    show 2 / 3 * (β + 5 / 2) ≤ u.2
    linarith

/-- **Moves of the neck towards the cap**, keeping the puck and the pocket. -/
theorem exists_neckMove (hs : c.Splits B B₁ B₂) {β : ℝ} (hβ : β ∈ Icc (-5 / 2 : ℝ) (-2))
    {V : Set (ℂ × ℝ)} (hV : IsOpen V)
    (hcap : {p | p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2) ∧ capGap p = 0} ⊆ V) :
    ∃ τ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath τ ∧ (∀ p, τ 0 p = p) ∧
      MapsTo (τ 1) (closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2)) V ∧
      (∀ s, MapsTo (τ s) (closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2))
        (closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2))) ∧
      (∀ s p, τ s p ∈ puckBall ↔ p ∈ puckBall) ∧
      ∀ s p, c.map (τ s p) ∈ B₁ ↔ c.map p ∈ B₁ := by
  obtain ⟨κ, hκ, hmem⟩ := hs.mem_iff_capGap
  obtain ⟨τ, hτ, h0, h1, hin, hkeep⟩ :=
    exists_neckSqueeze hκ hβ hV fun p hp hg => hcap ⟨hp, hg⟩
  exact ⟨τ, hτ, h0, h1, hin, hkeep puckBall fun p hp => mem_puckBall_iff_capGap hp,
    hkeep (c.map ⁻¹' B₁) hmem⟩

/-- A pocket marked by a positive marking has a chart of that class, equal to the chart of the cut
also below the neck, down to height `-5 / 2`. -/
theorem exists_isPushChart (hs : c.Splits B B₁ B₂) {φ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hφ₁ : IsPositive φ₁) (hi : φ₁ '' unitBall = B₁) {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hG : IsPuck G) : ∃ Ψ, IsPushChart c B₁ Ψ ∧
      (∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2)), Ψ p = c.map p) ∧
      MarkingEquiv (G.trans Ψ) φ₁ := by
  obtain ⟨κ, hκ, hmem⟩ := hs.mem_iff_capGap
  have hU : IsOpen (neckRegion κ) := isOpen_ball.prod isOpen_Ioo
  have hβ : (-5 / 2 : ℝ) ∈ Icc (-5 / 2 : ℝ) (-2) := by constructor <;> norm_num
  have hA : G '' (roundSphere ∩ {u | (0 : ℝ) ≤ u.2}) =
      {p | p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2) ∧ capGap p = 0} := by
    rw [← hG.image_cap hβ, show (2 / 3 * (-5 / 2 + 5 / 2) : ℝ) = 0 by norm_num]
  have hGU : G '' (roundSphere ∩ {u | (0 : ℝ) ≤ u.2}) ⊆ neckRegion κ := fun p hp => by
    rw [hA] at hp
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hp
    exact ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 h1]), by linarith,
      by linarith⟩
  have hside : ∀ᶠ u in 𝓝ˢ (roundSphere ∩ {u | (0 : ℝ) ≤ u.2}),
      G.trans c.map u ∈ φ₁ '' unitBall ↔ u ∈ unitBall := by
    refine eventually_nhdsSet_iff_exists.2 ⟨G ⁻¹' neckRegion κ, hU.preimage G.continuous,
      image_subset_iff.1 hGU, fun u hu => ?_⟩
    show c.map (G u) ∈ φ₁ '' unitBall ↔ _
    rw [hi, hmem _ hu, ← mem_puckBall_iff_capGap hu, ← hG.2.2]
    exact G.injective.mem_set_image
  obtain ⟨φ₂, hm, -, hev⟩ := exists_markingEquiv_eq_near_cap (by norm_num) (by norm_num) hφ₁
    (hG.isPositive.trans c.isPositive_map) hside
  obtain ⟨N, hN, hAN, hNH⟩ := eventually_nhdsSet_iff_exists.1 hev
  set ψ := G.symm.trans φ₂
  have hψ : ψ '' puckBall = B₁ := by
    rw [image_trans, ← hG.2.2, symm_image_image, ← hm.image_eq, hi]
  obtain ⟨τ, hτ, h0, h1, -, hp, hB⟩ := exists_neckMove hs hβ (G.toHomeomorph.isOpenMap N hN)
    (hA.ge.trans (image_mono hAN))
  have hlong : ∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ Icc (-5 / 2 : ℝ) (5 / 2)),
      neckConj c (τ 1) ψ p = c.map p := by
    refine eventually_nhdsSet_iff_exists.2 ⟨τ 1 ⁻¹' (G '' N),
      (G.toHomeomorph.isOpenMap N hN).preimage (τ 1).continuous, h1, fun p hp => ?_⟩
    obtain ⟨u, hu, e⟩ := hp
    refine neckConj_apply_of_eq ?_
    rw [← e]
    show φ₂ (G.symm (G u)) = c.map (G u)
    rw [G.symm_apply_apply, hNH u hu]
    rfl
  refine ⟨neckConj c (τ 1) ψ, ⟨hlong.filter_mono (nhdsSet_mono
    (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl))),
    image_neckConj hψ (hp 1) (hB 1)⟩, hlong, ?_⟩
  · have hpath : IsDiffeoPath fun s => G.trans (neckConj c (τ s) ψ) :=
      IsDiffeoPath.const_trans G
        ((hτ.trans_const ψ).trans ((hτ.symm.const_trans c.map.symm).trans_const c.map))
    have h := MarkingEquiv.of_path hpath fun s _ => by
      rw [image_trans, image_trans, hG.2.2, image_neckConj hψ (hp s) (hB s),
        image_neckConj hψ (hp 0) (hB 0)]
    have e : G.trans (neckConj c (τ 0) ψ) = φ₂ := Diffeomorph.ext fun u => by
      have hτ0 : ∀ y, (τ 0).symm y = y := fun y => by
        conv_lhs => rw [← h0 y]
        exact (τ 0).symm_apply_apply y
      show c.map ((τ 0).symm (c.map.symm (φ₂ (G.symm (τ 0 (G u)))))) = φ₂ u
      rw [hτ0, h0, c.map.apply_symm_apply, G.symm_apply_apply]
    rw [e] at h
    exact h.symm.trans hm.symm

/-- **Pushes exist within any neighbourhood of the pocket and the neck.** Such a push serves
every other ball with the same boundary in the neighbourhood, and is joined to the identity by
paths fixing the points outside. -/
theorem exists_isPush_within (hs : c.Splits B B₁ B₂) {φ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hφ₁ : IsPositive φ₁) (hi : φ₁ '' unitBall = B₁) {O : Set (ℂ × ℝ)} (hO : IsOpen O)
    (hB₁O : B₁ ⊆ O) (hcO : c.map '' pushNeck ⊆ O) :
    ∃ R, IsPush c B₂ φ₁ R ∧
      (∀ B₂', frontier B₂' ∩ O = frontier B₂ ∩ O → IsPush c B₂' φ₁ R) ∧
      ∃ X, IsDiffeoPath X ∧ (∀ t, ∀ p ∉ O, X t p = p) ∧
        X 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ ∧ X 1 = R := by
  obtain ⟨G, hG⟩ := exists_isPuck
  obtain ⟨χ, hχ⟩ := exists_isPushModel
  obtain ⟨Ψ₀, hΨ₀, -, hm⟩ := exists_isPushChart hs hφ₁ hi hG
  obtain ⟨N, hN, hKN, hΨN⟩ := eventually_nhdsSet_iff_exists.1 hΨ₀.eventually_eq
  obtain ⟨O', hO', hBO', hOw⟩ :=
    exists_clear_nhd hs (.const Ψ₀) (fun _ _ => hΨ₀) hN hKN fun _ _ => hΨN
  have hbody : pushBody ⊆ O' ∩ Ψ₀ ⁻¹' O := subset_inter hBO' <| by
    rintro p (hp | hp)
    · show Ψ₀ p ∈ O
      rw [hΨ₀.apply_eq hp]
      exact hcO (mem_image_of_mem _ hp)
    · exact hB₁O (hΨ₀.image_puck.le (mem_image_of_mem _ hp))
  obtain ⟨S, -, ⟨U, hU, hBU, hSU⟩, hSw, -, -, hS1⟩ :=
    exists_regionSqueeze (hO'.inter (hO.preimage Ψ₀.continuous)) hbody
  set Ψ := (S 1).trans Ψ₀
  have hΨ : IsPushChart c B₁ Ψ := hΨ₀.squeeze hU hBU (hSU 1)
  have hclear : IsClearOn B₂ Ψ := hΨ.isClearOn_squeeze hs (hSw 1) fun p hp hf =>
    hOw 0 (left_mem_Icc.2 zero_le_one) _ (hS1 hp).1 hf
  have hcls : MarkingEquiv (G.trans Ψ) φ₁ := by
    refine (MarkingEquiv.of_eqOn fun u hu => ?_).trans hm
    show Ψ₀ (S 1 (G u)) = Ψ₀ (G u)
    rw [hSU 1 _ (hBU (Or.inr (hG.2.2 ▸ mem_image_of_mem G hu)))]
  have hreg : MapsTo Ψ pushRegion O := fun p hp => (hS1 hp).2
  have hpush : ∀ B₂', frontier B₂' ∩ O = frontier B₂ ∩ O →
      IsPush c B₂' φ₁ (pushBy Ψ χ) := fun B₂' he =>
    ⟨Ψ, χ, G, hχ, hG, hΨ.eventually_eq, hcls, by
      refine Eq.trans ?_ hclear
      ext p
      exact and_congr_left fun hp => ⟨fun h => (he.le ⟨h, hreg hp⟩).1,
        fun h => (he.ge ⟨h, hreg hp⟩).1⟩, rfl⟩
  obtain ⟨X, hX, hXfix, hX0, hX1⟩ := hχ.exists_path_refl
  refine ⟨pushBy Ψ χ, hpush B₂ rfl, hpush, fun t => pushBy Ψ (X t),
    (hX.const_trans Ψ.symm).trans_const Ψ, fun t p hp => ?_, Diffeomorph.ext fun p => ?_,
    congrArg (pushBy Ψ) hX1⟩
  · obtain ⟨y, rfl⟩ := Ψ.surjective p
    show pushBy Ψ (X t) (Ψ y) = Ψ y
    rw [pushBy_apply, hXfix t y fun hy => hp (hreg hy)]
  · obtain ⟨y, rfl⟩ := Ψ.surjective p
    show pushBy Ψ (X 0) (Ψ y) = Ψ y
    rw [pushBy_apply, hX0]
    rfl

/-- **Pushes exist.** -/
theorem exists_isPush (hs : c.Splits B B₁ B₂) {φ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hφ₁ : IsPositive φ₁) (hi : φ₁ '' unitBall = B₁) : ∃ R, IsPush c B₂ φ₁ R := by
  obtain ⟨R, hR, -⟩ := exists_isPush_within hs hφ₁ hi isOpen_univ (subset_univ _) (subset_univ _)
  exact ⟨R, hR⟩

/-- **Pushes are unique**: equivalent markings of the pocket and of the other ball give
equivalent markings of the whole. -/
theorem IsPush.markingEquiv {φ₁ φ₁' φ₂ φ₂' R R' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hR : IsPush c B₂ φ₁ R) (hR' : IsPush c B₂ φ₁' R') (hs : c.Splits B B₁ B₂)
    (hi : φ₁ '' unitBall = B₁) (h₁ : MarkingEquiv φ₁ φ₁') (hi₂ : φ₂ '' unitBall = B₂)
    (h₂ : MarkingEquiv φ₂ φ₂') : MarkingEquiv (φ₂.trans R) (φ₂'.trans R') := by
  refine (h₂.comp_left R).trans ?_
  have hφ : φ₂' '' unitBall = B₂ := h₂.image_eq.symm.trans hi₂
  obtain ⟨Ψ, χ, G, hch, hc, hχ, hG, hm, rfl⟩ := hR.exists_chart hi
  obtain ⟨Ψ', χ', G', hch', hc', hχ', hG', hm', rfl⟩ :=
    hR'.exists_chart (h₁.image_eq.symm.trans hi)
  have he : MarkingEquiv (G.trans Ψ) (G.trans Ψ') :=
    hm.trans (h₁.trans (hm'.symm.trans ((hG'.markingEquiv hG).comp_left Ψ')))
  have hβ : (-2 : ℝ) ∈ Icc (-5 / 2 : ℝ) (-2) := by constructor <;> norm_num
  have hA : G '' (roundSphere ∩ {u | (1 / 3 : ℝ) ≤ u.2}) =
      {p | p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) (5 / 2) ∧ capGap p = 0} := by
    rw [← hG.image_cap hβ, show (2 / 3 * (-2 + 5 / 2) : ℝ) = 1 / 3 by norm_num]
  have hmaps : MapsTo G (roundSphere ∩ {u | (1 / 3 : ℝ) ≤ u.2}) pushNeck := fun u hu =>
    (hA.le (mem_image_of_mem G hu)).1
  have hev : ∀ᶠ u in 𝓝ˢ (roundSphere ∩ {u | (1 / 3 : ℝ) ≤ u.2}),
      G.trans Ψ u = G.trans c.map u ∧ G.trans Ψ' u = G.trans c.map u :=
    (G.continuous.tendsto_nhdsSet hmaps).eventually (hch.eventually_eq.and hch'.eventually_eq)
  obtain ⟨Φ, hΦ, himg, ⟨N, hN, hAN, hΦN⟩, hΦ0, hΦ1⟩ :=
    exists_path_eq_near_cap (by norm_num) (by norm_num) he hev
  obtain ⟨τ, hτ, h0, h1, hin, hp, hB⟩ := exists_neckMove hs hβ (G.toHomeomorph.isOpenMap N hN)
    (hA.ge.trans (image_mono hAN))
  set ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => G.symm.trans (Φ t)
  have hψimg : ∀ t, ψ t '' puckBall = B₁ := fun t => by
    show G.symm.trans (Φ t) '' puckBall = B₁
    rw [image_trans, ← hG.2.2, symm_image_image, himg, image_trans, hG.2.2, hch.image_puck]
  have hτ0 : ∀ y, (τ 0).symm y = y := fun y => by
    conv_lhs => rw [← h0 y]
    exact (τ 0).symm_apply_apply y
  -- each chart is related to its moved copy
  have hmove : ∀ {e : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, IsPushChart c B₁ e →
      IsPushRelated φ₂' χ e (neckConj c (τ 1) e) ∧ IsPushChart c B₁ (neckConj c (τ 1) e) := by
    intro e hch₀
    obtain ⟨Ne, hNe, hKe, heN⟩ := eventually_nhdsSet_iff_exists.1 hch₀.eventually_eq
    obtain ⟨I, W, -, hW, hI, hKW, hIW⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 5 / 2)))
      (hNe.preimage hτ.contDiff.continuous) fun q hq => hKe (hin q.1 hq.2)
    have hWe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ W, neckConj c (τ t) e p = c.map p := fun t ht p hp' =>
      neckConj_apply_of_eq (heN _ (hIW (mk_mem_prod (hI ht) hp')))
    refine ⟨?_, eventually_nhdsSet_iff_exists.2 ⟨W, hW, hKW, hWe 1 (right_mem_Icc.2 zero_le_one)⟩,
      image_neckConj hch₀.image_puck (hp 1) (hB 1)⟩
    have e0 : neckConj c (τ 0) e = e := Diffeomorph.ext fun y => by
      show c.map ((τ 0).symm (c.map.symm (e (τ 0 y)))) = e y
      rw [hτ0, h0, c.map.apply_symm_apply]
    have h := IsPushRelated.of_path hs hφ hχ (P := fun s => neckConj c (τ s) e)
      ((hτ.trans_const e).trans ((hτ.symm.const_trans c.map.symm).trans_const c.map)) hW hKW hWe
      fun s _ => image_neckConj hch₀.image_puck (hp s) (hB s)
    rwa [e0] at h
  -- the moved copies are joined by the path
  have hend : ∀ t, ∀ p ∈ τ 1 ⁻¹' (G '' N), neckConj c (τ 1) (ψ t) p = c.map p := fun t p hp' => by
    obtain ⟨u, hu, e⟩ := hp'
    refine neckConj_apply_of_eq ?_
    rw [← e]
    show Φ t (G.symm (G u)) = c.map (G u)
    rw [G.symm_apply_apply, hΦN t u hu]
    rfl
  have hopen : IsOpen (τ 1 ⁻¹' (G '' N)) :=
    (G.toHomeomorph.isOpenMap N hN).preimage (τ 1).continuous
  have hmid := IsPushRelated.of_path hs hφ hχ (P := fun t => neckConj c (τ 1) (ψ t))
    (((hΦ.const_trans G.symm).const_trans (τ 1)).trans_const _) hopen h1 (fun t _ => hend t)
    fun t _ => image_neckConj (hψimg t) (hp 1) (hB 1)
  have hchψ : ∀ t, IsPushChart c B₁ (neckConj c (τ 1) (ψ t)) := fun t =>
    ⟨eventually_nhdsSet_iff_exists.2 ⟨_, hopen, h1, hend t⟩,
      image_neckConj (hψimg t) (hp 1) (hB 1)⟩
  have hagree : ∀ {e : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {t : ℝ}, EqOn (Φ t) (G.trans e) unitBall →
      EqOn (neckConj c (τ 1) e) (neckConj c (τ 1) (ψ t)) puckBall := fun {e t} he' p hp' => by
    obtain ⟨u, hu, eu⟩ : τ 1 p ∈ G '' unitBall := hG.2.2.symm ▸ (hp 1 p).2 hp'
    show c.map ((τ 1).symm (c.map.symm (e (τ 1 p)))) =
      c.map ((τ 1).symm (c.map.symm (Φ t (G.symm (τ 1 p)))))
    rw [← eu, G.symm_apply_apply, he' hu]
    rfl
  obtain ⟨hr, hcr⟩ := hmove hch
  obtain ⟨hr', hcr'⟩ := hmove hch'
  have hrel : IsPushRelated φ₂' χ Ψ Ψ' :=
    hr.trans ((IsPushRelated.of_eqOn_puck hs hφ hχ hcr (hchψ 0) (hagree hΦ0) hG).trans
      (hmid.trans ((IsPushRelated.of_eqOn_puck hs hφ hχ hcr' (hchψ 1) (hagree hΦ1) hG).symm.trans
        hr'.symm)))
  exact hrel.markingEquiv hs hφ hχ hch hch' hc hc' hχ hχ'

end HandleCalculus.Gamma4

end
