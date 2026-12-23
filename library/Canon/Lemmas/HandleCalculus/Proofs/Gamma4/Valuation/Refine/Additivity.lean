/-
A star-like ball cut in two: both halves are star-like and their values glue to its value.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Right
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.PushStar
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Shrunk
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Wall

/-!
# Cutting star-like balls

When a cut divides a star-like ball, one side misses the level of the star. It shrinks to the
puck keeping the ball star-like, and then the push across it is a motion of the other ball
through star-like balls. So both halves are star-like, and the value glued from their star values
is the star value of the whole.

## Main results

* `HandleCalculus.Gamma4.IsStar.exists_starGlue`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder cutBox)

/-- The ball of a star-like value is star-like. -/
theorem IsStarValue.isStar {B : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsStarValue B φ) :
    IsStar B := by
  obtain ⟨Φ, -, hst, -, himg, h1⟩ := h
  rw [← himg, ← h1.image_eq]
  exact hst 1 ⟨zero_le_one, le_rfl⟩

namespace Cut.Sides

variable {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}

/-- **Additivity in the coordinates of the cut**, when the lower side misses the level. -/
theorem exists_starPush (h : Cut.standard.Sides B B₁ B₂ κ P Q) (hB : IsStarAt B z₀)
    (hQz : ∀ p ∈ Q, p.2 ≠ z₀) (hz : z₀ ∉ Ioo (-5 : ℝ) (5 / 2)) :
    Cut.standard.map 0 ∉ B₁ ∧ ∃ φ₁ φ₂ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsStarValue B₁ φ₁ ∧
      IsStarValue B₂ φ₂ ∧ IsPush Cut.standard B₂ φ₁ R ∧ IsStarValue B (φ₂.trans R) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘhigh, hΘfix, hΘ1, hstar⟩ := h.exists_shrunk hB hQz hz
  have hneck : Cut.standard.map 0 ∉ B₁ := fun h0 => by
    rw [Cut.standard_map] at h0
    have := (h.isPocket hB hQz).le_neg_one _ h0
    simp at this
    linarith
  refine ⟨hneck, ?_⟩
  obtain ⟨a, ha, ha0, hka, -, -, -⟩ := h.free_signs hB hQz
  obtain ⟨-, hbox, -, hQb⟩ := h.standard_frontier
  have hκ := h.pos
  have hz5 : z₀ < -5 ∨ 5 / 2 ≤ z₀ := by
    by_contra! hcon
    rcases hcon.1.lt_or_eq with hlt | heq
    · exact hz ⟨hlt, hcon.2⟩
    · exact hQz ((1 : ℂ), (-5 : ℝ)) (hQb.symm.subset ⟨by simp, by norm_num⟩).1 heq
  have hzout : z₀ ∉ Ioo (-5 : ℝ) 2 := fun hm => by
    rcases hz5 with h5 | h5 <;> linarith [hm.1, hm.2]
  have hB₂ : IsStarAt B₂ z₀ := h.isStarAt_upper hB hQz hzout
  obtain ⟨φ₂, -, hφ₂, -⟩ := exists_star_marking h.isBall₂ hB₂
  have hi₂ : φ₂ '' unitBall = B₂ := hφ₂.choose_spec.2.2.2.1
  set G := capsuleMap (-3) (-2) (by norm_num)
  have hG : G '' unitBall = puckBall := (image_capsuleMap _).trans capsule_eq_puckBall
  -- the value of the pocket
  have hback : ∀ (X : Set (ℂ × ℝ)) (t : ℝ),
      ((Θ 1).symm.trans (Θ (1 - t))) '' (Θ 1 '' X) = Θ (1 - t) '' X := fun X t => by
    rw [image_trans, symm_image_image]
  have hΘ1' : (Θ 1).symm.trans (Θ (1 - 1)) = (Θ 1).symm := Diffeomorph.ext fun p => by
    show Θ (1 - 1) ((Θ 1).symm p) = _
    rw [sub_self, hΘ0]
  set φ₁ := G.trans (Θ 1).symm
  have hrev : IsDiffeoPath fun t => (Θ 1).symm.trans (Θ (1 - t)) :=
    (hΘ.reparam (contDiff_const.sub contDiff_id)).const_trans _
  have hinI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hφ₁ : IsStarValue B₁ φ₁ := by
    have := IsStarValue.transport (hrev.const_trans G) (φ := G) (fun t ht => ?_) ?_
      (.of_eqOn fun p _ => ?_)
    · rw [image_trans, hG, hΘ1', ← hΘ1, symm_image_image] at this
      exact this
    · rw [image_trans, hG, ← hΘ1, hback]
      refine ⟨?_, _, (hstar _ (hinI t ht)).1⟩
      obtain ⟨φ, -, e⟩ := id h.isBall₁
      rw [← e, ← image_trans]
      exact isBall_image _
    · rw [image_trans, hG, ← hΘ1, hback, sub_zero, hΘ1]
      exact isStarValue_puckBall
    · show G p = Θ (1 - 0) ((Θ 1).symm (G p))
      rw [sub_zero, Diffeomorph.apply_symm_apply]
  have hi₁ : φ₁ '' unitBall = B₁ := by rw [image_trans, hG, ← hΘ1, symm_image_image]
  -- the push
  obtain ⟨χ, hχ⟩ := exists_isPushModel
  have hΘs : ∀ p : ℂ × ℝ, -5 / 2 ≤ p.2 → (Θ 1).symm p = p := fun p hp => by
    conv_lhs => rw [← hΘhigh 1 p hp]
    exact (Θ 1).symm_apply_apply p
  have hfix₂ : ∀ p ∈ frontier B₂, (Θ 1).symm p = p := fun p hp => by
    conv_lhs => rw [← hΘfix 1 p hp]
    exact (Θ 1).symm_apply_apply p
  have hpush : ∀ S : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (∃ U, IsOpen U ∧ pushBody ⊆ U ∧ ∀ p ∈ U, S p = p) → IsClearOn B₂ S →
      IsPush Cut.standard B₂ φ₁ (pushBy (S.trans (Θ 1).symm) χ) := by
    rintro S ⟨U, hU, hBU, hSU⟩ hclear
    refine ⟨S.trans (Θ 1).symm, χ, G, hχ, isPuck_capsuleMap,
      eventually_nhdsSet_iff_exists.2 ⟨U ∩ {p | -5 / 2 < p.2},
        hU.inter (isOpen_lt continuous_const continuous_snd), fun p hp =>
          ⟨hBU (Or.inl hp), by show -5 / 2 < p.2; linarith [hp.2.1]⟩, fun p hp => ?_⟩,
      .of_eqOn fun p hp => ?_, ?_, rfl⟩
    · show (Θ 1).symm (S p) = Cut.standard.map p
      rw [hSU p hp.1, hΘs p hp.2.le, Cut.standard_map]
    · show (Θ 1).symm (S (G p)) = (Θ 1).symm (G p)
      rw [hSU _ (hBU (Or.inr (hG.subset (mem_image_of_mem G hp))))]
    · refine Eq.trans ?_ hclear
      ext p
      refine and_congr_left fun _ => ?_
      show (Θ 1).symm (S p) ∈ frontier B₂ ↔ S p ∈ frontier B₂
      constructor
      · intro hf
        have e : (Θ 1).symm (S p) = S p := (Θ 1).symm.injective (hfix₂ _ hf)
        rwa [e] at hf
      · exact fun hf => by rwa [hfix₂ _ hf]
  -- which side of the level the axis is inside on
  have hside : ((0 : ℂ), (5 / 2 : ℝ)) ∈ B₂ ↔ 5 / 2 ≤ z₀ := by
    have hB0 : ((0 : ℂ), (0 : ℝ)) ∈ B ↔ 5 / 2 ≤ z₀ := by
      rw [← ha0]
      refine ⟨fun hp => hz5.resolve_left fun h5 => ?_, fun h5 => ?_⟩
      · nlinarith
      · by_contra hle
        nlinarith [lt_of_le_of_ne (not_lt.1 hle) ha]
    rw [← hB0, mem_iff_of_axis h.isBall (show (0 : ℝ) ≤ 5 / 2 by norm_num) fun w hw hm => ?_]
    · obtain ⟨R, hR, -⟩ := exists_isPush_within (Cut.splits_iff.2 ⟨h.divides, hneck⟩)
        hφ₁.isPositive hi₁ isOpen_univ (subset_univ _) (subset_univ _)
      have himg : R '' B₂ = B := hR.image_eq (Cut.splits_iff.2 ⟨h.divides, hneck⟩) hi₁
      obtain ⟨Ψ, χ', G', hχ', -, he, -, -, rfl⟩ := hR
      have hΨ : Ψ ((0 : ℂ), (5 / 2 : ℝ)) = ((0 : ℂ), (5 / 2 : ℝ)) :=
        (he.self_of_nhdsSet _ ⟨by simp, by norm_num, le_rfl⟩).trans (Cut.standard_map _)
      set T := (Ψ.symm.trans χ').trans Ψ
      have hT : T ((0 : ℂ), (5 / 2 : ℝ)) = ((0 : ℂ), (5 / 2 : ℝ)) := by
        conv_lhs => rw [← hΨ]
        show Ψ (χ' (Ψ.symm (Ψ _))) = _
        rw [Ψ.symm_apply_apply, hχ'.2.2.1 _ fun hm => by linarith [hm.2.2], hΨ]
      have hiT : Injective ⇑T := T.injective
      conv_rhs => rw [← himg, ← hT]
      exact hiT.mem_set_image.symm
    · have := (hbox.subset ⟨hm, Canon.Alexander.mem_cutBox hκ.le (by simp)
        (by linarith [hw.1]) (by linarith [hw.2])⟩).1
      simp at this
  obtain ⟨S, hS, hclear, Y, hY, hY0, hY1, hYst⟩ := h.exists_pushStar hB₂ hz5 hside hχ
  set R := pushBy (S.trans (Θ 1).symm) χ
  have hR : IsPush Cut.standard B₂ φ₁ R := hpush S hS hclear
  refine ⟨φ₁, φ₂, R, hφ₁, hφ₂, hR, ?_⟩
  have hΘB₂ : ∀ t, Θ t '' B₂ = B₂ := fun t => h.isBall₂.image_eq_of_fixed (hΘfix t)
  -- the pushed ball
  set Z := (Y 1).trans (Θ 1).symm
  have hRZ : ∀ p, R p = Z (Θ 1 p) := fun p => by
    show _ = (Θ 1).symm (Y 1 (Θ 1 p))
    rw [hY1]
    rfl
  have hC : Y 1 '' B₂ = Θ 1 '' B := by
    conv_rhs => rw [← hR.image_eq (Cut.splits_iff.2 ⟨h.divides, hneck⟩) hi₁]
    conv_lhs => rw [← hΘB₂ 1]
    rw [← image_comp, ← image_comp]
    refine image_congr fun p _ => ?_
    show Y 1 (Θ 1 p) = Θ 1 (R p)
    rw [hRZ]
    exact ((Θ 1).apply_symm_apply _).symm
  have hstep : IsStarValue (Θ 1 '' B) (φ₂.trans (Y 1)) := by
    have := IsStarValue.transport (hY.const_trans φ₂) (φ := φ₂) (fun t _ => ?_) ?_
      (.of_eqOn fun p _ => (hY0 _).symm)
    · rwa [image_trans, hi₂, hC] at this
    · rw [image_trans, hi₂]
      refine ⟨?_, z₀, hYst t⟩
      rw [← hi₂, ← image_trans]
      exact isBall_image _
    · rw [image_trans, hi₂, show ⇑(Y 0) = id from funext hY0, image_id]
      exact hφ₂
  have himgs : ∀ t, ((φ₂.trans (Y 1)).trans ((Θ 1).symm.trans (Θ (1 - t)))) '' unitBall =
      Θ (1 - t) '' B := fun t => by
    rw [image_trans, image_trans φ₂, hi₂, hC, hback]
  have hfin := IsStarValue.transport (hrev.const_trans (φ₂.trans (Y 1))) (φ := φ₂.trans (Y 1))
    (fun t ht => ?_) ?_ (.of_eqOn fun p _ => ?_)
  · rw [himgs, sub_self, show ⇑(Θ 0) = id from funext hΘ0,
      image_id] at hfin
    have hmove : MarkingEquiv φ₂ (φ₂.trans (Θ 1)) :=
      (MarkingEquiv.of_eqOn fun p _ => (hΘ0 (φ₂ p)).symm).trans
        (MarkingEquiv.of_path (hΘ.const_trans φ₂) fun t _ => by
          rw [image_trans, image_trans, hi₂, hΘB₂, hΘB₂])
    refine hfin.congr ((MarkingEquiv.of_eqOn fun p _ => ?_).trans
      ((hmove.comp_left Z).trans (.of_eqOn fun p _ => ?_)))
    · show Θ 0 ((Θ 1).symm (Y 1 (φ₂ p))) = (Θ 1).symm (Y 1 (φ₂ p))
      rw [hΘ0]
    · exact (hRZ (φ₂ p)).symm
  · rw [himgs]
    refine ⟨?_, z₀, (hstar _ (hinI t ht)).2⟩
    obtain ⟨φ, -, e⟩ := id h.isBall
    rw [← e, ← image_trans]
    exact isBall_image _
  · rw [himgs, sub_zero]
    exact hstep
  · show Y 1 (φ₂ p) = Θ (1 - 0) ((Θ 1).symm (Y 1 (φ₂ p)))
    rw [sub_zero, Diffeomorph.apply_symm_apply]

end Cut.Sides

/-- A lower side which meets the level of a star outside the box leaves the upper one free. -/
theorem Cut.Sides.upper_ne_of_lower {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}
    (h : Cut.standard.Sides B B₁ B₂ κ P Q) (hB : IsStarAt B z₀) (hz : z₀ ∉ Ioo (-5 : ℝ) 5)
    (hQ : ¬ ∀ p ∈ Q, p.2 ≠ z₀) : ∀ p ∈ P, p.2 ≠ z₀ := by
  intro p hp hpz
  push Not at hQ
  obtain ⟨q, hq, hqz⟩ := hQ
  have e : frontier B = P ∪ cylinder (Icc (-2) 2) ∪ Q := h.standard_frontier.1.1
  rcases Cut.subset_or_subset_of_isClosed hB.1.isPreconnected h.isCompact_upper.isClosed
    h.isCompact_lower.isClosed h.disjoint (fun y ⟨hy, hy'⟩ => by
      rcases e.subset hy with (h' | h') | h'
      · exact Or.inl h'
      · exfalso
        exact hz ⟨by linarith [h'.2.1, show y.2 = z₀ from hy'],
          by linarith [h'.2.2, show y.2 = z₀ from hy']⟩
      · exact Or.inr h') with hs | hs
  · exact disjoint_left.1 h.disjoint (hs ⟨e.symm.subset (Or.inr hq), hqz⟩) hq
  · exact disjoint_left.1 h.disjoint hp (hs ⟨e.symm.subset (Or.inl (Or.inl hp)), hpz⟩)

/-- Additivity in general coordinates, when the lower side misses the level. -/
theorem Cut.Sides.exists_starGlue {c : Cut} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}
    (h : c.Sides B B₁ B₂ κ P Q) (hB : IsStarAt (c.map.symm '' B) z₀)
    (hQz : ∀ p ∈ c.map.symm '' Q, p.2 ≠ z₀) (hz : z₀ ∉ Ioo (-5 : ℝ) (5 / 2)) :
    ∃ φ₁ φ₂ φ, IsStarValue B₁ φ₁ ∧ IsStarValue B₂ φ₂ ∧ IsStarValue B φ ∧
      IsGlue c B B₁ B₂ φ₁ φ₂ φ := by
  obtain ⟨hn, φ₁, φ₂, R, h₁, h₂, hR, hv⟩ := h.read.exists_starPush hB hQz hz
  have hback : ∀ X : Set (ℂ × ℝ), c.map '' (c.map.symm '' X) = X := fun X =>
    c.map.image_symm_image X
  have hR' := hR.map (c' := c) c.map (Eventually.of_forall fun p => by rw [Cut.standard_map])
  rw [hback] at hR'
  have h₁' := h₁.image_cut c
  have h₂' := h₂.image_cut c
  have hv' := hv.image_cut c
  rw [hback] at h₁' h₂' hv'
  refine ⟨_, _, _, h₁', h₂', hv', hv'.choose_spec.2.2.2.1, Or.inl ⟨fun h0 => hn ?_, _, hR',
    .of_eqOn fun p _ => ?_⟩⟩
  · exact ⟨c.map 0, h0, by rw [Cut.standard_map, c.map.symm_apply_apply]⟩
  · show c.map (R (c.map.symm (c.map (φ₂ p)))) = c.map (R (φ₂ p))
    rw [c.map.symm_apply_apply]

/-- **Cutting a star-like ball**: both halves are star-like, and some star values of them glue to
a star value of the whole. -/
theorem IsStar.exists_starGlue {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} (hB : IsStar B)
    (hd : c.Divides B B₁ B₂) : IsStar B₁ ∧ IsStar B₂ ∧ ∃ φ₁ φ₂ φ,
      IsStarValue B₁ φ₁ ∧ IsStarValue B₂ φ₂ ∧ IsStarValue B φ ∧
        IsGlue c B B₁ B₂ φ₁ φ₂ φ := by
  suffices key : ∃ φ₁ φ₂ φ, IsStarValue B₁ φ₁ ∧ IsStarValue B₂ φ₂ ∧ IsStarValue B φ ∧
      IsGlue c B B₁ B₂ φ₁ φ₂ φ by
    obtain ⟨φ₁, φ₂, φ, h₁, h₂, -⟩ := id key
    exact ⟨h₁.isStar, h₂.isStar, key⟩
  obtain ⟨-, z, hz⟩ := hB
  obtain ⟨κ, P, Q, h⟩ := hd.exists_sides
  have hr : ∀ c : Cut, IsStarAt (c.map.symm '' B) (-c.height / c.scale + c.scale⁻¹ * z) :=
    fun c => IsStarAt.image_affine (B := B) (inv_ne_zero c.scale_ne_zero) c.symm_map_snd hz
  set z₀ := -c.height / c.scale + c.scale⁻¹ * z with hz₀
  by_cases hin : z₀ ∈ Ioo (-5 : ℝ) 5
  · obtain ⟨hwall, hall⟩ := h.read.isStarAt_of_mem_Ioo (hr c) hin
    refine h.exists_starGlue (hall 3 ⟨by norm_num, by norm_num⟩) (fun p hp hp3 => ?_)
      fun hm => by linarith [hm.2]
    obtain ⟨⟨e, -, -⟩, -, -, hQb⟩ := h.read.standard_frontier
    have hn := hwall p (e.symm.subset (Or.inr hp)) (by rw [hp3]; norm_num)
    linarith [(hQb.subset ⟨hp, Canon.Alexander.mem_cutBox h.pos.le hn.le
      (by linarith) (by linarith)⟩).2.2]
  by_cases hQz : ∀ p ∈ c.map.symm '' Q, p.2 ≠ z₀
  · exact h.exists_starGlue (hr c) hQz fun hm => hin ⟨hm.1, by linarith [hm.2]⟩
  have hP := h.read.upper_ne_of_lower (hr c) hin hQz
  have hflip : ∀ y, (c.flip.map.symm y).2 = -(c.map.symm y).2 := fun y => by
    rw [c.flip.symm_map_snd, c.symm_map_snd]
    simp only [Cut.flip, inv_neg]
    ring
  have hlevel : -c.flip.height / c.flip.scale + c.flip.scale⁻¹ * z = -z₀ := by
    simp only [hz₀, Cut.flip, inv_neg]
    ring
  obtain ⟨φ₂, φ₁, φ, h₂, h₁, hv, hg⟩ := h.flip.exists_starGlue (hlevel ▸ hr c.flip)
    (fun p hp hpz => by
      obtain ⟨y, hy, rfl⟩ := hp
      rw [hflip] at hpz
      exact hP _ (mem_image_of_mem _ hy) (neg_inj.1 hpz))
    fun hm => hin ⟨by linarith [hm.2], by linarith [hm.1]⟩
  exact ⟨φ₁, φ₂, φ, h₁, h₂, hv, by simpa only [Cut.flip_flip] using hg.flip⟩

end HandleCalculus.Gamma4

end
