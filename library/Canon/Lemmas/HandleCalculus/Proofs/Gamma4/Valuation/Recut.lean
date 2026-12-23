/-
Cuts along one circle give values glued to the same marking.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Transport
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CircleMotion
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Assoc

/-!
# Cutting again along the same circle

Two cuts of a straight ball at a level along the same circle, oriented alike, differ by a change
of scale and by a map of the disc. Both are reached by moves keeping the ball, along which the
values of the sides are transported: so a marking glued from values at one cut is glued from
values with as many cuts at the other.

## Main definitions and results

* `HandleCalculus.Gamma4.GlueMoves`: values glued at one cut are glued at another.
* `HandleCalculus.Gamma4.glueMoves_of_circle`: cuts along one circle.
-/

noncomputable section

open Set Filter Function Metric Bornology
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder cutBox)

variable {A : Finset ℝ} {c c' c'' : Cut} {B B₁ B₂ B₁' B₂' B₁'' B₂'' : Set (ℂ × ℝ)}
  {φ φ' φ₁ φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A marking equivalent to a glued one is glued. -/
theorem IsGlue.congr (h : IsGlue c B B₁ B₂ φ₁ φ₂ φ) (he : MarkingEquiv φ φ') :
    IsGlue c B B₁ B₂ φ₁ φ₂ φ' :=
  ⟨he.image_eq ▸ h.1, h.2.imp (fun ⟨hn, R, hR, e⟩ => ⟨hn, R, hR, e.trans he⟩)
    fun ⟨hn, R, hR, e⟩ => ⟨hn, R, hR, e.trans he⟩⟩

/-- Two cuts of `B`: values of the sides of the first which glue to a marking give values of the
sides of the second, with as many cuts, which glue to the same marking. -/
def GlueMoves (A : Finset ℝ) (B : Set (ℂ × ℝ)) (c : Cut) (B₁ B₂ : Set (ℂ × ℝ)) (c' : Cut)
    (B₁' B₂' : Set (ℂ × ℝ)) : Prop :=
  ∀ (n₁ n₂ : ℕ) (φ₁ φ₂ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), IsValueN A n₁ B₁ φ₁ → IsValueN A n₂ B₂ φ₂ →
    IsGlue c B B₁ B₂ φ₁ φ₂ φ →
    ∃ ψ₁ ψ₂, IsValueN A n₁ B₁' ψ₁ ∧ IsValueN A n₂ B₂' ψ₂ ∧ IsGlue c' B B₁' B₂' ψ₁ ψ₂ φ

namespace GlueMoves

/-- Moves follow one another. -/
theorem trans (h : GlueMoves A B c B₁ B₂ c' B₁' B₂')
    (h' : GlueMoves A B c' B₁' B₂' c'' B₁'' B₂'') : GlueMoves A B c B₁ B₂ c'' B₁'' B₂'' :=
  fun n₁ n₂ φ₁ φ₂ φ h₁ h₂ hg => by
    obtain ⟨ψ₁, ψ₂, h₁', h₂', hg'⟩ := h n₁ n₂ φ₁ φ₂ φ h₁ h₂ hg
    exact h' n₁ n₂ ψ₁ ψ₂ φ h₁' h₂' hg'

/-- A path of maps keeping the ball, which moves the cut, moves the values. -/
theorem of_path (hs : IsStraight A B) (ha : IsAdmissible A B)
    {K : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hK : IsDiffeoPath K) (hK0 : ∀ p, K 0 p = p)
    (hKB : ∀ t, K t '' B = B) {d : ℝ → Cut} (hd : ∀ t, (d t).IsAt A) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hsc : ∀ t, s₀ ≤ |(d t).scale|) {κ : ℝ} (hκ : 0 < κ)
    (hcore : ∀ t, ∀ p ∈ Cut.core κ, K t (c.map p) = (d t).map p) {P Q : ℝ → Set (ℂ × ℝ)}
    (hsides : ∀ t ∈ Icc (0 : ℝ) 1, (d t).Sides B (K t '' B₁) (K t '' B₂) κ (P t) (Q t)) :
    GlueMoves A B c B₁ B₂ (d 1) (K 1 '' B₁) (K 1 '' B₂) := fun n₁ n₂ φ₁ φ₂ φ h₁ h₂ hg => by
  have himg : ∀ t, φ.trans (K t) '' unitBall = B := fun t => by rw [image_trans, hg.1, hKB]
  obtain ⟨w, hw, hwB⟩ := hs
  have hst : IsSteady A fun t => φ.trans (K t) :=
    ⟨fun t _ => by rw [himg]; exact ha, w, hw, fun t _ => by rw [himg]; exact hwB⟩
  obtain ⟨h₁', h₂', hg'⟩ := glue_of_moving
    (fun _ h1 h2 h3 => IsValueN.transport h1 h2 h3) (fun _ h1 h2 h3 => IsValueN.transport h1 h2 h3)
    h₁ h₂ hg hK hK0 hst hd hs₀ hsc hκ hcore fun t ht => by rw [hKB]; exact hsides t ht
  rw [hKB 1] at hg'
  refine ⟨_, _, h₁', h₂', hg'.congr (MarkingEquiv.symm ?_)⟩
  exact (MarkingEquiv.of_eqOn fun p _ => (hK0 _).symm).trans
    (MarkingEquiv.of_path (hK.const_trans φ) fun t _ => (himg t).trans (himg 0).symm)

end GlueMoves

namespace Cut

/-- A cut divides a ball in one way only. -/
theorem Divides.unique (h : c.Divides B B₁ B₂) (h' : c.Divides B B₁' B₂') :
    B₁ = B₁' ∧ B₂ = B₂' := by
  obtain ⟨κ, P, Q, hs⟩ := h.exists_sides
  obtain ⟨κ', P', Q', hs'⟩ := h'.exists_sides
  have key : ∀ {c : Cut} {B₁ B₂ B₁' B₂' : Set (ℂ × ℝ)} {κ κ' : ℝ} {P Q P' Q' : Set (ℂ × ℝ)},
      c.Sides B B₁ B₂ κ P Q → c.Sides B B₁' B₂' κ' P' Q' → P ⊆ P' := by
    intro c B₁ B₂ B₁' B₂' κ κ' P Q P' Q' hs hs'
    have htop : c.map (1, 2) ∈ c.wall (Icc 2 5) := ⟨_, ⟨by simp, by norm_num⟩, rfl⟩
    have hsub : P ⊆ P' ∪ Q' := fun p hp => by
      rcases hs'.frontier_eq.subset (hs.frontier_eq.symm.subset (Or.inl (Or.inl hp))) with
        (hq | ⟨q, hq, rfl⟩) | hq
      · exact Or.inl hq
      · obtain ⟨r, hr, e⟩ := hs.upper_inter_box.subset ⟨hp, wall_subset_box hs.pos.le
          (Icc_subset_Icc (by norm_num) (by norm_num)) ⟨q, hq, rfl⟩⟩
        obtain rfl := c.map.injective e
        exact Or.inl (hs'.upper_inter_box.symm.subset ⟨r, hr, rfl⟩).1
      · exact Or.inr hq
    exact (subset_or_subset_of_isClosed hs.isPreconnected_upper hs'.isCompact_upper.isClosed
      hs'.isCompact_lower.isClosed hs'.disjoint hsub).resolve_right fun hr =>
        disjoint_left.1 hs'.disjoint (hs'.upper_inter_box.symm.subset htop).1
          (hr (hs.upper_inter_box.symm.subset htop).1)
  have hP := (key hs hs').antisymm (key hs' hs)
  have hQ := (key hs.flip hs'.flip).antisymm (key hs'.flip hs.flip)
  exact ⟨hs.isBall₁.eq_of_frontier_eq hs'.isBall₁ (by rw [hs.frontier_eq₁, hs'.frontier_eq₁, hQ]),
    hs.isBall₂.eq_of_frontier_eq hs'.isBall₂ (by rw [hs.frontier_eq₂, hs'.frontier_eq₂, hP])⟩

/-- **Shrinking a cut** moves values to the shrunk cut and back. -/
theorem Divides.exists_glueMoves_shrink (h : c.Divides B B₁ B₂) (hs : IsStraight A B)
    (ha : IsAdmissible A B) (hc : c.IsAt A) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ B₁' B₂', (c.shrink hl).Divides B B₁' B₂' ∧
      GlueMoves A B c B₁ B₂ (c.shrink hl) B₁' B₂' ∧
      GlueMoves A B (c.shrink hl) B₁' B₂' c B₁ B₂ := by
  obtain ⟨κ, P, Q, hsd⟩ := h.exists_sides
  obtain ⟨K, σ, hσ, κ', hK, hK0, hKB, hσl, hσ1, hκ', hKc, hKs⟩ := hsd.exists_shrink_path hl hl1
  have hs₀ : 0 < l * |c.scale| := mul_pos hl (abs_pos.2 c.scale_ne_zero)
  have hsc : ∀ t, l * |c.scale| ≤ |(c.shrink (hσ t)).scale| := fun t => by
    show _ ≤ |σ t * c.scale|
    rw [abs_mul, abs_of_pos (hσ t)]
    exact mul_le_mul_of_nonneg_right (hσl t).1 (abs_nonneg _)
  have e1 : c.shrink (hσ 1) = c.shrink hl := by simp only [shrink, hσ1]
  refine ⟨K 1 '' B₁, K 1 '' B₂, e1 ▸ (hKs 1).divides, ?_, ?_⟩
  · exact e1 ▸ GlueMoves.of_path hs ha hK hK0 hKB (fun t => hc.shrink (hσ t) (hσl t).2) hs₀ hsc hκ'
      hKc fun t _ => hKs t
  · have hσ0 : σ 0 = 1 := by
      have e := congrArg Prod.snd
        ((hKc 0 (0, 1) ⟨by simp [hκ'.le, add_nonneg], by norm_num⟩).symm.trans (hK0 _))
      simpa [shrink, c.scale_ne_zero] using e
    have hi : ∀ (t : ℝ) (S : Set (ℂ × ℝ)),
        ((K 1).symm.trans (K (1 - t))) '' (K 1 '' S) = K (1 - t) '' S := fun t S => by
      rw [image_trans, symm_image_image]
    have hK' : IsDiffeoPath fun t => (K 1).symm.trans (K (1 - t)) :=
      (hK.reparam (contDiff_const.sub contDiff_id)).const_trans _
    have hm := GlueMoves.of_path (c := c.shrink hl) (B₁ := K 1 '' B₁) (B₂ := K 1 '' B₂) hs ha hK'
      (fun p => by simp) (fun t => by
        conv_lhs => rw [← hKB 1]
        rw [hi, hKB])
      (d := fun t => c.shrink (hσ (1 - t))) (fun t => hc.shrink (hσ _) (hσl _).2) hs₀
      (fun t => hsc _) hκ' (fun t p hp => by
        show K (1 - t) ((K 1).symm ((c.shrink hl).map p)) = _
        rw [← e1, ← hKc 1 p hp, (K 1).symm_apply_apply, hKc _ p hp])
      (P := fun t => K (1 - t) '' P) (Q := fun t => K (1 - t) '' Q)
      (fun t _ => by rw [hi, hi]; exact hKs _)
    have hK00 : ∀ S : Set (ℂ × ℝ), K (1 - 1) '' S = S := fun S => by
      rw [sub_self, funext hK0, image_id']
    rw [hi, hi, hK00, hK00] at hm
    have e0 : c.shrink (hσ (1 - 1)) = c := by simp only [shrink, sub_self, hσ0, one_mul]
    rwa [e0] at hm

/-- The outside of the closed unit disc of the plane is connected. -/
theorem isConnected_outside : IsConnected (closedBall (0 : ℂ) 1)ᶜ := by
  have h : (closedBall (0 : ℂ) 1)ᶜ =
      (fun q : ℝ × ℂ => q.1 • q.2) '' (Ioi (1 : ℝ) ×ˢ sphere 0 1) := by
    ext w
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    refine ⟨fun hw => ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hw, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    · show ‖w‖ • ‖w‖⁻¹ • w = w
      rw [smul_smul, mul_inv_cancel₀ (show ‖w‖ ≠ 0 by linarith), one_smul]
    · rintro ⟨⟨t, u⟩, ⟨(ht : 1 < t), hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      show 1 < ‖t • u‖
      rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
  rw [h]
  exact (isConnected_Ioi.prod (isConnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)).image _
      continuous_smul.continuousOn

/-- A diffeomorphism of the plane which keeps the circle keeps the disc. -/
theorem image_closedBall_of_image_sphere {f : ℂ ≃ₘ[ℝ] ℂ}
    (hf : f '' sphere (0 : ℂ) 1 = sphere 0 1) : f '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
  have key : ∀ {f : ℂ ≃ₘ[ℝ] ℂ}, f '' sphere (0 : ℂ) 1 = sphere 0 1 →
      f '' closedBall (0 : ℂ) 1 ⊆ closedBall 0 1 := fun {f} hf => by
    have hd : Disjoint (closedBall (0 : ℂ) 1)ᶜ (f '' sphere 0 1) := by
      rw [hf]
      exact disjoint_compl_left.mono_right sphere_subset_closedBall
    rcases Canon.Alexander.subset_disc_or_compl f isConnected_outside.isPreconnected hd with h | h
    · exfalso
      refine Canon.Alexander.isConnected_compl_disc.2 ?_
      refine ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).union
        (((isCompact_closedBall (0 : ℂ) 1).image f.continuous).isBounded)).subset fun x _ => ?_
      exact (em (x ∈ closedBall (0 : ℂ) 1)).imp id fun hx =>
        image_mono ball_subset_closedBall (h hx)
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      obtain ⟨y, hy, e⟩ := h hn
      exact hy (f.injective e ▸ hx)
  refine (key hf).antisymm fun x hx => ?_
  have hs : f.symm '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    conv_lhs => rw [← hf]
    rw [image_image]
    simp
  exact ⟨f.symm x, key hs (mem_image_of_mem _ hx), f.apply_symm_apply x⟩

/-- **Turning a cut** with the same circle and scale moves values. -/
theorem Divides.glueMoves_turn (h : c.Divides B B₁ B₂) (h' : c'.Divides B B₁' B₂')
    (hs : IsStraight A B) (ha : IsAdmissible A B) (hc : c.IsAt A) (heq : c'.height = c.height)
    (hscale : c'.scale = c.scale) (hcirc : c'.circle = c.circle) :
    GlueMoves A B c B₁ B₂ c' B₁' B₂' := by
  obtain ⟨κ, P, Q, hsd⟩ := h.exists_sides
  obtain ⟨κ₁, P₁, Q₁, hsd'⟩ := h'.exists_sides
  set θ : ℂ ≃ₘ[ℝ] ℂ := c'.chart.trans c.chart.symm
  have hθc : ∀ x, c.chart (θ x) = c'.chart x := fun x => c.chart.apply_symm_apply _
  have hθpos : ∀ x, 0 < LinearMap.det ((fderiv ℝ θ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := fun x => by
    have h1 := c'.positive x
    rw [show ⇑c'.chart = ⇑c.chart ∘ ⇑θ from (funext hθc).symm,
      fderiv_comp x (c.chart.contDiff.differentiable (by simp) _)
        (θ.contDiff.differentiable (by simp) _),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hscale] at h1
    nlinarith [c.positive (θ x)]
  have hθS : θ '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    show (fun x => c.chart.symm (c'.chart x)) '' sphere 0 1 = sphere 0 1
    rw [← image_image (fun x => c.chart.symm x), show c'.chart '' sphere 0 1 = c.chart '' sphere 0 1
      from hcirc, image_image]
    simp
  obtain ⟨Θ, hΘ, hΘi, hΘ0, hΘS, hΘout, hΘev⟩ := exists_circle_motion θ hθpos
    (image_closedBall_of_image_sphere hθS) (R := 1 + κ) (by linarith [hsd.pos])
  have hΘpos := fun t x => det_pos_of_plane_path hΘ hΘ0 t x
  obtain ⟨K, hK, hK0, hKB, hKc, hKs⟩ := hsd.exists_turn_path hΘ hΘi hΘ0 hΘS hΘout hΘpos
  have hm := GlueMoves.of_path hs ha hK hK0 hKB (d := fun t => c.turn (Θ t) (hΘpos t))
    (fun t => ⟨hc.1, hc.2⟩) (abs_pos.2 c.scale_ne_zero) (fun t => le_rfl) hsd.pos hKc
    fun t _ => hKs t
  -- near the disc the turned cut is the other one
  obtain ⟨N, hN, hDN, hNθ⟩ := eventually_nhdsSet_iff_exists.1 hΘev
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hN hDN
  rw [cthickening_closedBall hδ.le zero_le_one] at hδN
  set ν := min δ (min κ κ₁)
  have hν : 0 < ν := lt_min hδ (lt_min hsd.pos hsd'.pos)
  have hmap : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + ν → (c.turn (Θ 1) (hΘpos 1)).map p = c'.map p :=
    fun p hp => by
    have hp' : p.1 ∈ N := hδN (mem_closedBall_zero_iff.2 (by
      linarith [min_le_left δ (min κ κ₁)]))
    rw [map_turn, hNθ _ hp', map_apply, map_apply, hθc, heq, hscale]
  set I := Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞
  have hI : ∀ S : Set (ℂ × ℝ), I '' S = S := fun S => image_id S
  have hIc : ∀ p ∈ core ν, I ((c.turn (Θ 1) (hΘpos 1)).map p) = c'.map p := fun p hp =>
    hmap p (mem_closedBall_zero_iff.1 hp.1)
  have hdiv := (((hKs 1).shrink hν ((min_le_right _ _).trans (min_le_left _ _))).map I hν hIc (by
    rw [hI]
    exact (hsd'.shrink hν
      ((min_le_right _ _).trans (min_le_right _ _))).frontier_inter_box)).divides
  rw [hI, hI, hI] at hdiv
  obtain ⟨e₁, e₂⟩ := hdiv.unique h'
  refine hm.trans fun n₁ n₂ φ₁ φ₂ φ h₁ h₂ hg => ⟨φ₁, φ₂, e₁ ▸ h₁, e₂ ▸ h₂, ?_⟩
  have hg' := hg.map I hν hIc
  rw [hI, hI, hI, e₁, e₂] at hg'
  exact hg'

/-- **Cutting again along the same circle**, oriented alike. -/
theorem Divides.glueMoves_of_circle (h : c.Divides B B₁ B₂) (h' : c'.Divides B B₁' B₂')
    (hs : IsStraight A B) (ha : IsAdmissible A B) (hc : c.IsAt A) (hc' : c'.IsAt A)
    (heq : c'.height = c.height) (hsign : 0 < c.scale * c'.scale)
    (hcirc : c'.circle = c.circle) : GlueMoves A B c B₁ B₂ c' B₁' B₂' := by
  have hpos : ∀ {a b : ℝ}, 0 < a * b → 0 < a / b := fun {a b} hab => by
    rcases mul_pos_iff.1 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    exacts [div_pos ha hb, div_pos_of_neg_of_neg ha hb]
  rcases le_total |c'.scale| |c.scale| with hle | hle
  · have hl : 0 < c'.scale / c.scale := hpos (by rwa [mul_comm])
    have hl1 : c'.scale / c.scale ≤ 1 := (le_abs_self _).trans (by
      rw [abs_div]; exact (div_le_one (abs_pos.2 c.scale_ne_zero)).2 hle)
    obtain ⟨D₁, D₂, hD, hto, -⟩ := h.exists_glueMoves_shrink hs ha hc hl hl1
    exact hto.trans (hD.glueMoves_turn h' hs ha (hc.shrink hl hl1) heq
      (div_mul_cancel₀ _ c.scale_ne_zero).symm hcirc)
  · have hl : 0 < c.scale / c'.scale := hpos hsign
    have hl1 : c.scale / c'.scale ≤ 1 := (le_abs_self _).trans (by
      rw [abs_div]; exact (div_le_one (abs_pos.2 c'.scale_ne_zero)).2 hle)
    obtain ⟨D₁, D₂, hD, -, hback⟩ := h'.exists_glueMoves_shrink hs ha hc' hl hl1
    exact (h.glueMoves_turn hD hs ha hc heq (div_mul_cancel₀ _ c'.scale_ne_zero) hcirc).trans hback

end Cut

end HandleCalculus.Gamma4

end
