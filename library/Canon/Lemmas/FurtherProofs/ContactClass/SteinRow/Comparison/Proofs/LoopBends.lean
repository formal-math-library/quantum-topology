/-
Bends of the sides of an open book off loops on the surface of a surgery on its binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnBend
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DiscFamily
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameBody
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PageMotion

/-!
# Bends off loops on the surface of a surgery on a binding

The surface of a surgery on the binding of an open book bounds a body with a column over a disc in
the page.  A radius of the disc and the ray of the tube from its end to the binding are off the
images in the page of all curves which lie below the page and miss a circle parallel to the
meridian.  So the lower half of the open book with the column comes from the lower half by a bend
off these images.

## Main result

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.exists_isBendOff`
-/

open Set Function Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open Manifold3 Manifold3.TunnelFilling FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
  {h x : Fin B.number → ℝ}

/-- The surface is off the open tube. -/
theorem inclusion_notMem_openTube (p : B.Surface) : B.inclusion p ∉ B.tube.openTube := by
  rcases B.exists_inclusion_eq p with ⟨⟨a, s, he⟩, -⟩ | ⟨i, v, hv, he⟩ <;> rw [he]
  · rw [backTube_apply, B.tube.apply_mem_openTube_iff]
    simp
  · exact fun hm => hv.1.not_ge ((Set.ext_iff.1 (B.isPageTunnels.isTunnelCharts.2.2 i) v).1
      (B.tube.closedTube_eq ▸ Or.inl hm))

/-- **The last circle of the family** is a circle of the tube parallel to the meridian. -/
theorem IsDiscFamily.exists_parallel (hV : IsDiscFamily F V T h x) (hF : B.IsFrame F) :
    ∃ t₀ : ℝ, ∀ w : ℂ, ‖w‖ = 1 →
      B.tube 0 (t₀, w) ∈ B.inclusion '' range (V (Fin.last B.number)) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  refine ⟨B.place - δ * (1 / 64), fun w hw => ?_⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨-conj w, mem_sphere_zero_iff_norm.2 (by simpa using hw)⟩
  have h1 : Continuous fun s => σ (s, 1 / 64) :=
    hT.contDiff_angle.continuous.comp (Continuous.prodMk_left _)
  obtain ⟨θ', hθ', e⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos θ (σ (0, 1 / 64))
  have h2 := hT.angle_add_two_pi 0 (1 / 64)
  rw [zero_add] at h2
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc Real.two_pi_pos.le h1.continuousOn
    ⟨hθ'.1, hθ'.2.le.trans_eq h2.symm⟩
  refine ⟨_, ⟨Circle.exp s, rfl⟩, ?_⟩
  rw [hV.last_eq, show graphCircle (F.band F.μ) (fun _ => 1 / 64) (Circle.exp s) =
    F.band F.μ (s, 1 / 64) from
      Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s,
    hT.level_band _ (by norm_num), show σ (s, 1 / 64) = θ' from hs, ← e, hθ, backTube_apply]
  simp

variable {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {g : ℂ → X.carrier}

/-- The columns over the open disc miss the surface. -/
theorem turn_notMem_range_inclusion (hH : ∀ t, ⇑(H t) = B.turn t) (hs : IsSmoothTurn ρ B.tube H)
    (hg : IsPageChart K ρ g)
    (hg1 : g '' closedBall 0 1 = cutPage ρ B.tube \ pageProfile B.strip) {z : ℂ} (hz : ‖z‖ < 1)
    {s : ℝ} (hs' : s ∈ Ioo (-π) π) : B.turn s (g z) ∉ range B.inclusion := fun hm => by
  have := X.t2Space
  have hT := B.isPageTunnels
  rw [B.range_inclusion, ← frontier_tunnelBody ((closedTube_backTube B.tube).symm ▸
    hT.isTunnelCharts), tunnelBody_backTube, ← frontier_tunnelExterior hT.isTunnelCharts] at hm
  have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  refine hm.2 (interior_maximal ?_ ((hs.isLocalDiffeomorph_turnBox hg).isOpenMap _ ho)
    ⟨(Real.tan (s / 2), z), hz, ?_⟩)
  · rintro _ ⟨p, hp, rfl⟩
    rw [turnBox, hH]
    exact B.turn_mem_tunnelExterior
      (hg1 ▸ mem_image_of_mem g (mem_closedBall_zero_iff.2 (le_of_lt hp))) (two_mul_arctan_mem p.1)
  · rw [turnBox, hH, Real.arctan_tan (by linarith [hs'.1]) (by linarith [hs'.2]),
      mul_div_cancel₀ _ two_ne_zero]

/-- A closed set that misses the turned points of a compact part of the surface below the page also
misses the points of the page near them on the rays of the tube. -/
theorem exists_forall_tube_notMem {C : Set B.Surface} (hC : IsCompact C)
    (hCρ : ∀ p ∈ C, (ρ (B.inclusion p)).im < 0) {R : Set X.carrier} (hR : IsClosed R)
    (h1 : ∀ p ∈ C, ∀ s ∈ Ioo (-π) π, B.turn s (B.inclusion p) ∉ R) :
    ∃ η > (0 : ℝ), ∀ p ∈ C, ∀ (t : ℝ) (w : ℂ) (l : ℝ), 0 < l → |Real.log l| ≤ η → ‖w‖ ≤ 3 / 2 →
      B.inclusion p = B.tube 0 (t, w) → B.tube 0 (t, -(l * ‖w‖ : ℝ)) ∉ R := by
  have := X.t2Space
  have hT := B.isPageTunnels
  have hQ : IsCompact ((Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) (3 / 2)) ∩
      B.tube 0 ⁻¹' (B.inclusion '' C)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      ((hC.image B.isEmbedding_inclusion.continuous).isClosed.preimage (B.tube.continuous 0))
  have hm : Continuous fun q : ℝ × ℝ × ℂ =>
      B.tube 0 (q.2.1, -(Real.exp q.1 * ‖q.2.2‖ : ℝ)) :=
    (B.tube.continuous 0).comp (by fun_prop)
  obtain ⟨u, v, hu, -, h0u, hQv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    hQ (hR.isOpen_compl.preimage hm) <| by
      rintro ⟨l, t, w⟩ ⟨rfl : l = 0, ⟨-, hw⟩, p, hp, e⟩
      have h2 : w ≠ 0 := fun h0 => B.inclusion_notMem_openTube p (e ▸
        B.tube.apply_mem_openTube_iff.2 (by rw [h0, norm_zero]; exact one_pos))
      have h3 := hCρ p hp
      rw [e, hT.angle_tube _ _ h2, Complex.div_ofReal_im,
        div_lt_iff₀ (norm_pos_iff.2 h2), zero_mul] at h3
      have h4 : 0 < (-w).im := by rwa [Complex.neg_im, neg_pos]
      have h5 := h1 p hp (-(-w).arg) ⟨neg_lt_neg (Complex.arg_lt_pi_iff.2 (Or.inr h4.ne')),
        by linarith [Complex.neg_pi_lt_arg (-w)]⟩
      have h6 := Complex.norm_mul_exp_arg_mul_I (-w)
      rw [e, B.turn_tube _ _ _ (mem_closedBall_zero_iff.1 hw)] at h5
      have h7 : (Circle.exp (-(-w).arg) : ℂ) * w = -(Real.exp 0 * ‖w‖ : ℝ) := by
        have h8 := Complex.exp_ne_zero ((-w).arg * Complex.I)
        rw [norm_neg] at h6
        rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Real.exp_zero, one_mul,
          inv_mul_eq_iff_eq_mul₀ h8]
        linear_combination h6
      rwa [h7] at h5
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨ε / 2, half_pos hε, fun p hp t w l hl hlε hw e => ?_⟩
  have ht : ∀ z, B.tube 0 (toIcoMod Real.two_pi_pos 0 t, z) = B.tube 0 (t, z) := fun z => by
    conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t, zsmul_eq_mul,
      B.tube.apply_add_int_mul]
  have h2 := @huv (Real.log l, toIcoMod Real.two_pi_pos 0 t, w) ⟨hεu (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith), hQv ⟨⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.two_pi_pos t),
      mem_closedBall_zero_iff.2 hw⟩, p, hp, by rw [ht, e]⟩⟩
  rwa [mem_preimage, Real.exp_log hl, ht] at h2

/-- **The sides have common bends off the curves.**  Let a map carry the surface below the page to
the page along the turn, up to small moves along the rays of the tube, and off the column.  Let `C`
be a compact part of the surface below the page which misses the circle parallel to the meridian.
Then there is an open set about the image of `C` such that off each of its closed subsets the lower
half of the open book and the lower half with the column have a common bend. -/
theorem IsDiscFamily.exists_isBendOff (hV : IsDiscFamily F V T h x) (hF : B.IsFrame F)
    (hH : ∀ t, ⇑(H t) = B.turn t) (hs : IsSmoothTurn ρ B.tube H) (hg : IsPageChart K ρ g)
    (hg1 : g '' closedBall 0 1 = cutPage ρ B.tube \ pageProfile B.strip)
    (hg2 : g '' sphere 0 1 = range (B.inclusion ∘ B.lower (Fin.last B.number)))
    {c : X.carrier → ℝ} {r : ℝ} (hc : IsColumnHeight K ρ H c)
    (hG : IsPagePlane K ρ fun z => H (-(π / 2)) (g (r * z)))
    (hGc : ∀ x ∉ ⋃ i, range (K i), ρ x = Complex.I →
      (1 ≤ c x ↔ x ∈ (fun z => H (-(π / 2)) (g (r * z))) '' closedBall 0 1))
    {C : Set B.Surface} (hC : IsCompact C) (hCρ : ∀ p ∈ C, (ρ (B.inclusion p)).im < 0)
    (hCV : Disjoint C (range (V (Fin.last B.number)))) :
    ∃ η > (0 : ℝ), ∀ ψ : X.carrier → X.carrier, B.MovesToPage c ψ η →
      ∃ O : Set X.carrier, IsOpen O ∧ (∀ p ∈ C, ψ (B.inclusion p) ∈ O) ∧
        ∀ D ⊆ O, IsClosed D → ∃ U,
          HandleCalculus.IsBendOff D {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < 0} U ∧
            IsMovedFixing D U {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < c x} := by
  have := X.t2Space
  have hT := B.isPageTunnels
  have hBi : Continuous B.inclusion := B.isEmbedding_inclusion.continuous
  obtain ⟨t₀, ht₀⟩ := hV.exists_parallel hF
  -- the radius of the disc to the tube
  obtain ⟨a, ha, hga⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ g a = B.tube 0 (t₀, -1) := by
    obtain ⟨p, -, hp⟩ := ht₀ (-1) (by simp)
    obtain ⟨u, hu⟩ : p ∈ range (B.lower (Fin.last B.number)) :=
      (B.isUpperBands.mem_last_iff p).2 ((congrArg ρ hp).trans (by
        rw [hT.angle_tube _ _ (by norm_num)]
        simp))
    obtain ⟨a, ha, hga⟩ := hg2.superset ⟨u, rfl⟩
    exact ⟨a, by simpa using ha, by rw [hga, comp_apply, hu, hp]⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ → X.carrier, α = fun s : ℝ => g (s * a) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → X.carrier, β = fun s : ℝ => B.tube 0 (t₀, -(s : ℂ)) := ⟨_, rfl⟩
  have hαc : Continuous α := by
    rw [hα]
    exact hg.contMDiff.continuous.comp (by fun_prop)
  have hβc : Continuous β := by
    rw [hβ]
    exact (B.tube.continuous 0).comp (by fun_prop)
  have hαβ : α 1 = β 1 := by simp [hα, hβ, hga]
  have hαp : ∀ s, α s ∈ openPage K ρ := fun s => hα ▸ hg.mem_page _
  have hβp : ∀ s : ℝ, 0 < s → β s ∈ openPage K ρ := fun s h0 => by
    have h1 : -(s : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 h0.ne')
    refine ⟨?_, fun hm => ?_⟩
    · change ρ (β s) = -1
      rw [hβ, hT.angle_tube _ _ h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le, neg_div,
        div_self (Complex.ofReal_ne_zero.2 h0.ne')]
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
      rw [hβ, ← B.tube.core j t] at e
      exact h1 (B.tube.injective e).2.1.symm
  have hβ0 : β 0 = K 0 t₀ := by simp [hβ, ← B.tube.core 0 t₀]
  let R : Set X.carrier := α '' Icc 0 1 ∪ β '' Icc 0 1
  have hR : IsCompact R := (isCompact_Icc.image hαc).union (isCompact_Icc.image hβc)
  -- the curves are off the columns over the radius
  have h1 : ∀ p ∈ C, ∀ s ∈ Ioo (-π) π, B.turn s (B.inclusion p) ∉ R := fun p hp s hs' => by
    have h2 : ∀ u ∈ Icc (0 : ℝ) 1, β u ≠ B.turn s (B.inclusion p) := fun u hu e => by
      have h3 := congrArg (B.turn (-s)) e
      have hn : ‖(Circle.exp (-s) : ℂ) * -(u : ℂ)‖ = u := by
        rw [norm_mul, Circle.norm_coe, one_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hu.1]
      rw [hT.turn_neg, hβ, hT.turn_tube _ _ _ (by simpa [abs_of_nonneg hu.1] using hu.2)] at h3
      have h4 : 1 ≤ u := by
        rw [← hn, ← not_lt, ← B.tube.apply_mem_openTube_iff (i := 0) (t := t₀), h3]
        exact B.inclusion_notMem_openTube p
      obtain ⟨q, hq, e'⟩ := ht₀ _ (hn.trans (hu.2.antisymm h4))
      exact disjoint_left.1 hCV hp (B.injective_inclusion (e'.trans h3) ▸ hq)
    rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · rcases hu.2.lt_or_eq with hu1 | rfl
      · refine B.turn_notMem_range_inclusion hH hs hg hg1 (z := u * a) ?_
          (s := -s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ ⟨p, ?_⟩
        · rwa [norm_mul, ha, mul_one, Complex.norm_real, Real.norm_of_nonneg hu.1]
        · rw [← hT.turn_neg s (B.inclusion p), ← e, hα]
      · exact h2 1 (by simp) (hαβ ▸ e)
    · exact h2 u hu e
  obtain ⟨η₁, hη₁, h2⟩ := B.exists_forall_tube_notMem hC hCρ hR.isClosed h1
  obtain ⟨η₂, hη₂, h3⟩ : ∃ η > (0 : ℝ), ∀ p ∈ C, (ρ (B.inclusion p)).im ≤ -η := by
    have h4 : ContinuousOn (fun p => -(ρ (B.inclusion p)).im) C := fun p hp => by
      have h5 := ((hs.angle _ (notMem_binding (B.inclusion_notMem_openTube p))).1.continuousAt).comp
        hBi.continuousAt
      exact (Complex.continuous_im.continuousAt.comp h5).neg.continuousWithinAt
    obtain ⟨η, hη, h5⟩ := hC.exists_forall_le' h4 (a := 0) fun p hp => neg_pos.2 (hCρ p hp)
    exact ⟨η, hη, fun p hp => le_neg_of_le_neg (h5 p hp)⟩
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun ψ hψ => ?_⟩
  let J : Set X.carrier := (fun q : ℝ × X.carrier => B.turn q.1 q.2) '' (Icc (-π) 0 ×ˢ R)
  have hJ : IsClosed J := ((isCompact_Icc.prod hR).image hT.isPageTurn.1).isClosed
  refine ⟨interior {x | c x = 0} \ J, isOpen_interior.sdiff hJ, fun p hp => ?_, fun D hD hDc => ?_⟩
  · obtain ⟨hρ, hb, hcp, hcase⟩ := hψ p ((h3 p hp).trans (neg_le_neg (min_le_right _ _)))
    refine ⟨mem_interior_iff_mem_nhds.2 hcp, ?_⟩
    rintro ⟨⟨s, y⟩, ⟨hs', hy⟩, e⟩
    have hyp : y ∈ openPage K ρ := by
      rcases hy with ⟨u, -, rfl⟩ | ⟨u, hu, rfl⟩
      · exact hαp u
      · refine hβp u (hu.1.lt_of_ne fun h0 => hb ?_)
        have h4 : K 0 t₀ ∈ ⋃ i, range (K i) := mem_iUnion.2 ⟨0, t₀, rfl⟩
        rw [← e, ← h0, hβ0]
        change B.turn s (K 0 t₀) ∈ _
        rwa [hT.isPageTurn.2.2.1 s _ h4]
    have hs0 : s = 0 := by
      have h4 := congrArg ρ e
      rw [hρ, hT.angle_turn hyp.1 hyp.2, neg_inj] at h4
      have h5 := congrArg Complex.re h4
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h5
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs'.1, Real.pi_pos])
        (by linarith [hs'.2, Real.pi_pos])).1 h5
    rw [hs0] at e
    have e' : y = ψ (B.inclusion p) := (hT.isPageTurn.2.1 y).symm.trans e
    rw [e'] at hy
    rcases hcase with ⟨s, hs, e⟩ | ⟨t, w, l, hl, hlη, -, hw, -, e, e''⟩
    · exact h1 p hp s ⟨hs.1, hs.2.trans Real.pi_pos⟩ (e ▸ hy)
    · exact h2 p hp t w l hl (hlη.trans (min_le_left _ _)) hw e (e'' ▸ hy)
  · have hDJ : ∀ y ∈ R, ∀ s ∈ Icc (-π) 0, B.turn s y ∉ D := fun y hy s hs' hm =>
      (hD hm).2 ⟨(s, y), ⟨hs', hy⟩, rfl⟩
    refine hc.exists_isBendOff hs hG hGc hDc (fun x hx =>
        (interior_subset (hD hx).1 : x ∈ {x | c x = 0}))
      (S := H (-(π / 2)) '' (α '' Icc 0 1 ∪ β '' Ioc 0 1)) ?_ ?_ ?_ (i := 0) (t₀ := t₀) ?_ ?_
    · refine IsPreconnected.image ?_ _ (H _).continuous.continuousOn
      exact (isPreconnected_Icc.image _ hαc.continuousOn).union (β 1)
        ⟨1, by simp, hαβ⟩ ⟨1, by simp, rfl⟩ (isPreconnected_Ioc.image _ hβc.continuousOn)
    · rintro _ ⟨y, hy, rfl⟩
      have hyp : y ∈ openPage K ρ := by
        rcases hy with ⟨u, -, rfl⟩ | ⟨u, hu, rfl⟩
        exacts [hαp u, hβp u hu.1]
      have hyR : y ∈ R := hy.imp_right fun hy => image_mono Ioc_subset_Icc_self hy
      refine ⟨hs.turn_notMem _ hyp.2, ?_, fun s hs' => ?_⟩
      · rw [hs.angle_turn _ hyp.2, hyp.1, Circle.coe_exp]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, neg_mul_neg,
          mul_one]
      · rw [← hs.add, hH]
        exact hDJ y hyR _ ⟨by linarith [(abs_le.1 hs').1], by linarith [(abs_le.1 hs').2]⟩
    · exact ⟨H (-(π / 2)) (g 0), ⟨0, by simp, by simp⟩, α 0, Or.inl ⟨0, by simp, rfl⟩, by simp [hα]⟩
    · have h4 : β 0 ∈ closure (β '' Ioc 0 1) := image_closure_subset_closure_image hβc
        ⟨0, by rw [closure_Ioc zero_ne_one]; simp, rfl⟩
      have h5 : H (-(π / 2)) (β 0) = B.tube 0 (t₀, 0) := by
        rw [hβ0, B.tube.core]
        exact hs.turn_binding _ (mem_iUnion.2 ⟨0, t₀, rfl⟩)
      exact h5 ▸ image_closure_subset_closure_image (H _).continuous
        ⟨_, closure_mono subset_union_right h4, rfl⟩
    · have h4 := hDJ (β 0) (Or.inr ⟨0, by simp, rfl⟩) 0 ⟨by linarith [Real.pi_pos], le_rfl⟩
      rwa [hT.isPageTurn.2.1, hβ0, ← B.tube.core] at h4

end FurtherProofs.ContactClass.BookFrame

end
