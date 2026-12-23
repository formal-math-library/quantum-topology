/-
Lemmas only: tunnels in a page of an open book with strips.
-/
import Canon.Lemmas.Analysis.SupportedLinearisation
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageDiscs
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageTunnels
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Move
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips

/-!
# Tunnels in a page of an open book with strips

The strips of a page of an open book of a knot sweep tunnels for a thin tube of the knot.  The thin
tube is blown up to the given one inside the tube of twice the radius, along the rays of the discs;
this keeps all pages, and the tunnels become tunnels for the given tube.

## Main results

* `FurtherProofs.ContactClass.isPageTunnels_turn`: another turn for the tunnels.
* `FurtherProofs.ContactClass.IsStripBook.exists_isPageTunnels`: the tunnels.
-/

open Set Metric Function Manifold3.TunnelFilling FarFloer.LensSpace FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A diffeomorphism of the plane that keeps the rays, multiplies by `κ` up to radius `3 / 2` and is
the identity from radius two. -/
theorem exists_diffeomorph_shrink {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ Q : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ w, ‖w‖ ≤ 3 / 2 → Q w = κ * w) ∧
      (∀ w, 2 ≤ ‖w‖ → Q w = w) ∧ ∀ w, ∃ b : ℝ, 0 < b ∧ Q w = b * w := by
  obtain ⟨Q, a, hQa, hQr, hQR⟩ := SupportedLinearisation.exists_radial_shrink (E := ℂ) hκ hκ1
    (r := 3 / 2) (R := 2) (by norm_num) (by norm_num)
  have hQ0 : Q 0 = 0 := by rw [hQa, smul_zero]
  refine ⟨Q, fun w hw => by rw [hQr w hw, Complex.real_smul], hQR, fun w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨1, one_pos, by rw [hQ0, mul_zero]⟩
  refine ⟨a ‖w‖, ?_, by rw [hQa, Complex.real_smul]⟩
  by_contra! hle
  have hw0 := norm_pos_iff.2 hw
  have hf : ∀ x : ℝ, 0 ≤ x → Q x = ((a x * x : ℝ) : ℂ) := fun x hx => by
    rw [hQa, Complex.norm_real, Real.norm_of_nonneg hx, Complex.real_smul, Complex.ofReal_mul]
  have hx0 : 0 < min ‖w‖ 1 := lt_min hw0 one_pos
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc' (f := fun x : ℝ => (Q x).re)
    (min_le_left ‖w‖ 1) (Complex.continuous_re.comp
      (Q.continuous.comp Complex.continuous_ofReal)).continuousOn (show (0 : ℝ) ∈ _ from ⟨by
        rw [hf _ hw0.le, Complex.ofReal_re]
        exact mul_nonpos_of_nonpos_of_nonneg hle hw0.le, by
        rw [hQr _ (by
          rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
          linarith [min_le_right ‖w‖ 1]), Complex.smul_re, Complex.ofReal_re]
        exact (mul_pos hκ hx0).le⟩)
  have hx' := hx0.trans_le hx.1
  refine hx'.ne' (Complex.ofReal_eq_zero.1 (Q.injective (show Q x = Q 0 from ?_)))
  rw [hQ0, hf x hx'.le, Complex.ofReal_eq_zero]
  simpa [hf x hx'.le] using e

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T T' : Knot.Tube K} {θ : M → ℂ}

/-- A diffeomorphism that shrinks the tube inside that of twice the radius, along the rays of the
discs: it keeps the pages and the parts of the closed page of angle `π` that are radial there. -/
theorem exists_tubeShrink [T2Space M]
    (hT : ∀ t (w : ℂ), w ≠ 0 → θ (T 0 (t, w)) = w / (‖w‖ : ℂ)) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      (∀ t (w : ℂ), ‖w‖ ≤ 3 / 2 → Φ (T 0 (t, w)) = T 0 (t, κ * w)) ∧
      (∀ x, (∀ t (w : ℂ), ‖w‖ ≤ 2 → T 0 (t, w) ≠ x) → Φ x = x) ∧ (∀ x, θ (Φ x) = θ x) ∧
      ∀ A ⊆ (⋃ j, range (K j)) ∪ {x | θ x = -1},
        (∀ t, ∀ s ∈ Icc (0 : ℝ) 2, T 0 (t, -(s : ℂ)) ∈ A →
          ∀ s' ∈ Icc (0 : ℝ) 2, T 0 (t, -(s' : ℂ)) ∈ A) → Φ '' A = A := by
  obtain ⟨Q, hQ, hQ2, hQb⟩ := exists_diffeomorph_shrink hκ hκ1
  have h1 : ∀ w, 2 < ‖w‖ → Q w = w := fun w hw => hQ2 w hw.le
  have h2 : ∀ w, 2 < ‖w‖ → Q.symm w = w := fun w hw =>
    (Q.toEquiv.symm_apply_eq).2 (h1 w hw).symm
  have hinv : ∀ f g : ℂ → ℂ, LeftInverse g f → (∀ w, 2 < ‖w‖ → f w = w) →
      (∀ w, 2 < ‖w‖ → g w = w) → LeftInverse (T.discMove 0 g) (T.discMove 0 f) := by
    intro f g hgf hf hg x
    by_cases hx : ∃ p, T 0 p = x
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx
      rw [T.discMove_apply, T.discMove_apply, hgf]
    · have hx' : ∀ t (w : ℂ), ‖w‖ ≤ 2 → T 0 (t, w) ≠ x := fun t w _ e => hx ⟨_, e⟩
      rw [T.discMove_of_forall_ne 0 hf hx', T.discMove_of_forall_ne 0 hg hx']
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, ∀ x, Φ x = T.discMove 0 Q x :=
    ⟨⟨⟨_, _, hinv _ _ Q.left_inv h1 h2, hinv _ _ Q.right_inv h2 h1⟩,
      T.contMDiff_discMove 0 Q.contMDiff.contDiff h1,
      T.contMDiff_discMove 0 Q.symm.contMDiff.contDiff h2⟩, fun _ => rfl⟩
  have hfix : ∀ x, (∀ t (w : ℂ), ‖w‖ ≤ 2 → T 0 (t, w) ≠ x) → Φ x = x := fun x hx =>
    (hΦ x).trans (T.discMove_of_forall_ne 0 h1 hx)
  have hray : ∀ t (w : ℂ), ‖w‖ ≤ 2 → ∃ b : ℝ, 0 < b ∧ ‖(b : ℂ) * w‖ ≤ 2 ∧
      Φ (T 0 (t, w)) = T 0 (t, b * w) := fun t w hw => by
    obtain ⟨b, hb, e⟩ := hQb w
    refine ⟨b, hb, ?_, by rw [hΦ, T.discMove_apply, e]⟩
    by_contra! hlt
    rw [← e] at hlt
    exact hlt.not_ge ((congrArg norm (Q.injective (h1 _ hlt))).trans_le hw)
  refine ⟨Φ, fun t w hw => by rw [hΦ, T.discMove_apply, hQ w hw], hfix, fun x => ?_,
    fun A hA hrad => ?_⟩
  · by_cases hx : ∀ t (w : ℂ), ‖w‖ ≤ 2 → T 0 (t, w) ≠ x
    · rw [hfix x hx]
    push Not at hx
    obtain ⟨t, w, hw, rfl⟩ := hx
    obtain ⟨b, hb, -, e⟩ := hray t w hw
    rw [e]
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [mul_zero]
    have hb' := Complex.ofReal_ne_zero.2 hb.ne'
    rw [hT t _ (mul_ne_zero hb' hw0), hT t w hw0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hb.le, Complex.ofReal_mul, mul_div_mul_left _ _ hb']
  · -- a point of `A` in the tube is on a ray of angle `π`
    have hneg : ∀ t (w : ℂ), T 0 (t, w) ∈ A → w = -(‖w‖ : ℂ) := fun t w hm => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      rcases hA hm with hm | hm
      · obtain ⟨j, s, e⟩ := mem_iUnion.1 hm
        rw [← T.core] at e
        exact absurd (T.injective e).2.1.symm hw
      · have e := hm.symm.trans (hT t w hw)
        rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), neg_one_mul] at e
        exact e.symm
    have hiff : Φ ⁻¹' A = A := ext fun x => by
      by_cases hx : ∀ t (w : ℂ), ‖w‖ ≤ 2 → T 0 (t, w) ≠ x
      · rw [mem_preimage, hfix x hx]
      push Not at hx
      obtain ⟨t, w, hw, rfl⟩ := hx
      obtain ⟨b, hb, hbw, e⟩ := hray t w hw
      have hs : ‖w‖ ∈ Icc (0 : ℝ) 2 := ⟨norm_nonneg w, hw⟩
      have hs' : ‖(b : ℂ) * w‖ ∈ Icc (0 : ℝ) 2 := ⟨norm_nonneg _, hbw⟩
      have hiff' : w = -(‖w‖ : ℂ) ↔ (b : ℂ) * w = -(‖(b : ℂ) * w‖ : ℂ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, Complex.ofReal_mul, ← mul_neg,
          mul_right_inj' (Complex.ofReal_ne_zero.2 hb.ne')]
      rw [mem_preimage, e]
      constructor <;> intro hm
      · have h3 := hneg _ _ hm
        rw [h3] at hm
        rw [hiff'.2 h3]
        exact hrad t _ hs' hm _ hs
      · have h3 := hneg _ _ hm
        rw [h3] at hm
        rw [hiff'.1 h3]
        exact hrad t _ hs hm _ hs'
    conv_lhs => rw [← hiff]
    exact image_preimage_eq A Φ.surjective

/-- A diffeomorphism that carries one tube to another of the same link fixes the link, and it
carries the solid tori, open and closed, to each other. -/
theorem tube_map {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ∀ t (w : ℂ), ‖w‖ ≤ 1 → Φ (T 0 (t, w)) = T' 0 (t, w)) :
    (∀ x ∈ ⋃ j, range (K j), Φ x = x) ∧ (∀ x, Φ x ∈ ⋃ j, range (K j) ↔ x ∈ ⋃ j, range (K j)) ∧
      Φ '' T.closedTube = T'.closedTube ∧ Φ '' T.openTube = T'.openTube := by
  have hfix : ∀ x ∈ ⋃ j, range (K j), Φ x = x := fun x hx => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim j 0
    rw [← T.core 0 t, hΦ t 0 (by simp), T'.core, T.core]
  have himg : ∀ s ⊆ closedBall (0 : ℂ) 1,
      Φ '' (⋃ i, T i '' (univ ×ˢ s)) = ⋃ i, T' i '' (univ ×ˢ s) := fun s hs => by
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    obtain rfl := Subsingleton.elim j 0
    rw [image_image]
    exact image_congr fun p hp => hΦ p.1 p.2 (mem_closedBall_zero_iff.1 (hs hp.2))
  exact ⟨hfix, fun x =>
    ⟨fun hx => (show Φ x = x from Φ.injective (hfix _ hx)) ▸ hx, fun hx => (hfix x hx).symm ▸ hx⟩,
    himg _ Subset.rfl, himg _ ball_subset_closedBall⟩

/-- A diffeomorphism that is the identity off the tube of twice the radius preserves the
orientation. -/
theorem preserves_of_eq_off_tube [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hΦ : ∀ x, (∀ t (w : ℂ), ‖w‖ ≤ 2 → T 0 (t, w) ≠ x) → Φ x = x) : o.Preserves o Φ := by
  have hC : ∀ t (w : ℂ), ‖w‖ ≤ 2 ↔ T 0 (t, w) ∈ (T.scale 2 two_ne_zero).closedTube := fun t w => by
    have e : T 0 (t, w) = T.scale 2 two_ne_zero 0 (t, w / 2) := by
      rw [T.scale_apply]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero]
    rw [e, Knot.Tube.apply_mem_closedTube_iff, norm_div, Complex.norm_ofNat, div_le_one two_pos]
  refine o.preserves_diffeomorph_of_eq_off (by simp) Φ (isPreconnected_range (T.continuous 0))
    (T.scale 2 two_ne_zero).isCompact_closedTube.isClosed ?_ (fun x hx => hΦ x ?_)
    (mem_range_self ((0 : ℝ), (3 : ℂ))) ?_
  · intro x hx
    obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim j 0
    exact ⟨_, (T.scale_apply 2 two_ne_zero 0 p.1 p.2).symm⟩
  · rintro t w hw rfl
    exact hx ((hC t w).1 hw)
  · rw [← hC]
    norm_num

variable {H : ℝ → M ≃ₜ M} {G : Fin d → ℝ × ℝ → M}

/-- A diffeomorphism that keeps the pages and carries one tube to another carries tunnels for the
one to tunnels for the other. -/
theorem isPageTunnels_map (h : IsPageTunnels θ H T G) {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hθ : ∀ x, θ (Φ x) = θ x) (hΦ : ∀ t (w : ℂ), ‖w‖ ≤ 1 → Φ (T 0 (t, w)) = T' 0 (t, w))
    (hT' : ∀ t (w : ℂ), w ≠ 0 → θ (T' 0 (t, w)) = w / (‖w‖ : ℂ)) :
    IsPageTunnels θ (fun u => Φ.toHomeomorph.symm.trans ((H u).trans Φ.toHomeomorph)) T'
      fun i p => Φ (G i p) := by
  obtain ⟨hfix, hK, htube, -⟩ := tube_map hΦ
  have hsymm : ∀ x, Φ (Φ.symm x) = x := Φ.apply_symm_apply
  obtain ⟨hc, h0, hB, hang⟩ := h.isPageTurn
  have hchart : ∀ i, pageTunnel (fun u => Φ.toHomeomorph.symm.trans ((H u).trans Φ.toHomeomorph))
      (fun i p => Φ (G i p)) i = Φ ∘ pageTunnel H G i := fun i => funext fun q =>
    congrArg (fun x => Φ (H _ x)) (Φ.symm_apply_apply _)
  obtain ⟨hl, hd, hp⟩ := h.isTunnelCharts
  refine ⟨h.continuousOn, h.norm_eq_one, hT', ⟨?_, fun x => ?_, fun u x hx => ?_, fun u x hx => ?_⟩,
    fun s t x => ?_, fun u t w hw => ?_, fun i p => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · exact Φ.continuous.comp (hc.comp (continuous_fst.prodMk
      (Φ.symm.continuous.comp continuous_snd)))
  · exact (congrArg Φ (h0 _)).trans (hsymm x)
  · have e : Φ.symm x = x := Φ.injective ((hsymm x).trans (hfix x hx).symm)
    show Φ (H u (Φ.symm x)) = x
    rw [e, hB u x hx, hfix x hx]
  · show θ (Φ (H u (Φ.symm x))) = _
    rw [hθ, hang u _ (fun hm => hx (by rwa [← hK, hsymm] at hm)), ← hθ (Φ.symm x), hsymm]
  · show Φ (H (s + t) (Φ.symm x)) = Φ (H s (Φ.symm (Φ (H t (Φ.symm x)))))
    rw [Φ.symm_apply_apply, h.turn_add]
  · show Φ (H u (Φ.symm (T' 0 (t, w)))) = _
    rw [← hΦ t w hw, Φ.symm_apply_apply, h.turn_tube u t w hw, hΦ]
    rwa [norm_mul, Circle.norm_coe, one_mul]
  · exact ⟨(hθ _).trans (h.mem_page i p).1, fun hm => (h.mem_page i p).2 ((hK _).1 hm)⟩
  · rw [hchart]
    exact ⟨fun q => IsLocalDiffeomorphAt.comp (𝓡 3) M ((hl i).1 q) (Φ.isLocalDiffeomorph _),
      Φ.injective.comp (hl i).2⟩
  · simp only [hchart, range_comp]
    exact (disjoint_image_iff Φ.injective).2 (hd hij)
  · rw [hchart, ← hp i, ← htube, preimage_comp, preimage_image_eq _ (show Injective Φ from
      Φ.injective)]

/-- The turn of tunnels in a page may be replaced by every smooth one that rotates the discs of the
tube. -/
theorem isPageTunnels_turn [IsManifold (𝓡 3) ∞ M] (h : IsPageTunnels θ H T G)
    (hθ : ∀ x ∉ ⋃ j, range (K j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x) {H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H' p.1 p.2)
    (hadd : ∀ s t x, H' (s + t) x = H' s (H' t x))
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn K θ fun u => (H' u).toHomeomorph)
    (htube : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      H' u (T 0 (t, w)) = T 0 (t, (Circle.exp u : ℂ) * w)) :
    IsPageTunnels θ (fun u => (H' u).toHomeomorph) T G := by
  have h0 : IsPageTunnels θ (fun u => (H' u).toHomeomorph) T
      (Fin.elim0 : Fin 0 → ℝ × ℝ → M) :=
    ⟨h.continuousOn, h.norm_eq_one, h.angle_tube, hturn, hadd, htube, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hflat : ∀ i, G i = pageTunnel H G i ∘ fun p : ℝ × ℝ => WithLp.toLp 2 ![0, p.1, p.2] :=
    fun i => funext fun p => (h.pageTunnel_flat i p).symm
  let A : ℝ × ℝ →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![0, p.1, p.2]
      map_add' := fun p p' => by ext k; fin_cases k <;> simp
      map_smul' := fun c p => by ext k; fin_cases k <;> simp }
  have hA : ∀ i, G i = pageTunnel H G i ∘ A := hflat
  have hAi : Injective A := fun p q e => Prod.ext (congrArg (fun v : E3 => v 1) e :)
    (congrArg (fun v : E3 => v 2) e :)
  have hl := fun i => (h.isTunnelCharts.1 i).1
  have hGs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (G i) := fun i => by
    rw [hA]
    exact (hl i).contMDiff.comp A.contMDiff
  have hGi : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G i) p) := fun i p => by
    rw [hA, mfderiv_comp p ((hl i).contMDiff.mdifferentiableAt (by simp))
      A.mdifferentiableAt, A.mfderiv_eq]
    exact ((hl i _).mfderivToContinuousLinearEquiv (by simp)).injective.comp hAi
  -- the first coordinate is told by the angle
  have hkey : ∀ {i j : Fin d} {q q' : E3},
      pageTunnel (fun u => (H' u).toHomeomorph) G i q =
        pageTunnel (fun u => (H' u).toHomeomorph) G j q' → i = j ∧ q = q' := by
    intro i j q q' e
    have e1 := congrArg θ e
    simp only [pageTunnel] at e e1
    rw [h0.angle_turn (h.mem_page i _).1 (h.mem_page i _).2,
      h0.angle_turn (h.mem_page j _).1 (h.mem_page j _).2, neg_inj, Circle.coe_inj] at e1
    have e2 := eq_of_exp_arctan_eq e1
    rw [e2] at e
    obtain ⟨hij, e3⟩ := h.strip_eq_strip ((H' _).injective e)
    refine ⟨hij, ?_⟩
    ext k
    fin_cases k
    exacts [e2, congrArg Prod.fst e3, congrArg Prod.snd e3]
  refine ⟨h.continuousOn, h.norm_eq_one, h.angle_tube, hturn, hadd, htube, h.mem_page,
    fun i => ⟨isLocalDiffeomorph_pageTunnel hH hθ hturn i (hGs i) (hGi i) (h.mem_page i),
      fun q q' e => (hkey e).2⟩, fun i j hij => disjoint_left.2 ?_, fun i => Set.ext fun q => ?_⟩
  · rintro _ ⟨q, rfl⟩ ⟨q', e⟩
    exact hij (hkey e).1.symm
  · refine (h0.turn_mem_tube_iff _ _).2.trans ?_
    rw [← h.pageTunnel_flat i, ← mem_preimage, h.isTunnelCharts.2.2 i]
    rfl

/-- **Tunnels in a page of an open book with strips.**  There are tunnels for the tube of the
binding, with the discs in the page off it.  Their turn is smooth and rotates the discs of a wider
tube.  Their middle lines are the parts off the tube of the middle arcs of another open book with
strips, for the same pages, and these arcs are radial in the wider tube. -/
theorem IsStripBook.exists_isPageTunnels {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {ρ : M → ℂ}
    {δ : ℝ} {F : Fin d → ℝ × ℝ → M} (h : IsStripBook o T ρ δ F) :
    ∃ (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      IsPageTunnels ρ H T G ∧
      (∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 3 / 2 →
        H u (T 0 (t, w)) = T 0 (t, (Circle.exp u : ℂ) * w)) ∧
      (∃ Q a c δ₀ δ₁ δ₂, IsPageDiscs ρ H T G Q a c δ₀ δ₁ δ₂) ∧
      ∃ (T' : Knot.Tube K) (F' : Fin d → ℝ × ℝ → M), IsStripBook o T' ρ δ F' ∧ ∀ i,
        (fun y => G i (0, y)) '' Icc (-1) 1 = (fun s => F' i (s, 0)) '' Icc 0 1 \ T.openTube ∧
        ∀ t, ∀ s ∈ Icc (0 : ℝ) (3 / 2), T 0 (t, -(s : ℂ)) ∈ (fun s => F' i (s, 0)) '' Icc 0 1 →
          ∀ s' ∈ Icc (0 : ℝ) (3 / 2),
            T 0 (t, -(s' : ℂ)) ∈ (fun s => F' i (s, 0)) '' Icc 0 1 := by
  obtain ⟨c, hc, H₁, G, hG₁, -, hline, hrad⟩ :=
    FarFloer.LensSpace.exists_isPageTunnels h.isOpenBook.1 h.apply_tube h.isStripSystem
  obtain ⟨Q, a, hQ⟩ := h.exists_isPageCut
  -- a smooth turn
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ, 0 < r ∧ r = 2 * c := ⟨_, by positivity, rfl⟩
  obtain ⟨H, hH, hadd, hturn, htube⟩ := exists_pageTurn (T := T.scale r hr.ne') h.isOpenBook.1
    fun i t w hw => by
      have hr' := Complex.ofReal_ne_zero.2 hr.ne'
      rw [T.scale_apply, h.apply_tube i t _ (mul_ne_zero hr' hw), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.ofReal_mul, mul_div_mul_left _ _ hr']
  have hturn2 : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → H u (T.scale c hc.ne' 0 (t, w)) =
      T.scale c hc.ne' 0 (t, (Circle.exp u : ℂ) * w) := fun u t w hw => by
    have e := htube 0 (t, w / 2) (by
      rw [norm_div, Complex.norm_ofNat]
      exact (div_le_one two_pos).2 hw) u
    simp only [T.scale_apply, hrc] at e ⊢
    convert e using 3 <;> push_cast <;> ring_nf
  have hG := isPageTunnels_turn hG₁ (fun x hx => (h.isOpenBook.1 x hx).1) hH hadd hturn
    fun u t w hw => hturn2 u t w (hw.trans one_le_two)
  set α : Fin d → ℝ → M := fun i y => F i ((y + 1) / 2, 0)
  have hκ1 : (1 + c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hk : c * (1 + c)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith⟩
  -- the thin tube is made thinner, and then blown up to the given one
  obtain ⟨Φ, hΦ, -, hΦρ, hΦA⟩ := exists_tubeShrink (T := T.scale c hc.ne') hG.angle_tube
    (inv_pos.2 (by positivity)) hκ1.le
  obtain ⟨Ψ, hΨ, hΨ2, hΨρ, -⟩ := exists_tubeShrink (h.apply_tube 0) hk.1 hk.2.le
  have hΨs : ∀ x, ρ (Ψ.symm x) = ρ x := fun x => by rw [← hΨρ, Ψ.apply_symm_apply]
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, ∀ x, Ξ x = Ψ.symm (Φ x) :=
    ⟨Φ.trans Ψ.symm, fun _ => rfl⟩
  have hΞT : ∀ t (w : ℂ), ‖w‖ ≤ 3 / 2 → Ξ (T.scale c hc.ne' 0 (t, w)) = T 0 (t, w) :=
    fun t w hw => by
      rw [hΞ, hΦ t w hw, T.scale_apply, ← mul_assoc, ← Complex.ofReal_mul, ← hΨ t w hw,
        Ψ.symm_apply_apply]
  have hΞ1 : ∀ t (w : ℂ), ‖w‖ ≤ 1 → Ξ (T.scale c hc.ne' 0 (t, w)) = T 0 (t, w) :=
    fun t w hw => hΞT t w (hw.trans (by norm_num))
  have hΞρ : ∀ x, ρ (Ξ x) = ρ x := fun x => by rw [hΞ, hΨs, hΦρ]
  have hΞi : Injective Ξ := Ξ.injective
  obtain ⟨-, hΞK, -, hΞo⟩ := tube_map hΞ1
  have hG' := isPageTunnels_map hG hΞρ hΞ1 (h.apply_tube 0)
  have hQ' : IsPageCut (⋃ j, range (K j)) ρ (Ξ ∘ Q) a fun i y => Ξ (α i y) := by
    refine ⟨Ξ.continuous.comp_continuousOn hQ.continuousOn, ?_, hQ.continuousOn_side,
      hQ.injOn_side, hQ.norm_side, hQ.disjoint_side,
      fun i b s hs => congrArg Ξ (hQ.apply_side i b s hs),
      fun hx hy e => hQ.eq_or_of_apply_eq hx hy (hΞi e),
      fun hx => (hΞK _).trans (hQ.mem_iff hx)⟩
    have e : Ξ ⁻¹' ((⋃ j, range (K j)) ∪ {q | ρ q = -1}) = (⋃ j, range (K j)) ∪ {q | ρ q = -1} :=
      ext fun x => or_congr (hΞK x) (by rw [mem_ofPred_eq, hΞρ, mem_ofPred_eq])
    rw [image_comp, hQ.image_eq]
    conv_lhs => rw [← e]
    exact image_preimage_eq _ Ξ.surjective
  have hαim : ∀ i, (fun y => Ξ (α i y)) '' Icc (-1) 1 = Ξ '' (α i '' Icc (-1) 1) := fun i =>
    (image_image _ _ _).symm
  have hline' : ∀ i, (fun y => Ξ (G i (0, y))) '' Icc (-1) 1 =
      (fun y => Ξ (α i y)) '' Icc (-1) 1 \ T.openTube := fun i => by
    rw [hαim, ← hΞo, ← image_sdiff hΞi, ← hline i, image_image]
  have hrad' : ∀ i t (s : ℝ), s ∈ Icc (0 : ℝ) (3 / 2) →
      (T 0 (t, -(s : ℂ)) ∈ (fun y => Ξ (α i y)) '' Icc (-1) 1 ↔
        T.scale c hc.ne' 0 (t, -(s : ℂ)) ∈ α i '' Icc (-1) 1) := fun i t s hs => by
    rw [hαim, ← hΞT t _ (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2),
      hΞi.mem_set_image]
  have hle : Icc (0 : ℝ) (3 / 2) ⊆ Icc 0 2 := Icc_subset_Icc_right (by norm_num)
  have hrad2 : ∀ i t, ∀ s ∈ Icc (0 : ℝ) (3 / 2),
      T 0 (t, -(s : ℂ)) ∈ (fun y => Ξ (α i y)) '' Icc (-1) 1 → ∀ s' ∈ Icc (0 : ℝ) (3 / 2),
        T 0 (t, -(s' : ℂ)) ∈ (fun y => Ξ (α i y)) '' Icc (-1) 1 := fun i t s hs hm s' hs' =>
    (hrad' i t s' hs').2 (hrad i t s (hle hs) ((hrad' i t s hs).1 hm) s' (hle hs'))
  have hturn' : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 3 / 2 →
      Ξ (H u (Ξ.symm (T 0 (t, w)))) = T 0 (t, (Circle.exp u : ℂ) * w) := fun u t w hw => by
    rw [← hΞT t w hw, Ξ.symm_apply_apply, hturn2 u t w (hw.trans (by norm_num)), hΞT]
    rwa [norm_mul, Circle.norm_coe, one_mul]
  -- the image of the open book with strips
  have harc : ∀ i, (fun s => Ψ.symm (F i (s, 0))) '' Icc 0 1 =
      (fun y => Ξ (α i y)) '' Icc (-1) 1 := fun i => by
    have e := hΦA (α i '' Icc (-1) 1) (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := hx
      rw [← hQ.apply_side i true s hs, ← hQ.image_eq]
      exact mem_image_of_mem Q (hQ.side_mem_closedBall _ hs)) (hrad i)
    rw [hαim, funext hΞ, ← image_image Ψ.symm Φ, e, ← image_image Ψ.symm fun s => F i (s, 0)]
    refine congrArg _ (subset_antisymm ?_ ?_)
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      show F i _ = _
      congr 2
      ring
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hΨo : o.Preserves o Ψ.symm := preserves_of_eq_off_tube o T _ fun x hx =>
    Ψ.injective ((Ψ.apply_symm_apply x).trans (hΨ2 x hx).symm)
  have hKK : K.mapDiffeo Ψ.symm = K := by
    ext i t
    obtain rfl := Subsingleton.elim i 0
    have e := hΨ t 0 (by norm_num)
    rw [mul_zero, T.core] at e
    exact ((Ψ.symm_apply_apply _).symm.trans (congrArg Ψ.symm e)).symm
  obtain ⟨T', hT'⟩ : ∃ T' : Knot.Tube K, IsStripBook o T' ρ δ fun i => Ψ.symm ∘ F i := by
    have hρ : ρ ∘ Ψ.symm.symm = ρ := funext hΨρ
    have := h.mapDiffeo Ψ.symm hΨo
    rw [hρ] at this
    exact hKK ▸ ⟨_, this⟩
  refine ⟨_, _, ?_, hG', hturn', hG'.exists_pageDiscs hQ' (R := 3 / 2) (by norm_num) hturn' hline'
    hrad2, T', _, hT', fun i => ?_⟩
  · exact Ξ.contMDiff.comp (hH.comp (contMDiff_fst.prodMk (Ξ.symm.contMDiff.comp contMDiff_snd)))
  · have e := harc i
    simp only [comp_def]
    rw [e]
    exact ⟨hline' i, hrad2 i⟩

end FurtherProofs.ContactClass

end
