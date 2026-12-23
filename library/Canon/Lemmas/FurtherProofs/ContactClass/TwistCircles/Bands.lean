/-
The bands of the strips on the double of a page, before and after a twist is removed.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.AnnulusStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.SlowStrip
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Strips

/-!
# The bands of the strips and the twist

The strips of a page with their half turns are bands on the double of the page.  When the twist of
an annulus is removed from the open book, the half turn forward does not change.  The half turn back
changes by the twist, so only the band that crosses the annulus changes, off the page.

## Main definitions

* `FurtherProofs.ContactClass.IsPageBands C Φ F K G`: the bands `G` are the strips `F` with their
  half turns.

## Main results

* `FurtherProofs.ContactClass.IsPageSurface.exists_isPageBands`
* `FurtherProofs.ContactClass.IsPageBands.range_graphCircle`
* `FurtherProofs.ContactClass.IsUntwisted.turnBand_lower`
* `FurtherProofs.ContactClass.IsUntwisted.turnBand_upper`
* `FurtherProofs.ContactClass.IsUntwisted.exists_turnBand_ne`
-/

open Set Function FarFloer.Contact FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N} {κ : Type*} {δ : ℝ} {F : κ → ℝ × ℝ → M}

/-- On the surface `S`, embedded at height zero of the collar `C`, the bands `G` are the strips `F`
followed by their images under `K`. -/
structure IsPageBands {S X M κ : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (C : X × ℝ → M)
    (Φ : S → X) (F : κ → ℝ × ℝ → M) (K : M → M) (G : κ → ℝ × ℝ → S) : Prop where
  /-- The maps are bands. -/
  isBand : ∀ i, Isotopy.IsBand (G i)
  /-- They are the strips with their images. -/
  apply_eq : ∀ i p, Diag.level C (Φ (G i p)) = turnBand (F i) K p

/-- **The strips with their half turns are bands on the double of the page.** -/
theorem IsPageSurface.exists_isPageBands {S X : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace X] [CompactSpace X] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} (hC : IsPageSurface o L ρ oX C)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hF : IsStripSystem ρ T δ F) {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hK : IsHalfTurn ρ T K) : ∃ G : κ → ℝ × ℝ → S, IsPageBands C Φ F K G := by
  obtain ⟨G, hG, -, hGF⟩ := exists_isBand hF hK
    (hC.contMDiff_level.comp Φ.contMDiff) (hC.isEmbedding_level.injective.comp Φ.injective)
    ((Φ.surjective.range_comp _).trans hC.range_level) fun f hf => by
      have h1 := Φ.symm.contMDiff.comp (hC.contMDiff_of_comp (g := Φ ∘ f) hf)
      rwa [show Φ.symm ∘ Φ ∘ f = f from funext fun p => Φ.symm_apply_apply _] at h1
  exact ⟨G, hG, hGF⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The circles of the bands.**  At heights that are a function of the cosine a circle consists of
an arc of the strip and its image. -/
theorem IsPageBands.range_graphCircle {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {C : X × ℝ → M} {Φ : S → X} {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {G : κ → ℝ × ℝ → S}
    (hG : IsPageBands C Φ F K G) (hF : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ)
    (η : ℝ → ℝ) :
    range (fun s => Diag.level C (Φ (Surgery.graphCircle (G i) (fun t => η (Real.cos t)) s))) =
      cosArc (F i) η ∪ K '' cosArc (F i) η := by
  refine Eq.trans ?_ (range_turnBand_cos hF hK i η)
  rw [← comp_def (fun x => Diag.level C (Φ x)), range_comp, Surgery.range_graphCircle
    ((hG.isBand i).periodic_graph fun t => by simp), ← range_comp]
  exact congrArg range (funext fun t => hG.apply_eq i _)

/-- The half turn back of a set. -/
theorem IsTurnedBook.image_turn_neg_pi (h : IsTurnedBook o T ρ H) (Y : Set M) :
    H (-π) '' Y = H π ⁻¹' Y := by
  refine congrFun (image_eq_preimage_of_inverse (fun x => ?_) fun x => ?_) _
  · rw [← h.map_add, add_neg_cancel, h.turn_zero]
  · rw [← h.map_add, neg_add_cancel, h.turn_zero]

namespace IsUntwisted

variable (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) (h : IsTurnedBook o T ρ H)
  (h' : IsTurnedBook o' T' ρ' H') (hA : IsTwistAnnulus o L ρ A)

include hU h h' hA

/-- The half turn forward of the closed page does not change. -/
theorem turn_pi {q : M} (hq : q ∈ L.carrier ∨ ρ q = -1) : H' π (ι q) = ι (H π q) := by
  by_cases hL : q ∈ L.carrier
  · rw [h.turn_of_mem π hL, h'.turn_of_mem π (hU.mem_carrier_iff.2 hL)]
  · exact hU.turn_lower h hA hL (hq.resolve_left hL)

/-- The half turn back of the closed page changes by the twist. -/
theorem turn_neg_pi {q : M} (hq : q ∈ L.carrier ∨ ρ q = -1) :
    H' (-π) (ι q) = ι (H (-π) (annulusTwist A q)) := by
  by_cases hL : q ∈ L.carrier
  · have hfix : annulusTwist A q = q := annulusTwist_eq_self fun z h1 h2 h3 =>
      (hA.mapsTo ⟨by linarith, by linarith⟩).2 (show A z ∈ L.carrier from h3 ▸ hL)
    rw [hfix, h.turn_of_mem _ hL, h'.turn_of_mem _ (hU.mem_carrier_iff.2 hL)]
  · have hr := hA.annulusTwist_mem ⟨hq.resolve_left hL, hL⟩
    have h1 : ρ (H (-π) (annulusTwist A q)) = 1 := by
      rw [h.angle_turn _ hr.2, show ρ (annulusTwist A q) = -1 from hr.1, Circle.coe_exp,
        Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        neg_one_mul, neg_neg]
    have h2 := hU.turn_upper h hA (p := q) (h.turn_notMem (-π) hr.2) h1 (by
      rw [← h.map_add, add_neg_cancel, h.turn_zero])
    rw [← h2, ← h'.map_add, neg_add_cancel, h'.turn_zero]

/-- **The bands with the half turn forward do not change.** -/
theorem turnBand_lower (hF : IsStripSystem ρ T δ F) (i : κ) (p : ℝ × ℝ) :
    turnBand (ι ∘ F i) (H' π) p = ι (turnBand (F i) (H π) p) := by
  rw [turnBand, turnBand]
  split_ifs
  · rfl
  · exact hU.turn_pi h h' hA (hF.mem_closedPage i (mem_box p))

/-- **The bands with the half turn back change by the twist.** -/
theorem turnBand_upper (hF : IsStripSystem ρ T δ F) (i : κ) (p : ℝ × ℝ) :
    turnBand (ι ∘ F i) (H' (-π)) p = if 0 ≤ Real.sin p.1 then ι (turnBand (F i) (H (-π)) p)
      else ι (H (-π) (annulusTwist A (F i (Real.arccos (Real.cos p.1) / π, stripHeight p.2)))) := by
  rw [turnBand, turnBand]
  split_ifs
  · rfl
  · exact hU.turn_neg_pi h h' hA (hF.mem_closedPage i (mem_box p))

/-- **The twist is positive.**  A circle that climbs slowly in the band that crosses the annulus
misses, after the twist and off the page, the circle at the height that it passes. -/
theorem exists_turnBand_ne (hF : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T (H (-π)))
    (hK' : IsHalfTurn ρ' T' (H' (-π))) {i₀ : κ} {s₁ s₂ e : ℝ} {r : ℝ → ℝ}
    (hs : IsAnnulusStrip A F i₀ s₁ s₂ e r) (c : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀, ∀ t s : ℝ, Real.sin t ≤ 0 →
      turnBand (ι ∘ F i₀) (H' (-π)) (t, slowHeight c ε k t) ≠
        ι (turnBand (F i₀) (H (-π)) (s, c)) := by
  have hF' := hU.isStripSystem h hA hF
  obtain ⟨ε₀, hε₀, hne⟩ := hs.exists_annulusTwist_ne hA.injOn (hF.injOn i₀) c
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε k hk t s ht he => ?_⟩
  have hk' := abs_lt.2 hk
  have hε' := hε.2.trans_le (min_le_left _ _)
  set v := slowHeight c ε k t with hv
  have he' := he
  rw [hU.turnBand_upper h h' hA hF] at he
  rcases ht.eq_or_lt with h0 | h0
  · rw [if_pos h0.ge] at he
    have h1 : v = c := (turnBand_injective hF hK (i := i₀) (j := i₀) (p := (t, v)) (q := (s, c))
      (hU.bijective.1 he)).2.1
    have h2 : ε * (k - Real.cos t) = 0 := by
      rw [hv, slowHeight] at h1
      linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left hε.1.ne'
    have h4 := hk'.trans_le (min_le_right _ _)
    rw [sub_eq_zero.1 h3] at h4
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h5 | h5 <;> norm_num [h5] at h4
  · have h1 : Real.sin s < 0 := by
      have h2 := turnBand_mem hF' hK' i₀ (t, v)
      have h3 : ρ' (turnBand (ι ∘ F i₀) (H' (-π)) (t, v)) = 1 ∧
          turnBand (ι ∘ F i₀) (H' (-π)) (t, v) ∉ L'.carrier := by
        rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2, h3⟩
        · exact absurd h2 h0.ne
        · exact absurd h2 h0.not_gt
        · exact ⟨h3, h2⟩
      rw [he', hU.angle_apply] at h3
      rcases turnBand_mem hF hK i₀ (s, c) with ⟨-, h4⟩ | ⟨-, -, h4⟩ | ⟨h4, -⟩
      · exact absurd (hU.mem_carrier_iff.2 h4) h3.2
      · have h5 := h4.symm.trans h3.1
        norm_num [Complex.ext_iff] at h5
      · exact h4
    rw [if_neg h0.not_ge, turnBand, if_neg h1.not_ge] at he
    have h3 := (H (-π)).injective (hU.bijective.1 he)
    refine hne ε ⟨hε.1, hε'⟩ k (abs_lt.1 (hk'.trans_le (min_le_left _ _))) _ (mem_box (t, v)).1 _
      (mem_box (s, c)).1 (Eq.trans ?_ h3)
    rw [slowHeight, mul_div_cancel₀ _ Real.pi_pos.ne',
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
    rfl

end IsUntwisted

end FurtherProofs.ContactClass
