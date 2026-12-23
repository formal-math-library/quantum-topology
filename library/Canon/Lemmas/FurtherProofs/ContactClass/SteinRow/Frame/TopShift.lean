/-
Lemmas only: the top of a product over a surface with rim is moved off a disc, with known rim.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.TopShift

/-!
# Moving the top of a product off a disc, seen on the rim

In the product of a compact surface with an interval the walls over a given set are moved off a
disc of the top.  Over the rim of the surface the map that does it halves the height.

## Main results

* `FurtherProofs.ContactClass.exists_topShift_rim`: the map of the product.
-/

open Set Metric Function FarFloer.LensSpace

noncomputable section

namespace FurtherProofs.ContactClass

/-- At the outer edge the inverse bend doubles the lower half of the height. -/
theorem bendSquare_back_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    bendSquare bendBack (1, s) = (1, 2 * s) := by
  obtain ⟨h0, h1⟩ := hs
  grind [bendSquare, bendBack]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X] {Y R : Set X} {c : X × ℝ → X}

/-- **The top moved off a disc.**  A map of the product, fixed on the bottom, halving the height
over the rim and keeping the boundary, after which the walls over `A` miss the compact set `D` of
the top. -/
theorem exists_topShift_rim (h : IsRimCollar Y R c) {δ : ℂ → X}
    (hδc : ContinuousOn δ (closedBall 0 1))
    (hδi : InjOn δ (closedBall 0 1)) (hδY : MapsTo δ (closedBall 0 1) Y)
    (hδo : IsClosed (Y \ δ '' ball 0 1)) (hδR : Disjoint R (δ '' ball 0 1)) {D : Set X}
    (hD : IsCompact D) (hDY : D ⊆ Y) (hpush : ∀ q ∈ D, collarPush c R q ∈ δ '' ball 0 1)
    {A : Set X} (hA : IsClosed A) (hne : ∃ z ∈ ball (0 : ℂ) 1, δ z ∉ A) :
    ∃ Ξ : X × ℝ → X × ℝ, ContinuousOn Ξ (Y ×ˢ Icc 0 1) ∧
      BijOn Ξ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) ∧ (∀ q ∈ Y, Ξ (q, 0) = (q, 0)) ∧
      (∀ q ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, Ξ (q, t) = (q, t / 2)) ∧
      (∀ p ∈ Y ×ˢ Icc (0 : ℝ) 1, p.1 ∈ R ∨ p.2 = 0 ∨ p.2 = 1 →
        (Ξ p).1 ∈ R ∨ (Ξ p).2 = 0 ∨ (Ξ p).2 = 1) ∧
      ∀ q ∈ A ∩ Y, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ξ (q, t) ≠ (x, 1) := by
  set β := collarBend c R bendBack with hβ
  have hback : ∀ {p : X × ℝ}, p.2 ∈ Icc (0 : ℝ) 1 → collarBend c R bendFwd (β p) = p :=
    h.collarBend_collarBend (fun N L => bendBack_mem) fun N L => bendFwd_bendBack
  have hbij : BijOn β (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) :=
    InvOn.bijOn (f' := collarBend c R bendFwd) ⟨fun p hp => hback hp.2, fun p hp =>
      h.collarBend_collarBend (fun N L => bendFwd_mem) (fun N L => bendBack_bendFwd) hp.2⟩
      (h.mapsTo_collarBend (Or.inr rfl)) (h.mapsTo_collarBend (Or.inl rfl))
  have hβc := h.continuousOn_collarBend (f := bendBack) (Or.inr rfl)
  have hβR : ∀ q ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, β (q, t / 2) = (q, t) := fun q hq t ht => by
    have he := h.collarBend_apply bendBack hq (left_mem_Icc.2 zero_le_one) (t / 2)
    rw [h.apply_zero q hq, sub_zero, bendSquare_back_one ⟨div_nonneg ht.1 zero_le_two,
        div_le_div_of_nonneg_right ht.2 zero_le_two⟩,
      sub_self, h.apply_zero q hq] at he
    exact he.trans (Prod.ext rfl (by dsimp only; ring))
  have hK : IsCompact (collarPush c R '' D) := by
    refine hD.image_of_continuousOn ?_
    refine (hβc.fst.comp (f := fun q : X => (q, (1 : ℝ))) (by fun_prop) fun q hq =>
      ⟨hDY hq, zero_le_one, le_rfl⟩).congr fun q _ => ?_
    exact (congrArg Prod.fst (h.collarBend_back_one (q := q))).symm
  obtain ⟨σ, hσc, hσb, hσs, hσ0, hσR, hσA⟩ := exists_discIsotopy
    hδc hδi hδY hδo hδR hK (image_subset_iff.2 hpush) hA hne
  set Ψ := σ ∘ β with hΨ
  have hΨb : BijOn Ψ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) := hσb.comp hbij
  set Ξ := invFunOn Ψ (Y ×ˢ Icc 0 1)
  have hinv : InvOn Ξ Ψ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) := hΨb.invOn_invFunOn
  have hΞb : BijOn Ξ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) :=
    hinv.symm.bijOn (hΨb.surjOn.mapsTo_invFunOn) hΨb.mapsTo
  refine ⟨Ξ, ?_, hΞb, fun q hq => ?_, fun q hq t ht => ?_, fun p hp hb => ?_,
    fun q hq t ht x hx he => ?_⟩
  · have hc := Jordan.continuousOn_invFunOn (h.isCompact_surface.prod isCompact_Icc)
      (hσc.comp hβc hbij.mapsTo) hΨb.injOn
    rwa [hΨb.image_eq] at hc
  · have h0 : Ψ (q, 0) = (q, 0) := by
      rw [hΨ, comp_apply, hβ, h.collarBend_zero (Or.inr rfl), hσ0 q hq]
    conv_lhs => rw [← h0]
    exact hinv.1 ⟨hq, le_rfl, zero_le_one⟩
  · have h0 : Ψ (q, t / 2) = (q, t) := by rw [hΨ, comp_apply, hβR q hq t ht, hσR q hq t ht]
    conv_lhs => rw [← h0]
    exact hinv.1 ⟨h.rim_subset hq, div_nonneg ht.1 zero_le_two, (div_le_one₀ zero_lt_two).2
        (ht.2.trans one_le_two)⟩
  · -- the boundary is kept
    obtain ⟨y, hy, rfl⟩ := hΨb.surjOn hp
    rw [hinv.1 hy]
    have hβy := hbij.mapsTo hy
    have hb' : (β y).1 ∈ R ∨ (β y).2 = 0 ∨ (β y).2 = 1 := by
      rw [hΨ, comp_apply, hσs _ hβy] at hb
      refine hb.imp_left fun hm => ?_
      have hfix := hσR _ hm _ hβy.2
      rw [show ((σ (β y)).1, (β y).2) = σ (β y) from Prod.ext rfl (hσs _ hβy).symm] at hfix
      rwa [← hσb.injOn (hσb.mapsTo hβy) hβy hfix]
    have := h.collarBend_boundary (f := bendFwd) (Or.inl rfl) hβy.2 hb'
    rwa [hback hy.2] at this
  · have h1 := congrArg Ψ he
    rw [hinv.2 ⟨hq.2, ht⟩, hΨ, comp_apply, hβ, h.collarBend_back_one] at h1
    exact hσA _ (mem_image_of_mem _ hx) ((congrArg Prod.fst h1).symm ▸ hq.1)

end FurtherProofs.ContactClass
