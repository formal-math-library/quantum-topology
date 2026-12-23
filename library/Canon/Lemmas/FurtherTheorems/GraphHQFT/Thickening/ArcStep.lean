/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcChange

/-!
# Matching the thickenings of arcs

Changes of the thickenings of the arcs of a ribbon graph are realised by an isotopy of the manifold
that keeps the graph and the boxes of its coupons.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_arcStep`: the isotopy.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The tube around the middle line of the layer. -/
def tube (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ layer ∧ girth p ≤ δ}

/-- Thin tubes are contained in the box. -/
theorem tube_subset_box {δ : ℝ} (hδ : δ ≤ 1 / 2) : tube δ ⊆ box := by
  rintro p ⟨hp, hpδ⟩
  have h := max_le_iff.1 (hpδ.trans hδ)
  have h₁ := abs_le.1 h.1
  have h₂ := abs_le.1 h.2
  exact ⟨⟨by linarith, by linarith⟩, hp, by linarith, by linarith⟩

/-- Thin tubes around the arcs avoid a given closed set off the graph. -/
theorem eventually_tube {B : Set W.W} (hB : IsClosed B) (hBΓ : Disjoint B Γ.support) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r, ∀ p ∈ tube δ, Γ.arc r p ∉ B := by
  refine eventually_all.2 fun r => ?_
  obtain ⟨ρ, hρ, h⟩ := exists_girth (P := fun p => Γ.arc r p ∉ B) <| by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have h₁ : Γ.arc r (mid t) ∈ Γ.support := .inr (mem_iUnion.2 ⟨r, mid t, ⟨rfl, ht, rfl⟩, rfl⟩)
    filter_upwards [eventually_mem_box t, eventually_nhdsWithin_iff.1
      ((Γ.continuousOn_thick (.inl r) _ (mid_mem_box ht)).eventually_mem
        (hB.isOpen_compl.mem_nhds fun h => disjoint_left.1 hBΓ h h₁))] with p hp hpB hpl
    exact hpB (hp hpl)
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ p hp
  exact h p hp.1 (hp.2.trans_lt hδ.2)

/-- **Matching the thickenings of arcs.**  The maps `g` are the isotopy in the boxes of the arcs. -/
theorem exists_arcStep {B : Set W.W} (hB : IsClosed B) (hBΓ : Disjoint B Γ.support)
    {ψ : Fin Γ.arcs → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : Fin Γ.arcs → ℝ → ℝ}
    {A : Fin Γ.arcs → Set Bool} (hA : ∀ r, (freeEnds Γ r)ᶜ ⊆ A r)
    (hψ : ∀ r, IsArcChange (A r) (ψ r) (τ r)) :
    ∃ (G : I → W.W → W.W) (δ : ℝ) (g : Fin Γ.arcs → I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      Continuous (fun p : I × W.W => G p.1 p.2) ∧ (∀ u, Injective (G u)) ∧ (∀ w, G 0 w = w) ∧
      (∀ u, ∀ w ∈ B, G u w = w) ∧
      (∀ u, MapsTo (G u) ((𝓡∂ (2 + 1)).boundary W.W) ((𝓡∂ (2 + 1)).boundary W.W)) ∧
      (∀ u c, ∀ p ∈ box, G u (Γ.coupon c p) = Γ.coupon c p) ∧ 0 < δ ∧
      (∀ r, ContinuousOn (fun p : I × ℝ × ℝ × ℝ => g r p.1 p.2) (univ ×ˢ layer)) ∧
      (∀ r u, ∀ p ∈ tube δ, g r u p ∈ tube δ ∧ G u (Γ.arc r p) = Γ.arc r (g r u p)) ∧
      (∀ r u, g r u '' midline = midline) ∧
      (∀ r u, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, g r u (mid t) = mid s) ∧
      (∀ r u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z > 0, 0 < (g r u (1 / 2, t, z)).2.2) ∧
      (∀ r, ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → g r 1 p = ψ r p) ∧
      ∀ r u, ∀ e ∈ A r, ∀ p, p.2.1 = level e → g r u p = p := by
  obtain ⟨δ, hδB, hδ, hδ₂⟩ := ((eventually_tube Γ hB hBΓ).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  choose g hgc hgi hg₀ hgδ hg₁ hgm hgl hgz using fun r =>
    exists_arcIsotopy (hψ r).map_mid (hψ r).strictMonoOn (hψ r).map_zero (hψ r).map_one
      (hψ r).deriv (hψ r).map_layer (hψ r).eq_self hδ
  have χ := fun r => (nonempty_thickChart (Γ.isThick_arc r)).some
  have hbox : tube δ ⊆ box := tube_subset_box hδ₂.le
  have hdom : ∀ r, tube δ ⊆ (χ r).dom ∩ within (freeEnds Γ r) := fun r p hp =>
    ⟨(χ r).box_subset (hbox hp), layer_subset_within _ hp.1⟩
  have htc : IsCompact (tube δ) := isCompact_box.of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_le continuous_girth continuous_const)) hbox
  have hgt : ∀ r u, MapsTo (g r u) (tube δ) (tube δ) := fun r u p hp => by
    refine ⟨(hgi r u).2 hp.1, ?_⟩
    by_contra hcon
    have h₁ := (hgi r u).1 ((hgi r u).2 hp.1) hp.1 (hgδ r u _ (not_le.1 hcon).le)
    exact hcon (by rw [h₁]; exact hp.2)
  set N : Fin Γ.arcs → Set (ℝ × ℝ × ℝ) := fun r =>
    {p | p ∈ (χ r).dom ∧ girth p < δ ∧ ∀ e ∉ freeEnds Γ r, p ∉ wall e} with hN
  have hNo : ∀ r, IsOpen (N r) := fun r => by
    simp only [hN, ofPred_and, ofPred_forall]
    exact (χ r).isOpen_dom.inter ((isOpen_lt continuous_girth continuous_const).inter
      (isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ =>
        (isClosed_wall e).isOpen_compl))
  have hNt : ∀ r, N r ∩ within (freeEnds Γ r) ⊆ tube δ := fun r p hp => by
    refine ⟨⟨?_, ?_⟩, hp.1.2.1.le⟩
    · by_cases h : false ∈ freeEnds Γ r
      · exact hp.2.1 h
      · exact (not_le.1 fun h' => hp.1.2.2 _ h ⟨mem_univ _, h', mem_univ _⟩).le
    · by_cases h : true ∈ freeEnds Γ r
      · exact hp.2.2 h
      · exact (not_le.1 fun h' => hp.1.2.2 _ h ⟨mem_univ _, h', mem_univ _⟩).le
  have hgN : ∀ r u, ∀ p ∈ tube δ, p ∉ N r ∩ within (freeEnds Γ r) → g r u p = p := by
    intro r u p hp hpN
    by_cases h : girth p < δ
    · obtain ⟨e, he, hpe⟩ : ∃ e ∉ freeEnds Γ r, p ∈ wall e := by
        by_contra hcon
        push Not at hcon
        exact hpN ⟨⟨(hdom r hp).1, h, hcon⟩, (hdom r hp).2⟩
      refine (hgl r u e p ?_).2 (hA r he)
      cases e
      · exact le_antisymm hpe.2.1 hp.1.1
      · exact le_antisymm hp.1.2 hpe.2.1
    · exact hgδ r u p (not_lt.1 h)
  obtain ⟨G, hGc, hGi, hG, hGout⟩ := exists_implant (ι := Fin Γ.arcs) (K := I) (f := Γ.arc)
    (R := fun _ => tube δ) (O := fun r => N r ∩ within (freeEnds Γ r)) (g := g) (fun _ => htc)
    (fun r => (χ r).continuousOn.mono (hdom r)) (fun r => (χ r).injOn.mono (hdom r))
    (fun r r' h => (Γ.arc_disjoint r r' h).mono (image_mono hbox) (image_mono hbox)) hNt
    (fun r => (χ r).isOpen_image_of_subset (hNo r) fun p hp => hp.1)
    (fun r => (hgc r).mono (prod_mono le_rfl fun p hp => hp.1))
    (fun r u => (hgi r u).1.mono fun p hp => hp.1) hgt hgN
  refine ⟨G, δ, g, hGc, hGi, fun w => ?_, fun u w hw => hGout u w fun r => ?_, fun u w hw => ?_,
    fun u c p hp => ?_, hδ, hgc, fun r u p hp => ⟨hgt r u hp, hG r u p hp⟩, hgm, fun r u t ht => ?_,
    hgz, hg₁, fun r u e he p hp => (hgl r u e p hp).2 he⟩
  · by_cases hw : ∃ r, w ∈ Γ.arc r '' tube δ
    · obtain ⟨r, p, hp, rfl⟩ := hw
      rw [hG r 0 p hp, hg₀]
    · exact hGout 0 w (not_exists.1 hw)
  · rintro ⟨p, hp, rfl⟩
    exact hδB r p hp hw
  · by_cases hw' : ∃ r, w ∈ Γ.arc r '' tube δ
    · obtain ⟨r, p, hp, rfl⟩ := hw'
      obtain ⟨e, he, hpe⟩ := ((χ r).mem_boundary p (hdom r hp)).1 hw
      rw [hG r u p hp]
      exact ((χ r).mem_boundary _ (hdom r (hgt r u hp))).2 ⟨e, he, (hgl r u e p hpe).1⟩
    · rwa [hGout u w (not_exists.1 hw')]
  · by_cases hw' : ∃ r, Γ.coupon c p ∈ Γ.arc r '' tube δ
    · obtain ⟨r, q, hq, hqp⟩ := hw'
      obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c q (hbox hq) p hp hqp
      rw [← hqp, hG r u q hq, (hgl r u e q he).2 (hA r fun h => h c top hm)]
    · exact hGout u _ (not_exists.1 hw')
  · have hl : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
    have he : ∀ e, g r u (mid (level e)) = mid (level e) := fun e => by
      obtain ⟨s, -, hs⟩ := (hgm r u).subset (mem_image_of_mem _ (mem_image_of_mem mid (hl e)))
      rw [← hs, ← (hgl r u e (mid (level e)) rfl).1, ← hs]
      rfl
    obtain ⟨s, hs, hst⟩ := (hgm r u).subset
      (mem_image_of_mem _ (mem_image_of_mem mid (Ioo_subset_Icc_self ht)))
    have hne : ∀ e, s ≠ level e := fun e hse => by
      have h₁ := (hgi r u).1 (hl e) (Ioo_subset_Icc_self ht) ((he e).trans (hse ▸ hst))
      have h₂ : level e = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₁
      cases e <;> simp [level, ← h₂] at ht
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 (hne false).symm, lt_of_le_of_ne hs.2 (hne true)⟩, hst.symm⟩

end FurtherTheorems.GraphHQFT.Thickening

end
