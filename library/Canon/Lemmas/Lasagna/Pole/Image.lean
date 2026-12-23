/-
The image of a link cobordism under an ambient isotopy supported between its ends.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Moved cobordisms

* `Knot.LinkCobordism.exists_isotopic_image`: an ambient isotopy that rests near the two ends
  carries a link cobordism to one isotopic to it, with the image for carrier.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- An ambient isotopy of space-time that rests near and beyond the two ends carries a link
cobordism to an isotopic one whose carrier is the image. -/
theorem exists_isotopic_image (S : LinkCobordism L₀ L₁)
    (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hs : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
    (h0 : ∀ p, ψ 0 p = p) {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ u p, p.2 < δ ∨ 1 - δ < p.2 → ψ u p = p) :
    ∃ S' : LinkCobordism L₀ L₁, S'.carrier = ψ 1 '' S.carrier ∧
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) ∧ S.IsotopicB S' := by
  set Φ := ψ 1 with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hΦd : Differentiable ℝ Φ := hΦs.differentiable (by simp)
  have hΦi : Differentiable ℝ Φ.symm := Φ.symm.contMDiff.contDiff.differentiable (by simp)
  have hOo : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 < δ ∨ 1 - δ < p.2} :=
    (isOpen_Iio.union isOpen_Ioi).preimage continuous_snd
  have hfixs : ∀ p, p.2 < δ ∨ 1 - δ < p.2 → Φ.symm p = p := fun p hp => by
    conv_lhs => rw [← hfix 1 p hp]
    exact Φ.symm_apply_apply p
  set c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
    fun y => ((S.coframe (Φ.symm y)).1.comp (fderiv ℝ Φ.symm y),
      (S.coframe (Φ.symm y)).2.comp (fderiv ℝ Φ.symm y))
  have hv : ∀ p v, fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p v) = v := fun p v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p (hΦi _) (hΦd p),
      show (Φ.symm ∘ Φ : _ → _) = id from funext Φ.symm_apply_apply, fderiv_id]
    rfl
  have hch : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart (Φ '' S.carrier) c V (Φ ∘ φ) := fun V φ h => by
    refine h.comp_homeomorph Φ.toHomeomorph hΦs fun q hq => ?_
    show 0 < wedge (c (Φ (φ q))) (fderiv ℝ Φ _ _) (fderiv ℝ Φ _ _)
    simp only [wedge, c, ContinuousLinearMap.comp_apply, Diffeomorph.symm_apply_apply, hv]
    exact h.wedge_pos hq
  have hmem : ∀ p, p.2 < δ ∨ 1 - δ < p.2 → (p ∈ Φ '' S.carrier ↔ p ∈ S.carrier) := by
    intro p hp
    constructor
    · rintro ⟨x, hx, hxp⟩
      have : Φ.symm p = x := by rw [← hxp]; exact Φ.symm_apply_apply x
      rwa [← hfixs p hp, this]
    · intro h
      exact ⟨p, h, hfix 1 p hp⟩
  have hco : ∀ p, p.2 < δ ∨ 1 - δ < p.2 → c p = S.coframe p := by
    intro p hp
    have he : fderiv ℝ Φ.symm p = ContinuousLinearMap.id ℝ _ := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := Φ.symm) (f := id)
        (Filter.eventuallyEq_of_mem (hOo.mem_nhds hp) hfixs), fderiv_id]
    simp only [c, he, hfixs p hp, ContinuousLinearMap.comp_id]
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  refine ⟨{
    carrier := Φ '' S.carrier
    coframe := c
    exists_chart' := ?_
    isCompact' := ?_
    bottom' := ⟨min ε₀ δ, lt_min hε₀ hδ, fun t h => ?_⟩
    top' := ⟨min ε₁ δ, lt_min hε₁ hδ, fun t h => ?_⟩ }, rfl, hch,
    ψ, hs, h0, fun u p hp => hfix u p ?_, rfl, hch⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
    exact ⟨V, Φ ∘ φ, hch V φ hφ, q, hq, rfl⟩
  · have he : Φ '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        Φ '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      have hiff : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
          (0 ≤ (Φ p).2 ∧ (Φ p).2 ≤ 1) ↔ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
        intro p
        by_cases hp : p.2 < δ ∨ 1 - δ < p.2
        · rw [hfix 1 p hp]
        · by_cases hq : (Φ p).2 < δ ∨ 1 - δ < (Φ p).2
          · exact absurd (by rwa [Φ.injective (hfix 1 (Φ p) hq)] at hq) hp
          · push Not at hp hq
            exact iff_of_true ⟨hδ.le.trans hq.1, hq.2.trans (sub_le_self _ hδ.le)⟩
              ⟨hδ.le.trans hp.1, hp.2.trans (sub_le_self _ hδ.le)⟩
      ext y
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hy⟩
        exact ⟨p, ⟨hp, (hiff p).1 hy⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (hiff p).2 hp'⟩
    rw [he]
    exact S.isCompact'.image Φ.continuous
  · refine ⟨fun x => ?_, fun i s => ?_⟩
    · rw [hmem (x, t) (Or.inl (h.trans_le (min_le_right _ _)))]
      exact (hb t (h.trans_le (min_le_left _ _))).1 x
    · rw [hco (L₀ i s, t) (Or.inl (h.trans_le (min_le_right _ _)))]
      exact (hb t (h.trans_le (min_le_left _ _))).2 i s
  · have h1 : 1 - ε₁ < t := (sub_le_sub (by norm_num) (min_le_left ε₁ δ)).trans_lt h
    have h2 : 1 - δ < t := (sub_le_sub (by norm_num) (min_le_right ε₁ δ)).trans_lt h
    refine ⟨fun x => ?_, fun i s => ?_⟩
    · rw [hmem (x, t) (Or.inr h2)]
      exact (ht t h1).1 x
    · rw [hco (L₁ i s, t) (Or.inr h2)]
      exact (ht t h1).2 i s
  · exact hp.imp (fun h => h.trans_lt hδ) fun h => lt_of_lt_of_le (sub_lt_self _ hδ) h

end Knot.LinkCobordism
