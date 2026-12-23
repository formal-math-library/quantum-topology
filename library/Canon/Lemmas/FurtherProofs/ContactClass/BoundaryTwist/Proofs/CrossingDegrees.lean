/-
The directions of two crossing circles with given points.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.CircleSwap

/-!
# Directions of crossing circles

Two pairs of circles with the same points cross in one point.  When the crossings have opposite
signs, exactly one of the two circles is run through in the opposite direction.

## Main result

* `FurtherProofs.ContactClass.degree_mul_degree_eq`
-/

open Set Function Topology HeegaardFloer HeegaardFloer.ClassMaslov FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

omit [RiemannSurface S] [CompactSpace S] in
/-- The degree of a dual map along a circle that crosses once. -/
private theorem degree_of_crossing {c δ : Circle → S} {u : C(S, Circle)}
    (hu : GenusDetection.IsDualMap c u) (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (h : ∀ s t, c s = δ t ↔ s = 1 ∧ t = 1) (h0 : (conj (velocity c 1) * velocity δ 1).im ≠ 0) :
    Circle.degree (u.comp ⟨δ, hδ.isEmbedding.continuous⟩) =
      lineSign (velocity c 1) (velocity δ 1) := by
  refine (hu.degree_eq ⟨δ, hδ.isEmbedding.continuous⟩
    ((hδ.contMDiff.comp contMDiff_circleExp).of_le (by simp)) {1} (fun _ => 1) (fun v => ?_)
    fun v hv => ?_).trans (Finset.sum_singleton _ _)
  · rw [Finset.mem_singleton]
    exact ⟨fun ⟨s, hs⟩ => ((h _ _).1 hs).2, fun hv => ⟨1, (h _ _).2 ⟨rfl, hv⟩⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hv
    exact ⟨(h _ _).2 ⟨rfl, rfl⟩, h0⟩

/-- **The directions of two crossing circles.** -/
theorem degree_mul_degree_eq {κ δ l m : Circle → S}
    (hκ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ κ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (hl : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ l)
    (hm : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ m)
    (hκδ : ∀ s t, κ s = δ t ↔ s = 1 ∧ t = 1) (h1 : 0 < (conj (velocity κ 1) * velocity δ 1).im)
    (hlm : ∀ s t, l s = m t ↔ s = 1 ∧ t = 1) (h2 : 0 < (conj (velocity l 1) * velocity m 1).im)
    {ρ ρ' : C(Circle, Circle)} (hρ : ∀ z, l z = δ (ρ z)) (hρ' : ∀ z, m z = κ (ρ' z))
    (hr : range l = range δ) :
    ρ 1 = 1 ∧ ρ' 1 = 1 ∧ Circle.degree ρ * Circle.degree ρ' = -1 := by
  obtain ⟨u, hu⟩ := GenusDetection.exists_isDualMap hκ
  obtain ⟨v, hv⟩ := GenusDetection.exists_isDualMap hl
  have hone : κ (ρ' 1) = δ (ρ 1) := by rw [← hρ, ← hρ', (hlm 1 1).2 ⟨rfl, rfl⟩]
  obtain ⟨hρ'1, hρ1⟩ := (hκδ _ _).1 hone
  have hκl : ∀ s t, κ s = l t ↔ s = 1 ∧ t = 1 := fun s t => by
    refine ⟨fun h => ?_, ?_⟩
    · have h3 := (hκδ _ _).1 (h.trans (hρ t))
      exact ⟨h3.1, hl.isEmbedding.injective (by rw [hρ, hρ, h3.2, hρ1])⟩
    · rintro ⟨rfl, rfl⟩
      rw [hρ, hρ1, (hκδ 1 1).2 ⟨rfl, rfl⟩]
  have h3 : (conj (velocity κ 1) * velocity l 1).im ≠ 0 :=
    HS.transverse_of_range_eq hκ hδ hl hr (fun s t h => by
      obtain ⟨rfl, rfl⟩ := (hκδ _ _).1 h
      exact h1.ne') ((hκl 1 1).2 ⟨rfl, rfl⟩)
  have h4 : (conj (velocity l 1) * velocity κ 1).im ≠ 0 := fun h => h3 (by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith)
  have e1 := degree_of_crossing hu hδ hκδ h1.ne'
  have e2 := degree_of_crossing hu hl hκl h3
  have e3 := degree_of_crossing hv hm hlm h2.ne'
  have e4 := degree_of_crossing hv hκ (fun s t => eq_comm.trans ((hκl t s).trans and_comm)) h4
  have e5 : u.comp ⟨l, hl.isEmbedding.continuous⟩ =
      (u.comp ⟨δ, hδ.isEmbedding.continuous⟩).comp ρ := ContinuousMap.ext fun z => congrArg u (hρ z)
  have e6 : v.comp ⟨m, hm.isEmbedding.continuous⟩ =
      (v.comp ⟨κ, hκ.isEmbedding.continuous⟩).comp ρ' :=
    ContinuousMap.ext fun z => congrArg v (hρ' z)
  rw [e5, Circle.degree_comp, e1, lineSign_eq, if_pos h1, Units.val_one, one_mul] at e2
  rw [e6, Circle.degree_comp, e4, lineSign_swap h3, Units.val_neg, ← e2, lineSign_eq, if_pos h2,
    Units.val_one] at e3
  exact ⟨hρ1, hρ'1, by linarith⟩

end FurtherProofs.ContactClass

end
