/-
Bands round the glued lower circles that cross the middle circle of the neck at opposite angles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckCircles
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision

/-!
# Neck bands

Disjoint bands round the lower circles of the glued diagram are neck bands when the core of each
glued arc is at `0` and `π` at its two points of radius `1/4` in the neck, on the left in between
and on the right after.  A sine wave then changes the side of the arc exactly in the neck.

## Main definitions

* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands`: neck bands.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_isNeckBands`: they exist off every closed set that
  misses the circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The number of a glued arc among the lower circles. -/
def arcPlace (l : Fin (2 * 1)) : Fin (L.genus + H.genus) :=
  (lowerIndex L H).symm (Sum.inr l)

/-- Different arcs have different numbers. -/
theorem arcPlace_injective : Injective (arcPlace L H) :=
  (lowerIndex L H).symm.injective.comp Sum.inr_injective

/-- The maps `G` are *neck bands* off `K`: disjoint bands off the basepoint and `K` round the
glued lower circles, those of the arcs crossing the radius `1/4` at the angles `0` and `π`. -/
structure IsNeckBands (K : Set (GluedSurface L H))
    (G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H) : Prop where
  /-- The maps are disjoint bands off the basepoint and the set. -/
  bands : Isotopy.IsBandFamily (insert (gluedBasepoint L H) K) G
  /-- The middle circles are the lower circles. -/
  core : ∀ k, (range fun t => G k (t, 0)) = range (lowerCircle L H (lowerIndex L H k))
  /-- An arc is at two points of the middle of the neck at the angles `0` and `π`. -/
  crossing : ∀ l, ∃ q, W.reverse.matching q = l ∧
    G (arcPlace L H l) (0, 0) = neckPoint L H q (1 / 4) ∧
    G (arcPlace L H l) (π, 0) = neckPoint L H (W.reverse.partner q) (1 / 4)
  /-- In between it is on the left. -/
  mem_leftPart : ∀ l, ∀ s ∈ Ioo 0 π, G (arcPlace L H l) (s, 0) ∈ leftPart L H
  /-- After that it is on the right. -/
  mem_rightPart : ∀ l, ∀ s ∈ Ioo π (2 * π), G (arcPlace L H l) (s, 0) ∈ rightPart L H

/-- **Neck bands exist** off every closed set that misses the glued lower circles. -/
theorem exists_isNeckBands {K : Set (GluedSurface L H)} (hK : IsClosed K)
    (hKc : Disjoint K (circleSet (lowerCircle L H))) : ∃ G, IsNeckBands L H K G := by
  have hemb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lowerCircle L H k) :=
    (lowerCircle_spec L H).1
  have hchoice : ∀ a : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * 1),
      ∃ γ : ℝ → GluedSurface L H, (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ Periodic γ (2 * π) ∧
        (∀ s, curveVelocity γ s ≠ 0) ∧ ∀ s t, γ s = γ t → ∃ n : ℤ, s - t = n * (2 * π)) ∧
        range γ = range (lowerCircle L H a) ∧ ∀ l, a = Sum.inr l → (∃ q, W.reverse.matching q = l ∧
          γ 0 = neckPoint L H q (1 / 4) ∧ γ π = neckPoint L H (W.reverse.partner q) (1 / 4)) ∧
          (∀ s ∈ Ioo 0 π, γ s ∈ leftPart L H) ∧ ∀ s ∈ Ioo π (2 * π), γ s ∈ rightPart L H := by
    rintro (a | l)
    · obtain ⟨hsm, hper, hne, hinj⟩ := (hemb (Sum.inl a)).comp_circleExp (by simp)
      refine ⟨lowerCircle L H (Sum.inl a) ∘ Circle.exp, ⟨hsm, hper, fun s h => ?_, hinj⟩,
        Circle.exp_surjective.range_comp _, fun l hl => by simp at hl⟩
      exact hne s (ContinuousLinearMap.ext_ring h)
    · obtain ⟨q, γ, hq, hγ, hr, h0, hπ, hl, hr'⟩ := exists_neckCircle L H l
      refine ⟨γ, hγ, hr.trans (range_gluedArcCircle L H l).symm, fun l' h => ?_⟩
      obtain rfl := Sum.inr_injective h
      exact ⟨⟨q, hq, h0, hπ⟩, hl, hr'⟩
  choose γ hγ hrange harc using hchoice
  have hclosed : IsClosed (insert (gluedBasepoint L H) K) := by
    rw [insert_eq]
    exact isClosed_singleton.union hK
  have hmiss : ∀ k, Disjoint (range (γ (lowerIndex L H k))) (insert (gluedBasepoint L H) K) :=
    fun k => by
      rw [hrange]
      refine disjoint_right.2 fun x hx hxk => ?_
      have hmem : x ∈ circleSet (lowerCircle L H) := mem_iUnion.2 ⟨_, hxk⟩
      rcases hx with rfl | hx
      · exact (isPreconnected_compl_lowerCircle L H).2 hmem
      · exact disjoint_left.1 hKc hx hmem
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand
    (γ := fun k => γ (lowerIndex L H k)) (fun k => (hγ _).1) (fun k => (hγ _).2.1)
    (fun k => (hγ _).2.2.1) (fun k => (hγ _).2.2.2) (fun j k hjk => by
      simp only [hrange]
      exact (lowerCircle_spec L H).2 ((lowerIndex L H).injective.ne hjk)) hclosed hmiss
  have hplace : ∀ l, lowerIndex L H (arcPlace L H l) = Sum.inr l :=
    fun l => (lowerIndex L H).apply_symm_apply _
  refine ⟨G, ⟨hG, hGd, hGK⟩, fun k => ?_, fun l => ?_, fun l s hs => ?_, fun l s hs => ?_⟩
  · simp only [hG0, hrange]
  · simp only [hG0]
    exact (harc _ l (hplace l)).1
  · rw [hG0]
    exact (harc _ l (hplace l)).2.1 s hs
  · rw [hG0]
    exact (harc _ l (hplace l)).2.2 s hs

end FloerTheory.BorderedUniqueness.Cap

end
