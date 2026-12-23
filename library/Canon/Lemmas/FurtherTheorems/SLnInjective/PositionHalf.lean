/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionFibre
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Webs over the open half-space

The part of a web over an open face, in half-plane coordinates: a set of oriented framed points in
the half-space `x₀ > 0`, with its vertices.  Diffeomorphisms with compact support in the
half-space move such webs.

## Main definitions and results

* `FurtherTheorems.SLnInjective.IsHalfWeb`: webs over the open half-space.
* `FurtherTheorems.SLnInjective.IsHalfWeb.image`: their images.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Manifold

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Near the vertex `p` the framed points `A` are straight edges in some oriented coordinates. -/
def IsLinearNear (n : ℕ) (A : Set (TangentPair (𝓡 3) Space)) (p : Space) : Prop :=
  ∃ (b : Bool) (f : Space → Space) (r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ f (Metric.ball 0 r) ∧
    InjOn f (Metric.ball 0 r) ∧ (∀ q ∈ Metric.ball 0 r, 0 < (fderiv ℝ f q).det) ∧ f 0 = p ∧
    A ∩ pairsOver (f '' Metric.ball 0 r) =
      tangentPairMap f '' (oriented b (linearFan n) ∩ pairsOver (Metric.ball 0 r))

/-- The framed points `A` with the vertices `V` are a web over the open half-space, with straight
edges at the vertices. -/
structure IsHalfWeb (n : ℕ) (A : Set (TangentPair (𝓡 3) Space)) (V : Set Space) : Prop where
  /-- It is over the open half-space. -/
  pos : ∀ x ∈ A, 0 < x.1 0
  /-- Off the boundary plane it is compact. -/
  isCompact : ∀ η > 0, IsCompact (Sigma.fst '' A ∩ {p | η ≤ p 0})
  /-- It has dimension at most one. -/
  dimH_le : dimH (Sigma.fst '' A) ≤ 1
  /-- The vertices are points of it. -/
  subset : V ⊆ Sigma.fst '' A
  /-- There are finitely many vertices. -/
  finite : V.Finite
  /-- At the vertices the edges are straight. -/
  isLinearNear : ∀ p ∈ V, IsLinearNear n A p

/-- The map on pairs of tangent vectors of a composition. -/
theorem tangentPairMap_comp {f g : Space → Space} {x : TangentPair (𝓡 3) Space}
    (hg : DifferentiableAt ℝ g (f x.1)) (hf : DifferentiableAt ℝ f x.1) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (g ∘ f) x =
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) g (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) f x) := by
  obtain ⟨p, v, w⟩ := x
  refine tangentPair_ext rfl ?_ ?_
  all_goals
    rw [mfderiv_comp p hg.mdifferentiableAt hf.mdifferentiableAt]
    rfl

/-- The points of an image over the image of a region. -/
theorem image_inter_pairsOver {f : Space → Space} (hf : Function.Injective f)
    (A : Set (TangentPair (𝓡 3) Space)) (B : Set Space) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) f '' A ∩ pairsOver (f '' B) =
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) f '' (A ∩ pairsOver B) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, q, hq, hqy⟩
    exact ⟨y, ⟨hy, show y.1 ∈ B from hf hqy ▸ hq⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, y.1, hB, rfl⟩

/-- The image of a web over the half-space under a diffeomorphism with compact support. -/
theorem IsHalfWeb.image {n : ℕ} {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space}
    (h : IsHalfWeb n A V) {Θ : ℝ → Space → Space}
    (hΘ : IsSupportedFamily {p : Space | 0 < p 0} Θ) (t : ℝ) :
    IsHalfWeb n (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ t) '' A) (Θ t '' V) := by
  have hC : Sigma.fst '' (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ t) '' A) =
      Θ t '' (Sigma.fst '' A) := by
    rw [← image_comp, ← image_comp]
    rfl
  have hd := hΘ.contDiff t
  refine ⟨?_, fun η hη => ?_, ?_, ?_, h.finite.image _, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hΘ.mem_iff t x.1).2 (h.pos x hx)
  · rw [hC]
    obtain ⟨K, hK, hKO, hid⟩ := hΘ.2.2.2
    obtain ⟨η', hη', hKη⟩ : ∃ η' > 0, ∀ p ∈ K, η' ≤ p 0 := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
          (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousOn
        exact ⟨q 0, hKO hq, fun p hp => hmin hp⟩
    have hsub : Θ t '' (Sigma.fst '' A) ∩ {p | η ≤ p 0} =
        Θ t '' (Sigma.fst '' A ∩ {p | min η η' ≤ p 0} ∩ Θ t ⁻¹' {p | η ≤ p 0}) := by
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        refine ⟨p, ⟨⟨hp, ?_⟩, hq⟩, rfl⟩
        by_cases hpK : p ∈ K
        · exact (min_le_right _ _).trans (hKη p hpK)
        · rw [mem_ofPred_eq, hid t p hpK] at hq
          exact (min_le_left _ _).trans hq
      · rintro ⟨p, ⟨⟨hp, -⟩, hq⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hq⟩
    rw [hsub]
    refine ((h.isCompact _ (lt_min hη hη')).inter_right ?_).image hd.continuous
    exact (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous).preimage hd.continuous
  · rw [hC]
    exact ((hd.contDiffOn.of_le (by simp)).dimH_image_le convex_univ (subset_univ _)).trans
      h.dimH_le
  · rw [hC]
    exact image_mono h.subset
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨b, f, r, hr, hf, hinj, hdet, hf0, hA⟩ := h.isLinearNear p hp
    have hfd : ∀ q ∈ Metric.ball (0 : Space) r, DifferentiableAt ℝ f q := fun q hq =>
      (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt (by simp)
    have hΘd : Differentiable ℝ (Θ t) := hd.differentiable (by simp)
    refine ⟨b, Θ t ∘ f, r, hr, hd.comp_contDiffOn hf, (hΘ.bijective t).1.comp_injOn hinj,
      fun q hq => ?_, congrArg (Θ t) hf0, ?_⟩
    · rw [fderiv_comp q (hΘd _) (hfd q hq)]
      show 0 < LinearMap.det
        ((fderiv ℝ (Θ t) (f q) : Space →ₗ[ℝ] Space) ∘ₗ (fderiv ℝ f q : Space →ₗ[ℝ] Space))
      rw [LinearMap.det_comp]
      exact mul_pos (hΘ.det_fderiv_pos t _) (hdet q hq)
    · rw [image_comp, image_inter_pairsOver (hΘ.bijective t).1, hA, ← image_comp]
      exact image_congr fun x hx => (tangentPairMap_comp (hΘd _) (hfd _ hx.2)).symm

end FurtherTheorems.SLnInjective
