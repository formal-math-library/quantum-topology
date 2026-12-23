import Canon.Lemmas.KnotFloer.GenusDetection.DualMaps

/-!
# Dual maps of transverse circles

A map to the circle is dual to an embedded circle when it is `-1` on the circle only and its
degree along curves crossing it transversally is the signed number of crossings.  For two circles
that cross transversally these degrees are opposite.  A dual map can be taken one outside any
neighbourhood of its circle, and paired circles have parallel copies transverse to given circles.
So paired circles give loops and maps, dual to these loops, whose matrix of degrees is
antisymmetric with non-zero determinant.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.GenusDetection.IsDualMap`
-/

open Set Filter Topology Function

open HeegaardFloer HeegaardFloer.ClassMaslov

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.GenusDetection

open _root_.FloerAnalysis.GenusDetection

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S]

/-- A map that is `-1` exactly on a circle, with imaginary part changing sign at a crossing as
its sign says, and counting the crossings of curves with it. -/
structure IsDualMap (c : Circle → S) (u : C(S, Circle)) : Prop where
  /-- It is `-1` on the circle only. -/
  eq_neg_one_iff : ∀ x, u x = -1 ↔ x ∈ range c
  /-- At a transverse crossing the imaginary part changes sign as the sign of the crossing says. -/
  sign_change : ∀ (δ : C(Circle, S)),
    (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
    ∀ (a v : Circle), c a = δ v → (conj (velocity c a) * velocity δ v).im ≠ 0 →
      ∀ t, Circle.exp t = v → ∀ᶠ w in 𝓝[≠] t,
        ((lineSign (velocity c a) (velocity δ v) : ℤ) : ℝ) * (w - t) *
          (u (δ (Circle.exp w)) : ℂ).im < 0
  /-- Along a transverse curve its degree is the sum of the signs of the crossings. -/
  degree_eq : ∀ (δ : C(Circle, S)),
    (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
    ∀ (P : Finset Circle) (σ : Circle → Circle), (∀ v, δ v ∈ range c ↔ v ∈ P) →
      (∀ v ∈ P, c (σ v) = δ v ∧ (conj (velocity c (σ v)) * velocity δ v).im ≠ 0) →
      Circle.degree (u.comp δ) = ∑ v ∈ P, (lineSign (velocity c (σ v)) (velocity δ v) : ℤ)

/-- An embedded circle has a dual map. -/
theorem exists_isDualMap {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) : ∃ u, IsDualMap c u := by
  obtain ⟨u, h1, -, h2, h3⟩ := exists_dualMaps (c := fun _ : Fin 1 => c) (fun _ => hc)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨u 0, h1 0, h2 0, h3 0⟩

namespace IsDualMap

variable {c δ : Circle → S} {u v : C(S, Circle)}

omit [RiemannSurface S] [CompactSpace S] in
/-- A dual map is constant on its circle. -/
theorem degree_self (hu : IsDualMap c u) (hc : Continuous c) :
    Circle.degree (u.comp ⟨c, hc⟩) = 0 := by
  rw [show u.comp ⟨c, hc⟩ = ContinuousMap.const _ (-1) from
    ContinuousMap.ext fun z => (hu.eq_neg_one_iff _).2 (mem_range_self z), Circle.degree_const]

omit [RiemannSurface S] [CompactSpace S] in
/-- A dual map has degree zero along a curve that misses its circle. -/
theorem degree_of_disjoint (hu : IsDualMap c u) (hδ : Continuous δ)
    (hdis : Disjoint (range δ) (range c)) : Circle.degree (u.comp ⟨δ, hδ⟩) = 0 :=
  Circle.degree_eq_zero_of_ne_neg_one fun z hz =>
    disjoint_left.1 hdis (mem_range_self z) ((hu.eq_neg_one_iff _).1 hz)

end IsDualMap

end FurtherProofs.DInvariant.FloerAnalysis.GenusDetection

end
