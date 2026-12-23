/-
Maps of a bordered manifold to the circle read on the surface of a diagram.
-/
import Canon.Lemmas.Supplements.BorderedFloer.SurfaceLogs
import Canon.Lemmas.FurtherNotions.TypeDParity.SmoothedArc

/-!
# Maps to the circle on the surface of a diagram

A map of a bordered manifold to the circle gives a map of the surface of a diagram that represents
the manifold.  It has degree zero along the circles that bound discs, and along an arc, which bounds
a disc together with its core, the degree along this core closed by a diameter of the marked disc.

## Main results

* `BorderedFloer.GeneratorCount.exists_surfaceMap`: the map of the surface and its degrees.
-/

open Set Metric Function Bruschlinsky BorderedFloer.Gluing Supplements.SurfaceLogs
open FloerTheory.BorderedUniqueness.NiceCode
open scoped Manifold ContDiff Real

noncomputable section

namespace BorderedFloer.GeneratorCount

variable {k : ℕ} {Z : PointedMatchedCircle k} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {H : AnalyticBorderedDiagram Z} {φ : Z.Surface → M} {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **A map of the manifold to the circle read on the surface.**  On the surface of a diagram of a
bordered manifold there is a map to the circle of degree zero along the α- and β-circles, whose
degrees along the smoothed arcs are modulo two those of the given map along the closed cores. -/
theorem exists_surfaceMap (h : H.Represents o φ) (f : C(M, Circle)) :
    ∃ F : C(H.Surface, Circle),
      (∀ a : C(Circle, H.Surface), ((∃ j, ⇑a = H.beta j) ∨ ∃ i, ⇑a = H.alpha i) →
        Circle.degree (F.comp a) = 0) ∧
      ∀ (q : Fin (4 * k)) (c : C(Circle, H.Surface)) (γ : C(Circle, M)), IsSmoothedArc H q c →
        IsClosedCore φ q γ → (Circle.degree (F.comp c) : ZMod 2) = Circle.degree (f.comp γ) := by
  obtain ⟨F, A, B, κ, hL, hκ⟩ := exists_isLog h f
  refine ⟨F, fun a ha => isNull_iff_degree_eq_zero.1 ?_, fun q c γ hcq hγ => ?_⟩
  · rcases ha with ⟨j, hj⟩ | ⟨i, hi⟩
    · have hm : ∀ u, a u ∈ H.betaSet := fun u => mem_iUnion.2 ⟨j, u, by rw [hj]⟩
      exact ⟨⟨fun u => B (a u), hL.beta.1.comp_continuous a.continuous hm⟩,
        fun u => (hL.beta.2 _ (hm u)).symm⟩
    · have hm : ∀ u, a u ∈ H.alphaSet \ {H.puncture} := fun u =>
        ⟨.inl (.inr (mem_iUnion.2 ⟨i, u, by rw [hi]⟩)), fun hp =>
          disjoint_left.1 (H.circle_spec.2.1 i).2 ⟨u, by rw [← hi, hp]⟩ H.endChart_spec.1⟩
      exact ⟨⟨fun u => A (a u), hL.alpha.1.comp_continuous a.continuous hm⟩,
        fun u => (hL.alpha.2 _ (hm u)).symm⟩
  · obtain ⟨g, hgr, hgc, hgi, hg0, hg1, hg2, hgb, hgd⟩ := hcq.exists_path
    have hgp : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ H.alphaSet \ {H.puncture} := fun t ht => by
      obtain ⟨h2, h3⟩ := hgb.subset (mem_image_of_mem g ht)
      exact ⟨.inr (mem_iUnion.2 ⟨_, h2⟩), fun h => h3 (h ▸ puncture_mem H (by norm_num))⟩
    refine degree_of_period hcq.isSmoothEmbedding.isEmbedding hgc hgi hg2 hgr F
      (h := fun t => A (g (min t 1))) ((hL.alpha.1.comp (hgc.mono (Icc_subset_Icc_right
        one_le_two)) hgp).comp (by fun_prop) fun t ht => ⟨le_min ht.1 zero_le_one,
          min_le_right _ _⟩) (fun t ht => ?_) ?_
    · rcases le_total t 1 with h | h
      · rw [min_eq_left h, hL.alpha.2 _ (hgp t ⟨ht.1, h⟩)]
      · rw [min_eq_right h, hL.alpha.2 _ (hgp 1 ⟨zero_le_one, le_rfl⟩),
          hL.disc _ (hgd 1 ⟨le_rfl, one_le_two⟩), hL.disc _ (hgd t ⟨h, ht.2⟩)]
    · simp only [min_eq_right one_le_two, min_eq_left zero_le_one, hg0, hg1]
      rw [hL.ray _ _ (by norm_num), hL.ray _ _ (by norm_num), hκ q γ hγ]
      push_cast
      ring

end BorderedFloer.GeneratorCount
