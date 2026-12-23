/-
A fibred knot has a closure that fibres over the circle.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.FibredBook
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.AngleClosure
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# The closure of a fibred knot

The complement of a fibred knot has an angle without critical points that near the knot is the
direction, and the angle extends over the closure of the exterior by an annulus.

## Main results

* `InstantonKnot.exists_isOfType_page`: the closed fibre of the angle is a surface.
* `InstantonKnot.exists_fibred_closure`: the closure.
-/

noncomputable section

open Set Metric
open GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The closed fibre of the angle is a surface with one boundary circle. -/
theorem exists_isOfType_page {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1}
    {T : Knot.Tube K} {θ : M → ℂ}
    (hθ : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hT : ∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ g, Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0 := by
  obtain ⟨P, _, _, _, _, _, _, oP, j, hj, -, -, hr, -, hc, -⟩ :=
    FarFloer.Contact.exists_pageSurface o (π := -θ)
      (T := FarFloer.Contact.quarterTurnTube (FarFloer.Contact.quarterTurnTube T)) one_pos
      (fun x hx => ⟨(hθ x hx).1.neg, (norm_neg _).trans (hθ x hx).2.1, by
        rw [mfderiv_neg]
        exact neg_ne_zero.2 (hθ x hx).2.2⟩)
      fun i t w hw => by
        show -θ (T i (t, Complex.I * (Complex.I * w))) = _
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, hT i t _ (neg_ne_zero.2 hw), norm_neg,
          neg_div, neg_neg]
  obtain ⟨_, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact oP
  obtain ⟨g, n, hg⟩ := BordismB.exists_isOfType_of_connectedSpace W e.toHomeomorph
  obtain rfl : n = 1 :=
    (hg.card_connectedComponents_boundary (𝓡∂ 2) finrank_euclideanSpace_fin).symm.trans hc
  refine ⟨g, hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr (hr.trans ?_)))⟩
  simp only [Pi.neg_apply, neg_inj]
  rfl

/-- **A fibred knot has a closure that fibres over the circle**, with the capped fibre surface as
fibre. -/
theorem exists_fibred_closure {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFibred K) :
    ∃ (G : Sutured.KnotClosure K) (w : Set G.Y) (E : G.Y → ℂ) (g : ℕ),
      G.closure.genus = 1 ∧ Disjoint w (range G.closure.inclM) ∧ IsOddSurface w G.closure.dual 1 ∧
        IsOddSurface w E (g + 1) ∧ SameClassOn univ E G.cappedDual ∧
        ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0 := by
  have := hK.connectedSpace
  obtain ⟨θ, T, hθ, hT, ho, -⟩ := FarFloer.LensSpace.exists_book_of_isFibred hK
  obtain ⟨g, hg⟩ := exists_isOfType_page (Manifold.sphereOrientation 3) hθ hT
  have h := isSeifertMap_collapse hθ hT ho ⟨g, hg⟩
  exact ⟨seifertClosure h, range (middleCircle T .id), cappedFun T θ id, g, genus_seifertClosure h,
    disjoint_middleCircle_inclM T .id, isOddSurface_dual ho (preserves_seifertClosure h) .id,
    isOddSurface_cappedFun_id hθ hT ho (preserves_seifertClosure h) hg,
    sameClassOn_cappedFun_id hθ hT ho ⟨g, hg⟩,
    mfderiv_cappedFun_id_ne_zero hθ hT⟩

end FurtherProofs.InstantonKnot

end
