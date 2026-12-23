/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Basic
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Row

/-!
# Markings with pairs of pants as pieces

A marking by graphs whose pieces are discs with two holes is a tripod form of a standard marking.

## Main result

* `FurtherNotions.LegoGraph.exists_isStandard_of_card`: the standard marking.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar BordismPresentation

noncomputable section

namespace FurtherNotions.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {N : FurtherTheory.Marking X}

/-- A marking by graphs whose pieces have charts by discs with two holes is a tripod form of a
standard marking. -/
theorem exists_isStandard_of_card (h : ∀ x ∈ (I.boundary S ∪ ⋃₀ N.curves)ᶜ, ∃ R a G D φ,
      FurtherTheory.IsStandardGraph R a G D ∧ a.card = 2 ∧
        IsPieceChart X N.curves (N.points ∪ X.markedPoints) R a φ ∧ x ∈ φ '' openHoledDisc R a ∧
          seamsIn N.edges (φ '' openHoledDisc R a) = (fun s => φ '' s) '' G) :
    ∃ M : Surface.Marking X, M.IsStandard ∧ IsTripodForm M N := by
  have hφ : ∀ P, IsCutComponent I N.curves P → ∃ φ,
      IsPieceChart X N.curves (N.points ∪ X.markedPoints) 2 pantsHoles φ ∧
        φ '' openHoledDisc 2 pantsHoles = P ∧ seamsIn N.edges P =
          (fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨R, a, G, D, φ, ⟨ha, hd, v, hv, hv', rfl, -⟩, h2, hφ, hxφ, he⟩ := h x hx
    obtain ⟨σ, hσ, hσL⟩ := exists_isModelMap_star ha hd h2 hv hv'
    obtain ⟨hψ, hψe⟩ := hσ.isPieceChart hφ
    have hP : φ '' openHoledDisc R a = connectedComponentIn (I.boundary S ∪ ⋃₀ N.curves)ᶜ x :=
      Markings.eq_connectedComponentIn_of_mem hφ.2.2.1 hxφ
    refine ⟨φ ∘ σ, hψ, hψe.trans hP, ?_⟩
    rw [← hP, he, ← hσL]
    simp only [image_image, image_comp]
  choose φ hφ hφP hφL using hφ
  have hpiece : ∀ x ∈ (I.boundary S ∪ ⋃₀ N.curves)ᶜ, ∃ P, ∃ hP : IsCutComponent I N.curves P,
      x ∈ φ P hP '' openHoledDisc 2 pantsHoles := fun x hx =>
    ⟨_, ⟨x, hx, rfl⟩, (hφP _ _).symm.subset (mem_connectedComponentIn hx)⟩
  let P : PantsChartData X :=
    { curves := N.curves
      points := N.points
      charts := {ψ | ∃ P, ∃ hP : IsCutComponent I N.curves P, φ P hP = ψ}
      finite_curves := N.finite_curves
      isSimpleClosedCurve := N.isSimpleClosedCurve
      pairwise_disjoint := N.pairwise_disjoint
      disjoint_boundary := N.disjoint_boundary
      points_subset := N.points_subset
      existsUnique_point := N.existsUnique_point
      isPieceChart := by
        rintro _ ⟨P, hP, rfl⟩
        exact hφ P hP
      eq_of_inter_nonempty := by
        rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
        rw [hφP, hφP] at hne
        obtain rfl := (Markings.eq_or_disjoint hQ hP).resolve_right
          (not_disjoint_iff_nonempty_inter.2 hne)
        rfl
      cover := fun x hx => by
        obtain ⟨P, hP, hxP⟩ := hpiece x hx
        exact ⟨_, ⟨P, hP, rfl⟩, hxP⟩ }
  refine ⟨P.marking, P.isStandard, rfl, rfl, fun x hx => ?_⟩
  obtain ⟨Q, hQ, hxQ⟩ := hpiece x hx
  exact ⟨φ Q hQ, P.isStandardChart ⟨Q, hQ, rfl⟩, hxQ, by rw [hφP, hφL Q hQ]⟩

end FurtherNotions.LegoGraph
