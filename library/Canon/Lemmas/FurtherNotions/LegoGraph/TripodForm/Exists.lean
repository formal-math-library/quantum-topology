/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Basic
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Turn

/-!
# Standard markings have tripod forms

Every standard marking has a tripod form, and one edge of each of its pairs of pants can be
distinguished at will.

## Main results

* `FurtherNotions.LegoGraph.exists_isTripodForm`: the tripod form.
* `FurtherNotions.LegoGraph.IsTripodForm.exists_distinguished`: the choice of distinguished edges.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar BordismPresentation

noncomputable section

namespace FurtherNotions.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Surface.Marking X} {N : FurtherTheory.Marking X}

/-- Edges which form a tripod in a standard chart of each pair of pants, one of them distinguished,
are those of a marking by graphs. -/
theorem exists_of_legs {F D : Set (Set S)} (hDF : D ⊆ F)
    (hF : ∀ A ∈ F, (A ∩ (I.boundary S ∪ ⋃₀ M.curves)ᶜ).Nonempty)
    (h : ∀ x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ, ∃ φ, M.IsStandardChart φ ∧
      x ∈ φ '' openHoledDisc 2 pantsHoles ∧ seamsIn F (φ '' openHoledDisc 2 pantsHoles) =
        (fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles)
    (hD : ∀ P, IsCutComponent I M.curves P → ∃! A, A ∈ seamsIn D P) :
    ∃ N : FurtherTheory.Marking X, N.curves = M.curves ∧ N.points = M.points ∧ N.edges = F ∧
      N.distinguished = D := by
  refine ⟨⟨M.curves, M.points, F, D, M.finite_curves, M.isSimpleClosedCurve, M.pairwise_disjoint,
    M.disjoint_boundary, M.points_subset, M.existsUnique_point, hDF, hF, fun x hx => Or.inl ?_⟩,
    rfl, rfl, rfl, rfl⟩
  obtain ⟨φ, hφ, hxφ, hleg⟩ := h x hx
  obtain ⟨A, hA, hA'⟩ := hD _ hφ.1.2.2.1
  obtain ⟨p, hp, rfl⟩ : A ∈ (fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles :=
    hleg ▸ ⟨hDF hA.1, hA.2⟩
  obtain ⟨σ, hσ, hσF, hσD⟩ := exists_tripodTurn hp
  obtain ⟨hψ, he⟩ := hσ.isPieceChart hφ.1
  refine ⟨2, pantsHoles, segment ℝ (-Complex.I) '' vertices 2 pantsHoles,
    {segment ℝ (-Complex.I) outerPoint}, φ ∘ σ, ⟨pantsHoles_spec, ?_, -Complex.I, by simp,
      by norm_num, rfl, by simp [outerPoint]⟩, hψ, he ▸ hxφ, ?_, ?_⟩
  · simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton]
    rintro z (rfl | rfl) w (rfl | rfl) hne <;>
      first | exact absurd rfl hne | norm_num [dist_eq_norm]
  · have hcomp : (fun s => (φ ∘ σ) '' s) = (fun s => φ '' s) ∘ fun s => σ '' s :=
      funext fun s => image_comp φ σ s
    rw [he, hleg, hcomp, image_comp, hσF, image_image]
  · rw [he, image_singleton, image_comp, hσD]
    exact (subset_singleton_iff.2 hA').antisymm (singleton_subset_iff.2 hA)

/-- **Any choice of edges can be distinguished.**  If `D` contains one edge of each pair of pants,
the edges of a tripod form with `D` distinguished are a marking by graphs. -/
theorem IsTripodForm.exists_distinguished (h : IsTripodForm M N) {D : Set (Set S)}
    (hDN : D ⊆ N.edges) (hD : ∀ P, IsCutComponent I N.curves P → ∃! A, A ∈ seamsIn D P) :
    ∃ N' : FurtherTheory.Marking X, N'.curves = N.curves ∧ N'.points = N.points ∧
      N'.edges = N.edges ∧ N'.distinguished = D := by
  rw [h.1, h.2.1]
  exact exists_of_legs hDN (h.1 ▸ N.edge_meets) h.2.2 (h.1 ▸ hD)

/-- **Standard markings have tripod forms.** -/
theorem exists_isTripodForm (hM : M.IsStandard) : ∃ N : FurtherTheory.Marking X,
    IsTripodForm M N := by
  have hφ : ∀ P, IsCutComponent I M.curves P →
      ∃ φ, M.IsStandardChart φ ∧ φ '' openHoledDisc 2 pantsHoles = P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ, hφ, hxφ⟩ := hM x hx
    exact ⟨φ, hφ, Markings.eq_connectedComponentIn_of_mem hφ.1.2.2.1 hxφ⟩
  choose φ hφ hφP using hφ
  have hleg : ∀ {p}, p ∈ vertices 2 pantsHoles →
      segment ℝ (-Complex.I) p ⊆ holedDisc 2 pantsHoles := fun hp =>
    FurtherTheory.segment_subset_holedDisc pantsHoles_spec (by simp) (by norm_num) hp
  have hcen : -Complex.I ∈ openHoledDisc 2 pantsHoles :=
    FurtherTheory.vertex_mem pantsHoles_spec (by simp) (by norm_num)
  -- a leg of one pair of pants enters this one and no other
  have hmeet : ∀ P Q (hP : IsCutComponent I M.curves P), IsCutComponent I M.curves Q →
      ∀ p ∈ vertices 2 pantsHoles,
        (φ P hP '' segment ℝ (-Complex.I) p ∩ Q).Nonempty ↔ P = Q := by
    intro P Q hP hQ p hp
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzQ⟩
      rcases isPieceChart_mapsTo (hφ P hP).1 (hleg hp hz) with h | h
      · rw [hφP P hP] at h
        exact (Markings.eq_or_disjoint hQ hP).resolve_right fun hd => disjoint_left.1 hd h hzQ
      · exact absurd h (Markings.subset_region hQ hzQ)
    · rintro rfl
      refine ⟨φ P hP (-Complex.I), mem_image_of_mem _ (left_mem_segment ℝ _ _), ?_⟩
      exact (hφP P hP).subset (mem_image_of_mem _ hcen)
  have hout : outerPoint ∈ vertices 2 pantsHoles := by simp [PantsModel.vertices_eq]
  let F : Set (Set S) := {A | ∃ P, ∃ hP : IsCutComponent I M.curves P,
    ∃ p ∈ vertices 2 pantsHoles, φ P hP '' segment ℝ (-Complex.I) p = A}
  let D : Set (Set S) := {A | ∃ P, ∃ hP : IsCutComponent I M.curves P,
    φ P hP '' segment ℝ (-Complex.I) outerPoint = A}
  have hF : ∀ P (hP : IsCutComponent I M.curves P), seamsIn F P =
      (fun p => φ P hP '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles := by
    refine fun P hP => subset_antisymm ?_ ?_
    · rintro _ ⟨⟨Q, hQ, p, hp, rfl⟩, hne⟩
      obtain rfl := (hmeet Q P hQ hP p hp).1 hne
      exact mem_image_of_mem _ hp
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨P, hP, p, hp, rfl⟩, (hmeet P P hP hP p hp).2 rfl⟩
  have hchart : ∀ x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ, ∃ φ, M.IsStandardChart φ ∧
      x ∈ φ '' openHoledDisc 2 pantsHoles ∧ seamsIn F (φ '' openHoledDisc 2 pantsHoles) =
        (fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles := fun x hx => by
    have hP : IsCutComponent I M.curves (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) :=
      ⟨x, hx, rfl⟩
    refine ⟨φ _ hP, hφ _ hP, ?_, by rw [hφP, hF _ hP]⟩
    rw [hφP]
    exact mem_connectedComponentIn hx
  have hDF : D ⊆ F := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P, hP, outerPoint, hout, rfl⟩
  obtain ⟨N, hc, hp, he, -⟩ := exists_of_legs hDF (by
    rintro _ ⟨P, hP, p, hp, rfl⟩
    exact ((hmeet P P hP hP p hp).2 rfl).mono
      (inter_subset_inter_right _ (Markings.subset_region hP))) hchart fun P hP => by
    refine ⟨φ P hP '' segment ℝ (-Complex.I) outerPoint,
      ⟨⟨P, hP, rfl⟩, (hmeet P P hP hP _ hout).2 rfl⟩, ?_⟩
    rintro _ ⟨⟨Q, hQ, rfl⟩, hne⟩
    obtain rfl := (hmeet Q P hQ hP _ hout).1 hne
    rfl
  exact ⟨N, hc, hp, he.symm ▸ hchart⟩

end FurtherNotions.LegoGraph
