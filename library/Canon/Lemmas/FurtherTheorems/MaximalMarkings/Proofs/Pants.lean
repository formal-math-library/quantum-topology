/-
Maximal markings whose pieces are pairs of pants.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Pants
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Maximal markings and decompositions into pairs of pants with seams

A decomposition into pairs of pants with seams has the cuts of a maximal marking by stars, and a
maximal marking whose pieces are pairs of pants has the cuts of such a decomposition.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_marking_of_seams`
* `FurtherTheorems.MaximalMarkings.exists_isPantsChart`
* `FurtherTheorems.MaximalMarkings.exists_isStandard_curves`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {C : Set (Set S)} {P : Set S} {φ : ℂ → S}

/-- The star of the standard pair of pants with its centre halfway below the holes. -/
theorem isStandardGraph_pants : IsStandardGraph 2 pantsHoles
    (segment ℝ (-Complex.I) '' vertices 2 pantsHoles)
    {segment ℝ (-Complex.I) (-(2 : ℝ) * Complex.I)} := by
  refine ⟨?_, ?_, -Complex.I, by simp, by simp; norm_num, rfl, rfl⟩
  · simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl) <;> norm_num
  · simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton]
    refine pairwise_pair.2 fun _ => ?_
    rw [dist_comm (1 : ℂ), and_self, Complex.dist_eq]
    norm_num

/-- A chart of a pair of pants gives a star in it. -/
theorem isStar_of_pants (hφ : IsPieceChart X C (P ∪ X.markedPoints) 2 pantsHoles φ) :
    IsStar X C P (φ '' openHoledDisc 2 pantsHoles)
      ((fun s => φ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles))
      ((fun s => φ '' s) '' {segment ℝ (-Complex.I) (-(2 : ℝ) * Complex.I)}) :=
  .inl ⟨2, pantsHoles, _, _, φ, Finset.card_le_two, isStandardGraph_pants, hφ, rfl, rfl, rfl⟩

/-- A decomposition into pairs of pants with seams has the cuts and points of a maximal marking. -/
theorem exists_marking_of_seams (A : Surface.Marking X) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = A.curves ∧ N.points = A.points := by
  have hC : IsCutSystem I A.curves A.points := ⟨A.finite_curves, A.isSimpleClosedCurve,
    A.pairwise_disjoint, A.disjoint_boundary, A.points_subset, A.existsUnique_point⟩
  have h : ∀ U, ∃ G : Set (Set S) × Set (Set S), IsCutComponent I A.curves U →
      IsStar X A.curves A.points U G.1 G.2 := fun U => by
    by_cases hU : IsCutComponent I A.curves U
    · obtain ⟨x, hx, hUx⟩ := id hU
      obtain ⟨φ, -, hφ, hxφ, -⟩ := A.exists_pants x hx
      obtain rfl : φ '' openHoledDisc 2 pantsHoles = U :=
        (eq_connectedComponentIn_of_mem hφ.2.2.1 hxφ).trans hUx.symm
      exact ⟨(_, _), fun _ => isStar_of_pants hφ⟩
    · exact ⟨(∅, ∅), fun h => absurd h hU⟩
  choose G hG using h
  obtain ⟨N, hN, hc, hp, -⟩ := exists_marking hC (fun U => (G U).1) (fun U => (G U).2) hG
  exact ⟨N, hN, hc, hp⟩

/-- The star of a pair of pants may be drawn in any of its charts. -/
theorem exists_isPantsChart (hM : IsMaximal M)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = M.curves ∧ N.points = M.points ∧
      ∃ G D, N.IsPantsChart G D φ := by
  classical
  obtain ⟨N, hN, hc, hp, h⟩ := exists_marking (isCutSystem M)
    (fun U => if U = φ '' openHoledDisc 2 pantsHoles then
      (fun s => φ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles)
        else seamsIn M.edges U)
    (fun U => if U = φ '' openHoledDisc 2 pantsHoles then
      (fun s => φ '' s) '' {segment ℝ (-Complex.I) (-(2 : ℝ) * Complex.I)}
        else seamsIn M.distinguished U) fun U hU => by
      by_cases e : U = φ '' openHoledDisc 2 pantsHoles
      · subst e
        simpa using isStar_of_pants hφ
      · simpa [e] using hM U hU
  refine ⟨N, hN, hc, hp, _, {segment ℝ (-Complex.I) (-(2 : ℝ) * Complex.I)},
    ⟨_, isStandardGraph_pants⟩, hc.symm ▸ hp.symm ▸ hφ, ?_, ?_⟩
  · exact (h _ hφ.2.2.1).1.trans (if_pos rfl)
  · exact (h _ hφ.2.2.1).2.trans (if_pos rfl)

/-- A maximal marking with pairs of pants as pieces has the cuts of a decomposition with standard
seams. -/
theorem exists_isStandard_curves (hM : IsMaximal M)
    (h : ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3) :
    ∃ A : Surface.Marking X, A.IsStandard ∧ M.curves = A.curves := by
  obtain ⟨A, hA, hAM⟩ := FurtherNotions.LegoGraph.exists_isStandard_of_card (N := M) fun x hx => by
    have hU : IsCutComponent I M.curves (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) :=
      ⟨x, hx, rfl⟩
    rcases hM _ hU with ⟨R, a, G, D, φ, -, hG, hφ, hφU, he, -⟩ | ⟨hT, -⟩
    · refine ⟨R, a, G, D, φ, hG, ?_, hφ, hφU ▸ mem_connectedComponentIn hx, hφU ▸ he⟩
      obtain ⟨ha, hd, v, hv, -⟩ := hG
      have := (Marking.isOfType_image ((norm_nonneg v).trans_lt hv) (fun z hz => (ha z hz).2) hd
        hφ).type_unique (hφU ▸ h _ hU)
      omega
    · exact absurd (hT.type_unique (h _ hU)).2.2 (by norm_num)
  exact ⟨A, hA, hAM.1⟩

end FurtherTheorems.MaximalMarkings
