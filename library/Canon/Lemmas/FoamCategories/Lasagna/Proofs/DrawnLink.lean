/-
The smooth links of which a drawn diagram is the diagram.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.ClosureLift
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.FloerLinks.SameLink.Merge
import Canon.Lemmas.FloerLinks.SameLink.ShortCuts
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Code
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeUnique

/-!
# A drawn diagram determines a link

A `GlFoam.DrawnDiagram` consists of straight segments in the plane.  It is the diagram of a smooth
link of space, and of one only up to isotopy.  Conversely every regular projection of a link is
drawn by such a diagram (`FloerLinks.Picture.exists_drawnLink_of_isProjectionOf`).

## Main results

* `GlFoam.DrawnDiagram.exists_draws`
-/

open FoamCat FloerLinks.SameLink FloerLinks.SphereLoops
open scoped Manifold

namespace GlFoam.DrawnDiagram

/-- Cut once before and once after each crossing, the segments of crossings are apart. -/
theorem crossingsApart_of_isShort {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}
    (hS : IsShort D S) : CrossingsApart (cutDiagram D S hS.toIsCuts) := by
  intro q q' h
  obtain rfl := hS.start_injective (h.trans (hS.point_start_nextPiece q).symm)
  refine or_iff_not_and_not.2 fun ⟨hq, hq'⟩ => ?_
  have hstop : stop q ≠ 1 := by
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hq
    obtain ⟨c, rfl | rfl⟩ : ∃ c, hS.overPiece c = q ∨ hS.underPiece c = q := hq
    · obtain ⟨a, b, -, -, hb, hb₁, e⟩ := hS.over c
      have h₁ := (hS.piece_spec (hS.overPiece c)).2.2.2.2.2.2 b (by simp [e])
      have h₂ := (hS.overParam_mem_Ioo c).1
      exact ((h₁.resolve_left (by linarith)).trans_lt hb₁).ne
    · obtain ⟨a, b, -, -, hb, hb₁, e⟩ := hS.under c
      have h₁ := (hS.piece_spec (hS.underPiece c)).2.2.2.2.2.2 b (by simp [e])
      have h₂ := (hS.underParam_mem_Ioo c).1
      exact ((h₁.resolve_left (by linarith)).trans_lt hb₁).ne
  have hp : parent (hS.nextPiece q) = parent q := by
    simp only [IsCuts.nextPiece, dif_neg hstop, parent_pieceFrom]
  refine (cutDiagram D S hS.toIsCuts).tail_ne_head q ?_
  rw [← eq_of_parent_eq hq hq' hp.symm] at h
  exact h

/-- **A drawn diagram is the diagram of one link.**  Some smooth link `L` of space has the diagram
`D`, and every other one is isotopic to `L`, up to the numbering of the components. -/
theorem exists_draws (D : DrawnDiagram) :
    ∃ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (∃ h, Draws D L h) ∧
        ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
          (∃ h, Draws D L' h) → L.Equivalent L' := by
  have ho (c) := overParam_mem (D := D) c
  have hu (c) := underParam_mem (D := D) c
  obtain ⟨S, hS, -⟩ := exists_isShort D
    (a := fun c => overParam D c / 2) (b := fun c => (overParam D c + 1) / 2)
    (a' := fun c => underParam D c / 2) (b' := fun c => (underParam D c + 1) / 2)
    (fun c => ⟨by linarith [(ho c).1], by linarith [(ho c).1], by linarith [(ho c).2],
      by linarith [(ho c).2]⟩)
    fun c => ⟨by linarith [(hu c).1], by linarith [(hu c).1], by linarith [(hu c).2],
      by linarith [(hu c).2]⟩
  obtain ⟨n, P, comp, lo, hi, hL, -⟩ := exists_lifts (crossingsApart_of_isShort hS)
  obtain ⟨δ, hδ, hround⟩ := hL.exists_rounded zero_lt_one
  obtain ⟨L, h, -, hd, -⟩ := hround ⟨δ / 4, δ / 2, by positivity, by linarith⟩ (half_lt_self hδ)
  replace hd := draws_of_cut _ hd
  refine ⟨n, L, ⟨h, hd⟩, fun L' ⟨h', hd'⟩ => ?_⟩
  obtain ⟨Q, hQ⟩ := hd.2.1
  obtain ⟨Q', hQ'⟩ := hd'.2.1
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents Q
  obtain ⟨P', o', hP'⟩ := Diagram.PD.exists_presents Q'
  exact (hP.isDiagramOf hQ).equivalent <| (hP'.isDiagramOf hQ').of_isoCarrying <|
    (Supplements.DrawingCode.isCodedBy hd' hQ' hP').isoCarrying
      (Supplements.DrawingCode.isCodedBy hd hQ hP)

end GlFoam.DrawnDiagram
