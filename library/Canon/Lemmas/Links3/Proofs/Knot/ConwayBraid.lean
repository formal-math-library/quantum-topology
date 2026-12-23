/-
The braid word for the Conway knot closes to the mirror image of the official Conway knot.
-/
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.LinkPoly.MortonCromwell.ClosedWords
import Canon.Lemmas.LinkPoly.MortonCromwell.Knots

/-!
# A braid word for the Conway knot

The proofs on the polynomials of cables close the word `LinkPoly.MortonCromwell.conwayWord` on four
strands.  Up to their direction the closures are the mirror images of the official Conway knots,
`Knot.IsConwayKnot`.

## Main results

* `Published3.Links.isConwayKnot_sphereMirror_iff`: the mirror images of the Conway knots are the
  closures of the word, up to direction.
-/

open scoped Manifold
open Braid Diagram Knot LinkPoly.MortonCromwell

namespace Published3.Links

/-- If a code is a diagram of a knot with one of its directions, it is one of every knot that is
isotopic to this knot or to its reverse. -/
private theorem exists_isDiagramOfSphere {P : PD}
    {K J : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : ∃ o : P.Orientation, P.IsDiagramOfSphere o J)
    (hK : K.IsotopicB J ∨ K.IsotopicB J.reverse) :
    ∃ o : P.Orientation, P.IsDiagramOfSphere o K := by
  obtain ⟨o, ho⟩ := h
  rcases hK with hK | hK
  · exact ⟨o, ho.of_isotopic hK.symm⟩
  · exact ⟨⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
      fun k => !o.loopDir k⟩, (ho.reverse fun _ => rfl).of_isotopic hK.symm⟩

/-- **The braid word for the Conway knot.**  The mirror image of a knot `K` of the 3-sphere is a
Conway knot exactly when `K`, with one of its two directions, is a closure of `conwayWord`. -/
theorem isConwayKnot_sphereMirror_iff
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsConwayKnot K.sphereMirror ↔
      ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        IsClosure (BraidGroup.mk 4 (FreeGroup.mk conwayWord)) L ∧
          (K.IsotopicB L.toSphere ∨ K.IsotopicB L.toSphere.reverse) := by
  constructor
  · intro h
    obtain ⟨K', hK', L, hL, hd⟩ := exists_closureDiagram_of_isConwayKnot h
    refine ⟨L, isClosure_of_isoCarrying hd (PD.IsoCarrying.refl _ _), ?_⟩
    rw [sphereMirror_sphereMirror_eq] at hK'
    rcases hK' with rfl | rfl
    · exact Or.inl hL
    · exact Or.inr (by simpa only [Link.reverse_reverse] using hL.reverse)
  · rintro ⟨L, hL, hK⟩
    obtain ⟨C, -, hC, -⟩ := exists_conwayKnot_kinoshitaTerasakaKnot
    obtain ⟨C', hC', hd⟩ := exists_closureDiagram_of_isConwayKnot hC
    obtain ⟨o, ho⟩ := exists_isDiagramOfSphere (J := L.toSphere)
      ⟨_, L, .refl _, isDiagramOf_of_isClosure hL⟩ hK
    obtain ⟨o', ho'⟩ : ∃ o' : (closureDiagram conwayWord).Orientation,
        (closureDiagram conwayWord).IsDiagramOfSphere o' C.sphereMirror :=
      exists_isDiagramOfSphere ⟨_, hd⟩ (by
        rcases hC' with rfl | rfl
        · exact Or.inl (.refl _)
        · exact Or.inr (by rw [Link.reverse_reverse]; exact .refl _))
    refine exists_isDiagramOfSphere hC ?_
    rcases ho.isotopicB_or_reverse ho' with h | h
    · exact Or.inl (sphereMirror_sphereMirror_eq C ▸ isotopic_sphereMirror h)
    · refine Or.inr ?_
      have := isotopic_sphereMirror h
      rwa [show C.sphereMirror.reverse.sphereMirror = C.sphereMirror.sphereMirror.reverse from
        Link.ext fun _ _ => rfl, sphereMirror_sphereMirror_eq] at this

end Published3.Links
