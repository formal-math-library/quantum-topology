import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.LinkPoly.MortonCromwell.ClosedWords
import Canon.Lemmas.LinkPoly.MortonCromwell.Knots
import Canon.Topology.Knot.Braid.SigmaRelations
import Canon.Topology.Knot.Braid.Word

/-!
# The Kinoshita–Terasaka knot as a closed braid

`LinkPoly.MortonCromwell.kinoshitaTerasakaWord` is a word on four strands and
`LinkPoly.MortonCromwell.twistLetters` one on three strands.

## Main results

* `Published3.Links.KinoshitaTerasakaBraid.isKinoshitaTerasakaKnot_iff`: a knot is the
  Kinoshita–Terasaka knot exactly when the closure of the first word is a diagram of its mirror
  image.
* `Published3.Links.KinoshitaTerasakaBraid.ofWord_twistLetters`: the second word is the inverse of
  the full twist.
-/

open scoped Manifold

open Braid LinkPoly.MortonCromwell

namespace Published3.Links.KinoshitaTerasakaBraid

/-- A knot of the 3-sphere is the Kinoshita–Terasaka knot if and only if the closure of the word
`LinkPoly.MortonCromwell.kinoshitaTerasakaWord`, with some direction, is a diagram of its mirror
image. -/
theorem isKinoshitaTerasakaKnot_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Knot.IsKinoshitaTerasakaKnot K ↔
      ∃ o : (closureDiagram kinoshitaTerasakaWord).Orientation,
        (closureDiagram kinoshitaTerasakaWord).IsDiagramOfSphere o K.sphereMirror := by
  have key : ∀ J : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsKinoshitaTerasakaKnot J →
        ∃ o : (closureDiagram kinoshitaTerasakaWord).Orientation,
          (closureDiagram kinoshitaTerasakaWord).IsDiagramOfSphere o J.sphereMirror := by
    intro J hJ
    obtain ⟨K', rfl | rfl, hd⟩ := exists_closureDiagram_of_isKinoshitaTerasakaKnot hJ
    · exact ⟨_, hd⟩
    · obtain ⟨o, ho⟩ := (closureOrientation kinoshitaTerasakaWord).exists_reverse
      have h := hd.reverse ho
      rw [Knot.Link.reverse_reverse] at h
      exact ⟨o, h⟩
  refine ⟨key K, fun ⟨o, ho⟩ => ?_⟩
  obtain ⟨-, J, -, hJ⟩ := exists_conwayKnot_kinoshitaTerasakaKnot
  obtain ⟨o', ho'⟩ := key J hJ
  obtain ⟨t, ht⟩ := hJ
  rcases ho.isotopicB_or_reverse ho' with h | h
  · have h2 := isotopic_sphereMirror h
    rw [sphereMirror_sphereMirror_eq, sphereMirror_sphereMirror_eq] at h2
    exact ⟨t, ht.of_isotopic h2.symm⟩
  · have h2 := isotopic_sphereMirror h
    obtain ⟨t', ht'⟩ := t.exists_reverse
    have h3 : K.IsotopicB J.reverse := by
      rw [sphereMirror_sphereMirror_eq] at h2
      refine h2.trans ?_
      have : J.sphereMirror.reverse.sphereMirror = J.sphereMirror.sphereMirror.reverse := rfl
      rw [this, sphereMirror_sphereMirror_eq]
      exact Knot.Link.IsotopicB.refl _
    exact ⟨t', (ht.reverse ht').of_isotopic h3.symm⟩

/-- The word `LinkPoly.MortonCromwell.twistLetters` is the inverse of the full twist of three
strands. -/
theorem ofWord_twistLetters :
    BraidGroup.ofWord 3 twistLetters = (BraidGroup.fullTwist 3)⁻¹ := by
  have h := BraidGroup.sigma_braid_of_succ (n := 3) (0 : Fin 2) (1 : Fin 2) rfl
  have h1 : BraidGroup.halfTwist 3 =
      BraidGroup.sigma (0 : Fin 2) * BraidGroup.sigma (1 : Fin 2) *
        BraidGroup.sigma (0 : Fin 2) := rfl
  have h2 : BraidGroup.ofWord 3 twistLetters =
      (BraidGroup.sigma (0 : Fin 2) * BraidGroup.sigma (1 : Fin 2) *
        BraidGroup.sigma (0 : Fin 2) * (BraidGroup.sigma (1 : Fin 2) *
          BraidGroup.sigma (0 : Fin 2) * BraidGroup.sigma (1 : Fin 2)))⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
    rfl
  rw [h2, ← h, BraidGroup.fullTwist, h1, sq]

end Published3.Links.KinoshitaTerasakaBraid
