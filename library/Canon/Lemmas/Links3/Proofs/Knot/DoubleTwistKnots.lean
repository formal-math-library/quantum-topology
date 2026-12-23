import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothEquivalence
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Lemmas.SharedLemmasB.Proofs.DoubleTwistKnots
import Canon.Lemmas.Checks.Knot.DoubleTwistSymmetry
import Canon.Lemmas.Checks.Proofs.LinkEquivalence
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Knot.DescendingTrefoil
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram
import Canon.Lemmas.Links3.Proofs.Diagram.CommonDiagram

/-!
# Double twist knots and twist knots

The double twist diagram `J(k, l)` is written twice: `Canon.doubleTwistDiagram k l` closes up a
code of a rational tangle, and `Knot.doubleTwistDiagram k l` is the official 2-bridge diagram
`Diagram.twoBridge [k, -l]`. The two are the same diagram, up to the names of the crossings, so the
links that they draw are the same: the double twist links of period one are those of the 3-sphere
that lie in space.

A twist knot of period one is a knot that is `J(2, n)` or `J(-2, n)` for some integer `n`. The
official twist knots `Knot.IsTwistKnot p` are the knots `J(2, 2p)`, with a negative clasp. Since
`J(2, 2p - 1)` is `J(-2, 2p - 2)`, and `J(-2, n)` the mirror image of `J(2, -n)`, the first are the
knots that are official twist knots or mirror images of official twist knots.

## Main results

* `Published3.Links.DoubleTwist.isIso_twoBridge`: the diagrams agree.
* `Published3.Links.DoubleTwist.isDoubleTwist_iff`, `isDoubleTwist_ofPeriodOne_iff`: the double
  twist links agree.
* `Published3.Links.DoubleTwist.isTwistKnot_iff`, `isTwistKnot_iff_exists_isTwistKnot`: the twist
  knots agree.
-/

noncomputable section

open scoped Manifold

namespace Published3.Links.DoubleTwist

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### The diagrams and the links -/

/-- **The double twist diagrams agree.** The official 2-bridge diagram of the list `[k, -l]`, read
as a code with numbered slots, is the double twist diagram `J(k, l)`, up to a renumbering of the
crossings and half turns. -/
theorem isIso_twoBridge (k l : ℤ) :
    (Diagram.twoBridge [k, -l]).toUnoriented.IsIso (Canon.doubleTwistDiagram k l) :=
  Knot.isIso_doubleTwistDiagram_toUnoriented k l

/-- **The double twist links agree.** A link of period `2π` in space is the double twist link
`J(k, l)` when run with period one exactly when its image in the 3-sphere is the official double
twist link `J(k, l)`. -/
theorem isDoubleTwist_iff {k l : ℤ} {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsDoubleTwist k l ↔ Knot.IsDoubleTwist k l L.toSphere :=
  SharedLemmasB.DoubleTwistKnots.isDoubleTwist_iff k l L

/-- **The double twist links agree.** A link of period one is the double twist link `J(k, l)`
exactly when the image in the 3-sphere of the same link, run with period `2π`, is the official
double twist link `J(k, l)`. -/
theorem isDoubleTwist_ofPeriodOne_iff {k l : ℤ} {L : Canon.Link} :
    L.IsDoubleTwist k l ↔
      Knot.IsDoubleTwist k l (Knot.Link.ofPeriodOne L (Equiv.refl _)).toSphere := by
  rw [← isDoubleTwist_iff, Knot.Link.toPeriodOne_ofPeriodOne]

/-- **The twist knots agree.** A knot of period `2π` in space is a twist knot when run with period
one exactly when its image in the 3-sphere is an official double twist knot `J(2, n)` or `J(-2, n)`
for some integer `n`. -/
theorem isTwistKnot_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.IsTwistKnot ↔
      ∃ n : ℤ, Knot.IsDoubleTwist 2 n K.toSphere ∨ Knot.IsDoubleTwist (-2) n K.toSphere :=
  exists_congr fun _ => or_congr isDoubleTwist_iff isDoubleTwist_iff

/-! ### The official twist knots -/

variable {n : ℕ} {K : Knot.Link (𝓡 3) S3 n}

/-- A link drawn by the numerator closure of the rational tangle of `[-k, l]` is the double twist
link `J(k, l)`. -/
theorem isDoubleTwist_of_numerator {k l : ℤ}
    {o : (Diagram.numerator (Diagram.rationalTangle [-k, l])).Orientation}
    (h : (Diagram.numerator (Diagram.rationalTangle [-k, l])).IsDiagramOfSphere o K) :
    Knot.IsDoubleTwist k l K := by
  obtain ⟨L, hL, hd⟩ := h
  obtain ⟨D, hp, hD⟩ := hd.turnOver
  have hi := Diagram.numerator_rationalTangle_turnOver_iso [-k, l]
  rw [show [-k, l].map Neg.neg = [k, -l] by simp] at hi
  obtain ⟨o', ho'⟩ := hp.of_iso hi
  exact ⟨o', L, hL, D, ho', hD⟩

set_option maxRecDepth 100000 in
/-- Some link is both `J(2, 2p - 1)` and `J(-2, 2p - 2)`. -/
theorem exists_isDoubleTwist_and_isDoubleTwist (p : ℤ) :
    ∃ (m : ℕ) (K : Knot.Link (𝓡 3) S3 m), Knot.IsDoubleTwist 2 (2 * p - 1) K ∧
      Knot.IsDoubleTwist (-2) (2 * p - 2) K := by
  by_cases hp : p = 1
  · subst hp
    obtain ⟨m, K, o, h⟩ := CommonDiagram.exists_link (Knot.doubleTwistDiagram (-2) 0)
    obtain rfl : m = 1 := by
      rw [← h.numComponents_eq]
      decide
    have hK : K.IsotopicB Knot.unknot.toSphere := by
      obtain ⟨L, hKL, D, hP, hD⟩ := h
      exact hKL.trans (Diagram.PlaneDiagram.IsDiagramOf.isotopic_unknot_of_crossingNumber_le_two hD
        (by rw [← hP.numCrossings_eq]; decide)).toSphere
    obtain ⟨L, hL, D, hP, hD⟩ := Diagram.Example.isDiagramOfSphere_descendingCode_unknot
    obtain ⟨o', ho'⟩ := hP.of_iso
      (show Diagram.Example.descendingCode.Iso (Knot.doubleTwistDiagram 2 1) by decide)
    exact ⟨1, K, ⟨o', L, hK.trans hL, D, ho', hD⟩, o, h⟩
  · obtain ⟨m, K, o, h⟩ := CommonDiagram.exists_link
      (Diagram.numerator (Diagram.rationalTangle [-2, 2 * p - 1]))
    obtain ⟨m', K', o', h'⟩ := CommonDiagram.exists_link
      (Diagram.numerator (Diagram.rationalTangle [- -2, 2 * p - 2]))
    obtain ⟨g, hg, hgi⟩ := Knot.TwoBridgeCover.exists_isotopicB_refl_image_carrier
      (p := 4 * p - 3) (q := 1 - 2 * p) (q' := 2 * p - 2) (σ := -1) (σ' := 1)
      (by omega) (by omega) (by omega)
      (by simp [Diagram.fraction]; ring) (by simp [Diagram.fraction]; ring)
      (Or.inl (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)) h h'
    obtain ⟨f, hc, h0, h1⟩ := Canon.exists_family_of_isotopicB hg.symm
    have hK : Knot.OrientationPreservingEquivalent K.carrier K'.carrier :=
      Checks.LinkEquivalence.orientationPreservingEquivalent_iff_ambientIsotopic.2
        ⟨f, hc, Homeomorph.ext h0, (congrArg (· '' K.carrier) (funext h1)).trans hgi⟩
    obtain rfl := Knot.Link.eq_of_orientationPreservingEquivalent K K' hK
    exact ⟨m, K, isDoubleTwist_of_numerator h, CommonDiagram.exists_isDiagramOfSphere
      (isDoubleTwist_of_numerator h')
      (K.unorientedEquivalent_of_orientationPreservingEquivalent K' hK).symm⟩

/-- The links `J(2, 2p - 1)` and `J(-2, 2p - 2)` are the same. -/
theorem isDoubleTwist_two_iff {p : ℤ} :
    Knot.IsDoubleTwist 2 (2 * p - 1) K ↔ Knot.IsDoubleTwist (-2) (2 * p - 2) K := by
  obtain ⟨m, K₀, h, h'⟩ := exists_isDoubleTwist_and_isDoubleTwist p
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · obtain rfl : m = n := h.choose_spec.numComponents_eq.symm.trans
      hK.choose_spec.numComponents_eq
    exact CommonDiagram.exists_isDiagramOfSphere h' (CommonDiagram.unorientedEquivalent h hK)
  · obtain rfl : m = n := h'.choose_spec.numComponents_eq.symm.trans
      hK.choose_spec.numComponents_eq
    exact CommonDiagram.exists_isDiagramOfSphere h (CommonDiagram.unorientedEquivalent h' hK)

/-- The mirror image of a link is `J(k, l)` exactly when the link is `J(-k, -l)`. -/
theorem isDoubleTwist_sphereMirror_iff {k l : ℤ} :
    Knot.IsDoubleTwist k l K.sphereMirror ↔ Knot.IsDoubleTwist (-k) (-l) K := by
  have key : ∀ {k l : ℤ} {K : Knot.Link (𝓡 3) S3 n}, Knot.IsDoubleTwist k l K →
      Knot.IsDoubleTwist (-k) (-l) K.sphereMirror := by
    rintro k l K ⟨o, h⟩
    obtain ⟨L, hL, D, hP, hD⟩ := LinkPoly.MortonCromwell.isDiagramOfSphere_mirror h
    obtain ⟨o', ho'⟩ := hP.of_iso (Checks.DoubleTwist.iso_mirror_doubleTwistDiagram k l)
    exact ⟨o', L, hL, D, ho', hD⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq K]
    exact key h
  · simpa using key h

/-- **The twist knots agree with the official ones, up to mirror images.** A knot of period `2π` in
space is a twist knot when run with period one exactly when its image in the 3-sphere, or the mirror
image of this, is the official twist knot with `p` full twists for some integer `p`. -/
theorem isTwistKnot_iff_exists_isTwistKnot
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.IsTwistKnot ↔
      ∃ p : ℤ, Knot.IsTwistKnot p K.toSphere ∨ Knot.IsTwistKnot p K.toSphere.sphereMirror := by
  have hm : ∀ p : ℤ, Knot.IsTwistKnot p K.toSphere.sphereMirror ↔
      Knot.IsDoubleTwist (-2) (2 * -p) K.toSphere := fun p => by
    rw [mul_neg]
    exact isDoubleTwist_sphereMirror_iff
  rw [isTwistKnot_iff]
  constructor
  · rintro ⟨n, h | h⟩
    · obtain ⟨p, rfl | rfl⟩ := Int.even_or_odd' n
      · exact ⟨p, Or.inl h⟩
      · refine ⟨-p, Or.inr ((hm _).2 ?_)⟩
        rw [show 2 * p + 1 = 2 * (p + 1) - 1 by ring, isDoubleTwist_two_iff] at h
        rwa [neg_neg, show 2 * p = 2 * (p + 1) - 2 by ring]
    · obtain ⟨p, rfl | rfl⟩ := Int.even_or_odd' n
      · exact ⟨-p, Or.inr ((hm _).2 (by rwa [neg_neg]))⟩
      · refine ⟨p + 1, Or.inl ?_⟩
        have h' : Knot.IsDoubleTwist 2 (2 * -p - 1) K.toSphere.sphereMirror :=
          isDoubleTwist_sphereMirror_iff.2 (by rwa [show -(2 * -p - 1) = 2 * p + 1 by ring])
        have h2 := isDoubleTwist_sphereMirror_iff.1 (isDoubleTwist_two_iff.1 h')
        rwa [neg_neg, show -(2 * -p - 2) = 2 * (p + 1) by ring] at h2
  · rintro ⟨p, h | h⟩
    · exact ⟨2 * p, Or.inl h⟩
    · exact ⟨2 * -p, Or.inr ((hm p).1 h)⟩

end Published3.Links.DoubleTwist
