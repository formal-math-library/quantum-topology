/-
The laws of the canonical grading from the numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GenusTwo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.CanonicalLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.OddLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Orientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Generators

/-!
# The laws of the canonical grading from the numbers of solutions

What the laws of instanton homology need gives those of the canonical grading, too, since the
product of a surface of genus two with the circle has data with as many even as odd generators.

## Main results

* `FurtherProofs.InstantonKnot.ValueLaws.gradedDifference_eq_two`: the middle coefficient.
* `FurtherProofs.InstantonKnot.Numbers.canonicalLaws`: the laws.
-/

open Module InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- **The middle coefficient** for a surface of genus two, if the top line is odd and the even and
the odd part have the same dimension. -/
theorem ValueLaws.gradedDifference_eq_two (V : ValueLaws) {A : Marked} (hA : A.IsTwistedProduct 2)
    {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}
    (hε : d.IsParity ε)
    (ht : topEigenspace (d.muOfMap A.surface) d.muPoint (2 : ℕ) ≤ d.degreePart ε 1)
    (h0 : finrank ℂ ↥(d.degreePart ε 0) = finrank ℂ ↥(d.degreePart ε 1)) :
    gradedDifference (jointEigenspace (d.muOfMap A.surface) d.muPoint 0 2)
        (d.degreePart ε) = 2 := by
  obtain ⟨hv, hl⟩ := V.hasValues_of_isTwistedProduct two_pos hA d
  obtain ⟨δ, hδ⟩ := V.exists_degree d
  obtain ⟨T, hT, hT', hTε⟩ := d.exists_turn hδ
  have h1 (p : ZMod 2) := finrank_eq_of_hasValues_two (V.commute_muPoint d A.isCircleMap_surface) hv
    (hT _) hT' (V.mu_mem_parityPart d hε A.isCircleMap_surface p) (V.muPoint_mem_parityPart d hε p)
    (hTε ε p)
  have h2 : topEigenspace (d.muOfMap A.surface) d.muPoint (2 : ℕ) =
      jointEigenspace (d.muOfMap A.surface) d.muPoint 2 2 := by
    rw [topEigenspace_natCast]
    norm_num
  rw [h2] at ht hl
  have h3 := h1 0
  have h4 := h1 1
  rw [((V.isCompl_parityPart d hε).disjoint.mono_right ht).symm.eq_bot, finrank_bot] at h3
  rw [inf_eq_left.2 ht, hl] at h4
  rw [gradedDifference]
  omega

/-- **The laws of the canonical grading** from the numbers of solutions. -/
theorem Numbers.canonicalLaws (D : Numbers) (L : OperatorLaws) (T : TriangleLaw)
    (h : ∀ g : ℕ, 0 < g → g ≤ 2 →
      ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
        A.IsTwistedProduct g ∧ HasValues (d.muOfMap A.surface) d.muPoint g ∧
          finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1) :
    CanonicalLaws (D.laws L T h) := by
  obtain ⟨V⟩ := D.nonempty_values
  have W := V.valueLaws L T h
  have G := V.gradingLaws fun A => SurgeryFrame.nonempty_orientedFrame A.orientation
  refine W.canonicalLaws G (fun hg hA _ d _ hε => W.topEigenspace_le_parityPart V G hg hA d hε) ?_
  obtain ⟨A, a, hA, h0⟩ := Marked.exists_isTwistedProduct_finrank_le
  obtain ⟨f⟩ := SurgeryFrame.nonempty_orientedFrame A.orientation
  obtain ⟨d⟩ := nonempty_orientationData f a
  obtain ⟨ε, hε⟩ := G.exists_isCanonicalParity d
  have hp := G.isParity d hε
  refine ⟨A, a, d, ε, hA, hε, W.gradedDifference_eq_two hA d hp
    (W.topEigenspace_le_parityPart V G two_pos hA d hε) ?_⟩
  obtain ⟨ρ⟩ := D.nonempty_retraction (.ofData d hp (SurgeryFrame.nonempty_orientedFrame _))
  have := GaugeAnalysis.finite_criticalClass_of_isTransverseCurve a A.isTransverseCurve
  have h1 := OrientationData.finrank_parityPart_add A.isTransverseCurve hp
    ρ.differential_differential
  have h2 := (h0 d).2.2 ε hp
  omega

end FurtherProofs.InstantonKnot
