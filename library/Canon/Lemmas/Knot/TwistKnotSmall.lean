/-
The double twist knots `J(-2, 0)`, `J(-2, 2)`, `J(-2, -2)` and `J(-2, 4)`.
-/
import Canon.Knot.DoubleTwist
import Canon.Knot.FigureEight
import Canon.Knot.SmallTwistKnots
import Canon.Knot.Standard
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TwistKnotPlats

/-!
# The small twist knots with a negative clasp

The diagram of `J(-2, 0)` has two crossings, so its knot is trivial.  The diagrams of `J(-2, 2)`
and of `J(-2, -2)` are closure diagrams of three-strand braids whose closures are the
figure-eight knot and the right-handed trefoil; both knots are invertible, and a code has one
knot up to its direction.

## Main results

* `Knot.IsDoubleTwist.small_twist_knots`: for `n = 0, 1, -1, 2` the knot `J(-2, 2 n)` is the
  unknot, the figure-eight knot, the right-handed trefoil and the knot `6_1`.
-/

open scoped Manifold
open Diagram Braid

namespace Knot

/-- A knot with the closure diagram of a word as a diagram, up to renumbering, is isotopic, up to
its direction, to every closure of the braid of the word. -/
theorem isotopicB_or_reverse_of_closureDiagram_iso {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hc : ClosedBraid.numCycles (strandPerm w) = 1) {P : Diagram.PD}
    (hP : (closureDiagram w).Iso P) {o : P.Orientation}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : P.IsDiagramOfSphere o K)
    {J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hJ : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) J) :
    K.IsotopicB J.toSphere ∨ K.IsotopicB J.reverse.toSphere := by
  obtain ⟨L, hL⟩ : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraid w L := by
    have := ClosedBraid.exists_isClosedBraid w
    rwa [hc] at this
  have he : L.IsotopicB J := Link.equivalent_iff_isotopic.1
    ((ClosedBraid.isClosure_of_isClosedBraid hL).equivalent hJ)
  obtain ⟨L', hJ', D, hD, hDL⟩ := (hL.isDiagramOf.of_isotopic he).toSphere
  obtain ⟨o', ho'⟩ := hD.of_iso hP
  rw [Link.toSphere_reverse]
  exact hK.isotopicB_or_reverse ⟨L', hJ', D, ho', hDL⟩

/-- The braid `σ₀ σ₁ σ₀ σ₁` on three strands closes up to the right-handed trefoil: it is a
conjugate of the stabilisation `σ₀³ σ₁` of `σ₀³`. -/
theorem isClosure_rightTrefoil_three_strands :
    IsClosure (BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, true), (0, true), (1, true)]))
      rightTrefoil := by
  have h : (BraidGroup.σ 0 : BraidGroup 3) * BraidGroup.σ 1 * BraidGroup.σ 0 =
      BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 1 :=
    BraidGroup.σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  have h2 : BraidGroup.inclSucc 2 (BraidGroup.σ 0) = (BraidGroup.σ 0 : BraidGroup 3) :=
    BraidGroup.inclSucc_σ 2 0
  have h1 : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true), (1, true)] :
      FreeGroup (Fin (3 - 1))) =
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 := rfl
  have key : BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, true), (0, true), (1, true)]) =
      (BraidGroup.σ 0)⁻¹ * (BraidGroup.inclSucc 2 (BraidGroup.σ 0 ^ 3) *
        BraidGroup.σ (1 : Fin (2 + 1 - 1))) * (BraidGroup.σ 0)⁻¹⁻¹ := by
    rw [h1, map_mul, map_mul, map_mul, BraidGroup.mk_of, BraidGroup.mk_of, map_pow, h2,
      mul_assoc, mul_assoc, ← mul_assoc (BraidGroup.σ 1), ← h]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_inv, inv_mul_cancel_left]
  rw [key]
  exact (isClosure_conj_iff _).2
    (ClosedBraid.isClosure_rightTrefoil.stabilise (1 : Fin (2 + 1 - 1)) rfl true)

/-- **The small twist knots.**  A knot `J(-2, 2 n)` is the unknot, the figure-eight knot, the
right-handed trefoil or the knot `6_1` for `n = 0, 1, -1, 2`. -/
theorem IsDoubleTwist.small_twist_knots {n : ℤ}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsDoubleTwist (-2) (2 * n) K) :
    (n = 0 → K.IsotopicB unknot.toSphere) ∧ (n = 1 → K.IsotopicB figureEight.toSphere) ∧
      (n = -1 → K.IsotopicB rightTrefoil.toSphere) ∧ (n = 2 → IsSixOne K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · obtain ⟨o, L, hKL, D, hP, hD⟩ := hK
    have hc : D.crossingNumber ≤ 2 := by
      rw [← hP.numCrossings_eq]
      decide
    exact hKL.trans (hD.isotopic_unknot_of_crossingNumber_le_two hc).toSphere
  · obtain ⟨o, ho⟩ := hK
    have hiso : (closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false)]).Iso
        (doubleTwistDiagram (-2) (2 * 1)) := by decide +kernel
    rcases isotopicB_or_reverse_of_closureDiagram_iso _ (by decide) hiso ho
      (J := figureEight)
      (by rw [ClosedBraid.mk_figureEightWord]; exact ClosedBraid.isClosure_figureEight) with h | h
    · exact h
    · exact h.trans figureEight_isotopic_reverse.symm.toSphere
  · obtain ⟨o, ho⟩ := hK
    have hiso : (closureDiagram (n := 3) [(0, true), (1, true), (0, true), (1, true)]).Iso
        (doubleTwistDiagram (-2) (2 * -1)) := by decide +kernel
    rcases isotopicB_or_reverse_of_closureDiagram_iso _ (by decide) hiso ho
      isClosure_rightTrefoil_three_strands with h | h
    · exact h
    · exact h.trans rightTrefoil_isotopic_reverse.symm.toSphere
  · exact Or.inr hK

end Knot
