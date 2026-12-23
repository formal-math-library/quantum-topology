import Canon.Lemmas.Braid.ClosedBraid.BorromeanRings
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.BorromeanBrunnian
import Canon.Lemmas.LinkPoly.JonesEmptyLink
import Canon.Lemmas.LinkPoly.KinkMove
import Canon.Lemmas.Lescop.BorromeanSurgery

/-!
# Lescop's coefficient on the sublinks of the Borromean rings

The three graphs over the angle which form the Borromean rings have the closure of `(σ₀⁻¹ σ₁)³`
as a diagram. Their proper sublinks are trivial, and a trivial link has a diagram without
crossings, so two rings have `ζ = 0` and one ring has `ζ = -1/24`.

## Main results

* `Lescop.isZeta_trivialLink_zero`, `Lescop.isZeta_trivialLink_one`: the values on trivial links.
* `Lescop.exists_borromeanWord_sublink_isZeta`: a link with the Borromean diagram, zero linking
  numbers and these values on its sublinks.
-/

noncomputable section

open Diagram Braid
open scoped Manifold

namespace Lescop

variable {n : ℕ}

/-- A link isotopic to a trivial link with two or more components has `ζ = 0`: it has a split
diagram, whose state sums vanish. -/
theorem isZeta_trivialLink_zero (hn : 2 ≤ n)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB (Knot.trivialLink n).toSphere) : IsZeta L 0 := by
  refine ⟨LinkPoly.KauffmanWitness.unlink n, LinkPoly.KauffmanWitness.unlinkOrientation n fun _ =>
      true,
    (PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl).of_isotopic
      (h.trans (Knot.trivialLink_isotopic_unlink n).toSphere).symm,
    Or.inr ⟨hn, 0, ?_, by simp [mixedDerivative]⟩⟩
  rintro (d | i)
  · exact d.1.elim0
  · rw [zero_mul, LinkPoly.potentialSum, if_neg]
    rintro ⟨-, h1⟩
    have : n = 1 := h1
    omega

/-- A knot isotopic to the unknot has `ζ = -1/24`. -/
theorem isZeta_trivialLink_one
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : L.IsotopicB (Knot.trivialLink 1).toSphere) : IsZeta L (-1 / 24) := by
  have hD : (LinkPoly.KauffmanWitness.unlink 1).IsDiagramOfSphere
      (LinkPoly.KauffmanWitness.unlinkOrientation 1 fun _ => true) L :=
    (PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl).of_isotopic
      (h.trans (Knot.trivialLink_isotopic_unlink 1).toSphere).symm
  rw [isZeta_knot_iff hD,
    LinkPoly.symmetrizedAlexander_eq_one_of_numCrossings_eq_zero _ _ rfl (le_refl 1),
    secondDerivative, ← LaurentPolynomial.T_zero, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  norm_num

/-- The graphs over the angle which form the Borromean rings have the closure diagram of
`(σ₀⁻¹ σ₁)³`. -/
theorem isDiagramOf_borromeanGraph :
    (closureDiagram borromeanWord).IsDiagramOf (closureOrientation borromeanWord)
      Knot.borromeanGraph := by
  obtain ⟨w, L, hw, hL, hiso⟩ := ClosedBraid.isClosure_borromeanGraph
  obtain ⟨L', hL', hiso'⟩ := hL.exists_isotopic_of_mk_eq (w' := borromeanWord) hw
  exact hL'.isDiagramOf.of_isotopic (hiso'.symm.trans hiso)

/-- **A link with the Borromean diagram and trivial proper sublinks**: different components have
linking number zero, two components have `ζ = 0` and one has `ζ = -1/24`. -/
theorem exists_borromeanWord_sublink_isZeta :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (closureDiagram borromeanWord).IsDiagramOfSphere (closureOrientation borromeanWord) L ∧
        L.IsBorromeanRings ∧ (∀ i j, i ≠ j → L.sphereLinkingNumber i j = 0) ∧
        (∀ f : Fin 2 ↪ Fin 3, IsZeta (L.sublink f) 0) ∧
        ∀ f : Fin 1 ↪ Fin 3, IsZeta (L.sublink f) (-1 / 24) := by
  refine ⟨Knot.borromeanGraph.toSphere, isDiagramOf_borromeanGraph.toSphere,
    Knot.isBorromeanRings_borromeanGraph, fun i j hij => ?_,
    fun f => isZeta_trivialLink_zero le_rfl (Knot.isBrunnian_borromeanGraph 2 f (by norm_num)),
    fun f => isZeta_trivialLink_one (Knot.isBrunnian_borromeanGraph 1 f (by norm_num))⟩
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere (Knot.Link.IsotopicB.refl _),
    linkingNumber_borromeanWord isDiagramOf_borromeanGraph hij]

end Lescop
