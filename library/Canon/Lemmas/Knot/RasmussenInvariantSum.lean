/-
Rasmussen's invariant of a knot: concordance, connected sum and the torus knot T(3, 2).
-/
import Canon.Knot.RasmussenInvariant
import Canon.Knot.Torus
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.DiagramIndependence
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Lee.ConcordanceInvariance
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.Positive

/-!
# Rasmussen's invariant of a knot under concordance and connected sum

The invariant `Knot.rasmussenInvariant` of a knot of the three-sphere is read off a chosen
oriented diagram.  This file restates, for the knot itself, the facts that are proved for
diagrams: the invariant is the number `s` of every oriented diagram of the knot, concordant
knots have the same invariant, the invariant is even and it is additive under connected sum.
It is `0` on the unknot and `2` on the torus knot `T(3, 2)`, the right-handed trefoil.
-/

open scoped Manifold

namespace Knot

variable {K K' K₁ K₂ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : Diagram.PD} {o : D.Orientation}

/-- The invariant of a knot is the number `s` of each of its oriented diagrams. -/
theorem rasmussenInvariant_eq_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K) :
    rasmussenInvariant K = KhovanovB.rasmussenS D o :=
  KhovanovB.rasmussenS_eq_of_isDiagramOfSphere
    (Diagram.PD.exists_isDiagramOfSphere_link K).choose_spec.choose_spec hD

/-- Rasmussen's invariant of a knot is even. -/
theorem rasmussenInvariant_even
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Even (rasmussenInvariant K) := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD]
  exact (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.2

/-- Concordant knots have the same Rasmussen invariant. -/
theorem Concordant.rasmussenInvariant_eq (h : Concordant K K') :
    rasmussenInvariant K = rasmussenInvariant K' := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨D', o', hD'⟩ := Diagram.PD.exists_isDiagramOfSphere_link K'
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD,
    rasmussenInvariant_eq_of_isDiagramOfSphere hD']
  exact KhovanovB.rasmussenS_eq_of_concordant h hD hD'

/-- Rasmussen's invariant is additive under connected sum. -/
theorem IsSphereConnectedSum.rasmussenInvariant_eq (h : IsSphereConnectedSum K₁ K₂ K) :
    rasmussenInvariant K = rasmussenInvariant K₁ + rasmussenInvariant K₂ := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨D₁, o₁, hD₁⟩ := Diagram.PD.exists_isDiagramOfSphere_link K₁
  obtain ⟨D₂, o₂, hD₂⟩ := Diagram.PD.exists_isDiagramOfSphere_link K₂
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD,
    rasmussenInvariant_eq_of_isDiagramOfSphere hD₁,
    rasmussenInvariant_eq_of_isDiagramOfSphere hD₂]
  exact KhovanovB.rasmussenS_of_isSphereConnectedSum h hD₁ hD₂ hD

/-- Rasmussen's invariant of the unknot is zero: the unknot is a connected sum of itself with
itself. -/
theorem rasmussenInvariant_toSphere_unknot : rasmussenInvariant unknot.toSphere = 0 := by
  have h : IsSphereConnectedSum unknot.toSphere unknot.toSphere unknot.toSphere :=
    ⟨unknot, unknot, unknot, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, isConnectedSum_unknot_right unknot⟩
  have h' := h.rasmussenInvariant_eq
  linarith

/-- Rasmussen's invariant of the torus knot `T(3, 2)`, the right-handed trefoil, is `2`. -/
theorem rasmussenInvariant_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    rasmussenInvariant (torusKnot 3 2 h) = 2 := by
  obtain ⟨P, o, hd, hpl, hc, hpos, hn, hO⟩ :=
    exists_isDiagramOfSphere_torusKnot_isPositive (p := 3) (q := 2) (by norm_num) (by norm_num)
      (by decide)
  have e := rasmussenInvariant_eq_of_isDiagramOfSphere hd
  rw [KhovanovB.rasmussenS_of_isPositive o hpl hc hpos, hn, hO] at e
  norm_num at e
  exact e

end Knot
