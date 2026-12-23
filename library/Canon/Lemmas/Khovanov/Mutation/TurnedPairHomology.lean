/-
Khovanov homologies of two links that differ by a half turn in the unit cylinder.
-/
import Canon.Lemmas.Khovanov.Mutation.GeneralPositionCurl
import Canon.Lemmas.Khovanov.Mutation.Invariance
import Canon.Lemmas.Khovanov.Mutation.TurnedPairCodes

/-!
# Turned pairs and Khovanov homology

A turned pair of links of space is isotopic to one in general position, whose two projections
give codes that differ by turning a disc.  So every diagram of the one and every diagram of the
other, taken in the sphere, have the same odd Khovanov homology, and the same Khovanov homology
where `2 = 0`.

* `Knot.TurnedPair.exists_codes`: codes of the two links, related by turning a disc.
* `Knot.TurnedPair.nonempty_oddHomologyEquiv`: odd homology over any ring.
* `Knot.TurnedPair.nonempty_evenHomologyEquiv`: homology where `2 = 0`.
-/

open scoped Manifold

universe u

namespace Knot.TurnedPair

open Diagram OddKhovanov

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- Links of the sphere isotopic to a turned pair have diagrams that differ by turning a disc,
with equal signs. -/
theorem exists_codes (h : TurnedPair L L') (hK : K.IsotopicB L.toSphere)
    (hK' : K'.IsotopicB L'.toSphere) :
    ∃ (P : PD) (oP : P.Orientation) (P' : PD) (oP' : P'.Orientation) (M : P.DiscMutation P'),
      P.IsDiagramOfSphere oP K ∧ P'.IsDiagramOfSphere oP' K' ∧
      ∀ c, P'.sign oP' (M.crossing c) = P.sign oP c := by
  obtain ⟨L₁, L₁', Q, E, -, -, hL, hL', hE, -, hcross⟩ := h.exists_generic
  obtain ⟨P, oP, P', oP', M, hP, hP', hs⟩ := Q.exists_discMutation hE hcross
  exact ⟨P, oP, P', oP', M, ⟨L₁, hK.trans hL.toSphere, hP⟩, ⟨L₁', hK'.trans hL'.toSphere, hP'⟩,
    hs⟩

/-- Links of the sphere isotopic to a turned pair have isomorphic odd Khovanov homology. -/
theorem nonempty_oddHomologyEquiv (h : TurnedPair L L') (hK : K.IsotopicB L.toSphere)
    (hK' : K'.IsotopicB L'.toSphere) (R : Type u) [CommRing R]
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K')
    {a : Arrows D} {a' : Arrows D'} {ε : OddKhovanov.Edge D → ℤˣ}
    {ε' : OddKhovanov.Edge D' → ℤˣ} (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε')
    (i j : ℤ) :
    Nonempty (OddKhovanov.homology R D o a ε i j ≃ₗ[R]
      OddKhovanov.homology R D' o' a' ε' i j) := by
  obtain ⟨P, oP, P', oP', M, hP, hP', hs⟩ := h.exists_codes hK hK'
  exact KhovanovOdd.nonempty_homologyEquiv_of_discMutation R M hs hP hP' hD hD' hε hε' i j

/-- Links of the sphere isotopic to a turned pair have isomorphic Khovanov homology over rings
in which `2 = 0`. -/
theorem nonempty_evenHomologyEquiv (h : TurnedPair L L') (hK : K.IsotopicB L.toSphere)
    (hK' : K'.IsotopicB L'.toSphere) (R : Type u) [CommRing R] (h2 : (2 : R) = 0)
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') (i j : ℤ) :
    Nonempty (KhovanovB.homology R D o i j ≃ₗ[R] KhovanovB.homology R D' o' i j) := by
  obtain ⟨P, oP, P', oP', M, hP, hP', hs⟩ := h.exists_codes hK hK'
  exact KhovanovOdd.nonempty_evenEquiv_of_discMutation R h2 M hs hP hP' hD hD' i j

end Knot.TurnedPair
