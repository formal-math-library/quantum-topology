/-
Khovanov homologies of two links presented by a pair of codes that differ by turning a disc.
-/
import Canon.Lemmas.Khovanov.Mutation.DiscHomology
import Canon.Lemmas.Khovanov.Odd.LinkInvariance
import Canon.Lemmas.Khovanov.Odd.ModTwoComparison
import Canon.Lemmas.Khovanov.Odd.TypeAssignments
import Canon.Lemmas.Knot.PositiveDiagrams

/-!
# Links presented by codes that differ by turning a disc

If one diagram of each of two links of the sphere can be chosen so that they differ by the turn of
a disc and have equal crossing signs, then every diagram of the one and every diagram of the
other give the same odd Khovanov homology over every ring, and the same Khovanov homology over
every ring in which `2 = 0`.  A knot may here be given either direction, since the signs of the
crossings of a diagram with one component do not depend on it.

* `KhovanovOdd.nonempty_homologyEquiv_of_discMutation`: odd homology.
* `KhovanovOdd.nonempty_evenEquiv_of_discMutation`: homology where `2 = 0`.
* `KhovanovB.nonempty_linearEquiv_of_sign_eq`: the homology sees an orientation only through the signs.
* `KhovanovB.nonempty_linearEquiv_of_isDiagramOfSphere_knot`: knots in either direction.
-/

open scoped Manifold

universe u

namespace KhovanovB

open Diagram

/-- Khovanov homology sees the orientation of a code only through the signs of the crossings. -/
theorem nonempty_linearEquiv_of_sign_eq (R : Type u) [CommRing R] (D : PD) {o o' : D.Orientation}
    (h : ∀ c, D.sign o' c = D.sign o c) (i j : ℤ) :
    Nonempty (homology R D o' i j ≃ₗ[R] homology R D o i j) := by
  have key : ∀ f g : D.Crossing → ℤ, f = g → Nonempty
      (bracketHomology R D (i + (Finset.univ.filter fun c => f c = -1).card)
        (j - (Finset.univ.filter fun c => f c = 1).card +
          2 * (Finset.univ.filter fun c => f c = -1).card) ≃ₗ[R]
      bracketHomology R D (i + (Finset.univ.filter fun c => g c = -1).card)
        (j - (Finset.univ.filter fun c => g c = 1).card +
          2 * (Finset.univ.filter fun c => g c = -1).card)) := by
    rintro f _ rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact key _ _ (funext h)

/-- The Khovanov homology of a diagram of a knot does not depend on the direction given to it. -/
theorem nonempty_linearEquiv_of_isDiagramOfSphere_knot (R : Type u) [CommRing R]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) (o' : D.Orientation) (i j : ℤ) :
    Nonempty (homology R D o' i j ≃ₗ[R] homology R D o i j) :=
  nonempty_linearEquiv_of_sign_eq R D
    (fun c => D.sign_eq_of_numComponents_eq_one hD.numComponents_eq o' o c) i j

end KhovanovB

namespace KhovanovOdd

open Diagram OddKhovanov

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {P P' : PD} {oP : P.Orientation} {oP' : P'.Orientation}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- Links presented by two codes that differ by turning a disc, with equal signs, have isomorphic
odd Khovanov homology in every diagram, for all arrows and anticommuting signs. -/
theorem nonempty_homologyEquiv_of_discMutation (R : Type u) [CommRing R]
    (M : P.DiscMutation P') (hsign : ∀ c, P'.sign oP' (M.crossing c) = P.sign oP c)
    (hP : P.IsDiagramOfSphere oP L) (hP' : P'.IsDiagramOfSphere oP' L')
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L')
    {a : Arrows D} {a' : Arrows D'} {ε : OddKhovanov.Edge D → ℤˣ}
    {ε' : OddKhovanov.Edge D' → ℤˣ} (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε')
    (i j : ℤ) :
    Nonempty (OddKhovanov.homology R D o a ε i j ≃ₗ[R]
      OddKhovanov.homology R D' o' a' ε' i j) := by
  obtain ⟨εP, hεP⟩ := exists_isAnticommuting (default : Arrows P)
  obtain ⟨εP', hεP'⟩ := exists_isAnticommuting (default : Arrows P')
  obtain ⟨e₁⟩ := nonempty_homologyEquiv_of_isDiagramOfSphere R (Knot.Link.IsotopicB.refl L)
    hD hP hε hεP i j
  obtain ⟨e₂⟩ := M.nonempty_homologyEquiv R oP oP' hsign hεP hεP' i j
  obtain ⟨e₃⟩ := nonempty_homologyEquiv_of_isDiagramOfSphere R (Knot.Link.IsotopicB.refl L')
    hP' hD' hεP' hε' i j
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- Where `2 = 0`, links presented by two codes that differ by turning a disc, with equal signs,
have isomorphic Khovanov homology in every diagram. -/
theorem nonempty_evenEquiv_of_discMutation (R : Type u) [CommRing R] (h2 : (2 : R) = 0)
    (M : P.DiscMutation P') (hsign : ∀ c, P'.sign oP' (M.crossing c) = P.sign oP c)
    (hP : P.IsDiagramOfSphere oP L) (hP' : P'.IsDiagramOfSphere oP' L')
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ) :
    Nonempty (KhovanovB.homology R D o i j ≃ₗ[R] KhovanovB.homology R D' o' i j) := by
  obtain ⟨ε, hε⟩ := exists_isAnticommuting (default : Arrows D)
  obtain ⟨ε', hε'⟩ := exists_isAnticommuting (default : Arrows D')
  obtain ⟨e⟩ := nonempty_homology_linearEquiv_of_two_eq_zero h2 o default ε i j
  obtain ⟨e'⟩ := nonempty_homology_linearEquiv_of_two_eq_zero h2 o' default ε' i j
  obtain ⟨f⟩ := nonempty_homologyEquiv_of_discMutation R M hsign hP hP' hD hD' hε hε' i j
  exact ⟨e.symm.trans (f.trans e')⟩

end KhovanovOdd
