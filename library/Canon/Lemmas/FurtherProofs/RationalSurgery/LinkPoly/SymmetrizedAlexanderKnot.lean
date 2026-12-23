/-
The symmetrised Alexander polynomial of a knot diagram and the knot complement.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.ClosedBraid
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.ConwaySkein
import Canon.Lemmas.FurtherProofs.RationalSurgery.Homfly.DiagramInvariant
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.ConwayDescent
import Canon.LinkPoly.SymmetrizedAlexander

/-!
# The symmetrised Alexander polynomial of a knot diagram

The symmetrised Alexander polynomial of a diagram of a knot `K` of the 3-sphere, in the variable
`T = t ^ (1 / 2)`, is the normalised Alexander polynomial of the complement of `K` at `t = T ^ 2`.
Both are read off a braid of which the knot is a closure.

## Main results

* `Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement`: a knot of the 3-sphere
  has exactly one normalised Alexander polynomial.
* `LinkPoly.symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere`: the diagram computes it.
-/

open scoped Manifold
open LaurentPolynomial

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.Alexander

/-- A knot of the 3-sphere has exactly one normalised Alexander polynomial. -/
theorem existsUnique_isNormalizedAlexanderPolynomial_complement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ :=
  existsUnique_isAlexanderPolynomial_and_isConwayNormalized K

end FurtherProofs.RationalSurgery.Alexander

namespace FurtherProofs.RationalSurgery.LinkPoly

open _root_.LinkPoly
open FurtherProofs.RationalSurgery
open _root_.Diagram

/-- **The diagram of a knot computes the normalised Alexander polynomial of the knot.** -/
theorem symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    symmetrizedAlexander P o = AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) Δ := by
  obtain ⟨k, n, β, hK, hβ⟩ := Alexander.exists_isClosure_of_knot K
  obtain rfl : Δ = Burau.alexander β :=
    Alexander.IsConwayNormalized.eq_alexander_of_isClosure hΔ.2 hΔ.1 hK hβ
  obtain ⟨w, L, rfl, hL, hiso⟩ := hβ
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hdiag : (Braid.closureDiagram w).IsDiagramOfSphere (Braid.closureOrientation w) K :=
    ⟨L, hK.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm, hL.isDiagramOf⟩
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w k ⟨w, L, rfl, hL, hiso⟩
  have hev : Even (((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum
      (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) := by
    rw [Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred (Nat.succ_pos n)]
    exact ColoredJones.even_of_isCycleOn (Nat.succ_pos n) w hcyc
  have hconway : conway P o = conway (Braid.closureDiagram w) (Braid.closureOrientation w) :=
    Homfly.eq_of_isDiagramOfSphere isHomflyPT_conway (D := ⟨P, o⟩) (D' := ⟨_, _⟩) hP hdiag
      (Knot.Link.Equivalent.refl _)
  rw [symmetrizedAlexander, hconway,
    isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w,
    Burau.aeval_conwayPolynomial_of_even _ hev]

end FurtherProofs.RationalSurgery.LinkPoly
