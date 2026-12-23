/-
A link with two components that is not fibred.
-/
import Canon.Knot.FibredLink
import Canon.Knot.Sphere
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Knot.CrowellMurasugi.MonicTransfer
import Canon.Lemmas.Knot.TorusLinkGenus
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.LinkPoly.SymmetrizedAlexander

/-!
# A torus link that is not fibred

The code of `σ₁ ^ 4`, directed so that its four crossings are negative, has Conway polynomial
`-2 z`.  So every Seifert matrix of a link with this diagram has a polynomial with even
coefficients, and the link is not fibred.
-/

open scoped Manifold LaurentPolynomial
open Braid LaurentPolynomial

noncomputable section

namespace Knot.TorusLink

/-- The directions of the code of `σ₁ ^ 4` with one strand running back. -/
def turnedOrientation : (closureDiagram word).Orientation :=
  ⟨fun d => (decide (d.2 = 1 ∨ d.2 = 2)).xor
    (decide (d.1.val % 2 = 0) == decide (d.2 = 1 ∨ d.2 = 3)),
    by decide +kernel, by decide +kernel, fun _ => false⟩

/-- The symmetrised Alexander polynomial of the turned code is twice a polynomial. -/
theorem two_dvd_symmetrizedAlexander :
    (2 : ℤ[T;T⁻¹]) ∣ LinkPoly.symmetrizedAlexander (closureDiagram word) turnedOrientation := by
  rw [LinkPoly.symmetrizedAlexander, LinkPoly.conway, map_sum]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Polynomial.aeval_monomial]
  refine Dvd.dvd.mul_right ?_ _
  have h : ∀ k < (closureDiagram word).numCrossings + 1,
      (2 : ℤ) ∣ LinkPoly.conway.coeff (closureDiagram word) turnedOrientation k := by
    decide +kernel
  obtain ⟨c, hc⟩ := h k (Nat.lt_succ_of_le (Finset.mem_Iic.1 hk))
  exact ⟨algebraMap ℤ _ c, by rw [hc, map_mul, map_ofNat]⟩

/-- A link with two components in `ℝ³` whose image in the 3-sphere is not fibred. -/
theorem exists_two_components_not_isFibred :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, ¬ K.toSphere.IsFibred := by
  have hD : (closureDiagram word).IsDiagramOf (closureOrientation word) parallel :=
    IsClosedBraid.isDiagramOf ⟨id, ClosedBraid.isClosedBraidFrom_closedBraid word id
      existsUnique_sameCycle⟩
  obtain ⟨ε, hε⟩ := hD.exists_reorient turnedOrientation
  refine ⟨parallel.reorient ε, fun h => ?_⟩
  obtain ⟨r, S, hS, -, N, -, hu⟩ := exists_isSeifertMatrix_isMonic_of_isFibred Nat.two_pos h
  obtain ⟨q, hq⟩ := two_dvd_symmetrizedAlexander
  have hc := CrowellMurasugi.coeff_double S.seifertAlexander N
  rw [hS.mapDomain_seifertAlexander Nat.two_pos hε, hq, mul_left_comm, two_mul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hc
  rw [← hc, Int.isUnit_iff] at hu
  omega

end Knot.TorusLink
