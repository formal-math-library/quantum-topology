/-
Monicity of the Alexander polynomial does not depend on the Seifert matrix of a link.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Coefficients
import Canon.Lemmas.Knot.CrowellMurasugi.FibredMonic

/-!
# Monicity for all Seifert matrices of a link

For two Seifert matrices of one link with a diagram the polynomials `det (V - t Vᵀ)` differ by a
power of `t`, by the bridge with the symmetrised Alexander polynomial.  So one of them is monic
when the other is, and the Alexander polynomial of a fibred link with a diagram is monic for
every Seifert matrix.

## Main results

* `Knot.IsSeifertMatrix.isMonic_seifertAlexander`: monicity passes between Seifert matrices.
* `Knot.IsSeifertMatrix.isMonic_seifertAlexander_of_isFibred`: every Seifert matrix of a fibred
  link is monic.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Diagram

namespace LaurentPolynomial

/-- A nonzero Laurent polynomial moved by a power of the variable keeps its monicity. -/
theorem isMonic_of_coeff_shift {f g : ℤ[T;T⁻¹]} {q : ℤ} (h : ∀ m, f.coeff m = g.coeff (m - q))
    (hg : IsMonic g) : IsMonic f := by
  obtain ⟨N, hN, hu⟩ := hg
  refine ⟨N + q, le_antisymm (Finset.max_le fun m hm => ?_)
    (Finset.le_max (Finsupp.mem_support_iff.2 ?_)), ?_⟩
  · rw [Finsupp.mem_support_iff, h] at hm
    have h1 : ((m - q : ℤ) : WithBot ℤ) ≤ N :=
      hN ▸ Finset.le_max (Finsupp.mem_support_iff.2 hm)
    have h2 := WithBot.coe_le_coe.1 h1
    exact WithBot.coe_le_coe.2 (by omega)
  · rw [h, add_sub_cancel_right]
    exact hu.ne_zero
  · rwa [h, add_sub_cancel_right]

end LaurentPolynomial

namespace Knot.IsSeifertMatrix

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- If one Seifert matrix of a link with a diagram has a monic Alexander polynomial then so has
every other. -/
theorem isMonic_seifertAlexander (hn : 0 < n) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o L) {r s : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    {W : Matrix (Fin s) (Fin s) ℤ} (hV : IsSeifertMatrix L V) (hW : IsSeifertMatrix L W)
    (hne : V.seifertAlexander ≠ 0) (hmon : IsMonic V.seifertAlexander) :
    W.seifertAlexander ≠ 0 ∧ IsMonic W.seifertAlexander := by
  have heq : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) W.seifertAlexander =
      T ((s : ℤ) - r) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) V.seifertAlexander := by
    rw [hV.mapDomain_seifertAlexander hn hD, hW.mapDomain_seifertAlexander hn hD, ← mul_assoc,
      ← T_add, sub_add_cancel]
  obtain ⟨a, ha⟩ : ∃ a, V.seifertAlexander.coeff a ≠ 0 := by
    by_contra! hcon
    exact hne (AddMonoidAlgebra.ext (Finsupp.ext hcon))
  obtain ⟨q, hq⟩ := CrowellMurasugi.exists_shift_of_double_eq ha heq
  refine ⟨fun h => ha ?_, isMonic_of_coeff_shift hq hmon⟩
  have := hq (a + q)
  rw [add_sub_cancel_right, h] at this
  exact this.symm

/-- Every Seifert matrix of a fibred link with a diagram has a monic Alexander polynomial. -/
theorem isMonic_seifertAlexander_of_isFibred (hn : 0 < n) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o L) (h : L.toSphere.IsFibred) {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSeifertMatrix L V) : V.seifertAlexander ≠ 0 ∧ IsMonic V.seifertAlexander := by
  obtain ⟨_, S, hS, h1, h2⟩ := exists_isSeifertMatrix_isMonic_of_isFibred hn h
  exact hS.isMonic_seifertAlexander hn hD hV h1 h2

end Knot.IsSeifertMatrix
