/-
The two isomorphisms from the Hecke algebra to the quotient of the algebra of braids agree.
-/
import Canon.Lemmas.Hecke.BraidQuotientSemisimple
import Canon.Published.Hecke.BraidQuotientEquiv

/-!
# The Hecke algebra as a quotient of the algebra of braids

For a nonzero complex number `A`, `Hecke.BraidQuotient.kauffmanEquiv A hA n` is an isomorphism from
the Hecke algebra with the quadratic relation `T ^ 2 = (A - A⁻³) T + A⁻²` to the algebra of braids
on `n` strands modulo the relation `A σ i - A⁻¹ (σ i)⁻¹ = A ^ 2 - A⁻²`. It is the isomorphism
`Published.Hecke.braidQuotientEquiv` for these parameters: `kauffmanEquiv_eq`.
-/

namespace Published.Links.BraidQuotient

/-- `Hecke.BraidQuotient.kauffmanEquiv` is the isomorphism `Published.Hecke.braidQuotientEquiv` for
the parameters `t = A`, `x = A ^ 2 - A⁻²`, `a = A - A⁻³` and `b = A⁻²`. -/
theorem kauffmanEquiv_eq (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    Hecke.BraidQuotient.kauffmanEquiv A hA n = Published.Hecke.braidQuotientEquiv (t := A)
      (x := A ^ 2 - A⁻¹ ^ 2) (by field_simp) (by field_simp) n := by
  have h : ∀ i, Published.Hecke.toBraidQuotient (t := A) (x := A ^ 2 - A⁻¹ ^ 2) (a := A - A⁻¹ ^ 3)
      (b := A⁻¹ ^ 2) (by field_simp) (by field_simp) n (HeckeAlgebraB.T _ _ i) =
        Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i) := fun i => by
    rw [Published.Hecke.toBraidQuotient, HeckeAlgebraB.lift_T]
  exact AlgEquiv.coe_toAlgHom_injective (HeckeAlgebraB.algHom_ext _ _ fun i =>
    (Homfly.SkeinAlgebra.heckeEquiv_T A _ hA 1 one_ne_zero _ _ _ _ i).trans
      ((one_smul ℂ _).trans (h i).symm))

end Published.Links.BraidQuotient
