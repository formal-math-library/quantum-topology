/-
The grid complex on its monomial basis and the official grid complex modulo two.
-/
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.LegacyComplex
import Canon.Lemmas.Grid.VariableHomotopy
import Canon.Lemmas.GridConcordance.Kunneth.BlockCone

/-!
# The grid complex modulo two on its monomial basis

`Grid.Gens n` is the vector space over the field with two elements with the basis of all `U^a x`,
for a grid state `x` and an exponent vector `a`.  The official `Grid.GridModule G` is the free
module on the grid states over the polynomial ring in the variables `U_i`.  The two are isomorphic,
the isomorphism is linear over the polynomial ring, and it carries the count
`GridConcordance.gensDiff G` of all empty rectangles to the official differential
`Grid.gridBoundary G`.

## Main statements

* `Published2.Links.GridComplex.gensEquiv`, `Published2.Links.GridComplex.gensEquiv_single`,
  `Published2.Links.GridComplex.gensEquiv_mulVar`: the isomorphism.
* `Published2.Links.GridComplex.gensEquiv_gensDiff`: it commutes with the differentials.
-/

namespace Published2.Links.GridComplex

variable {n : ℕ}

/-- A grid diagram is given by the rows of its decorations, in both forms. -/
@[simps]
def diagramEquiv : Grid.Diagram n ≃ GridDiagram n where
  toFun G := ⟨G.O, G.X, G.O_ne_X⟩
  invFun G := ⟨G.O, G.X, G.ne⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The chains on the monomial basis are the official chains**: the basis vector of the pair
`(x, a)` goes to `U^a x`. -/
noncomputable def gensEquiv (G : GridDiagram n) :
    Grid.Gens n ≃ₗ[ZMod 2] Grid.GridModule G :=
  Grid.monomialEquiv n (ZMod 2)

/-- The isomorphism on the monomial basis. -/
theorem gensEquiv_single (G : GridDiagram n) (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    gensEquiv G (Finsupp.single (x, a) 1) =
      Finsupp.single x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1) :=
  Grid.monomialEquiv_single n (ZMod 2) x a 1

/-- The isomorphism is linear over the polynomial ring: it commutes with the variables. -/
theorem gensEquiv_mulVar (G : GridDiagram n) (i : Fin n) (z : Grid.Gens n) :
    gensEquiv G (MonomialGenerators.mulVar (ZMod 2) (Equiv.Perm (Fin n)) i z) =
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • gensEquiv G z :=
  Grid.Diagram.monomialEquiv_mulVar ..

/-- **The count of all empty rectangles is the official differential.** -/
theorem gensEquiv_gensDiff (G : Grid.Diagram n) (z : Grid.Gens n) :
    gensEquiv (diagramEquiv G) (GridConcordance.gensDiff G z) =
      Grid.gridBoundary (diagramEquiv G) (gensEquiv (diagramEquiv G) z) := by
  rw [Grid.Legacy.gridBoundary_eq_differential _ fun _ => 1]
  exact Grid.Diagram.monomialEquiv_rectOp ..

end Published2.Links.GridComplex
