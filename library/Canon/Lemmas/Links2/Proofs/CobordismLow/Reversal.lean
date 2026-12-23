import Canon.CobordismLow.Structured.Proofs.One.ColourPairing

/-!
# Reversal in dimension one and the action of the orthogonal group on framed bordisms

The proof in dimension one uses continuous framed bordisms, with families over topological
simplices, and lets an orthogonal `1 × 1` matrix change all framings by itself. The orthogonal
group acts on the framed bordisms of the library, with families over extended simplices, through
its simplicial group. Restriction of families to topological simplices is a weak equivalence, and
it carries the second action to the first.

## Main results

* `Published2.Links.CobordismLow.toContBord_rotate`: the rotation by a constant simplex becomes
  the change of the framings by its matrix.
* `Published2.Links.CobordismLow.toContBord_mod`: the action of any simplex becomes the reversal
  by its value at any parameter.
* `Published2.Links.CobordismLow.isWeakEquivalence_and_isModHom`: the restriction is an equivariant
  weak equivalence at every index.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat HigherBord CobordismLow.DimensionOne

namespace Published2.Links.CobordismLow

variable (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ)

/-- Rotating framed bordisms by the constant simplex at a matrix and restricting to topological
simplices is restricting and then changing the framings by the matrix. -/
theorem toContBord_rotate (g : Matrix.orthogonalGroup (Fin 1) ℝ) (c : SimplexCategoryᵒᵖ)
    (p : (((PBordFrGamma 1 1).obj m).obj K).obj c) :
    (toContBord.app (m, K)).app c
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex c.unop.len) g) p) =
      ((reverseBy g).app (m, K)).app c ((toContBord.app (m, K)).app c p) :=
  _root_.CobordismLow.toOfDim_rotate (a := c.unop) _ p

/-- A simplex of the orthogonal group acting on framed bordisms becomes, after restriction to
topological simplices, the reversal by its value at any parameter. -/
theorem toContBord_mod (c : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin 1) ℝ)) (s : ExtSimplex c.unop.len)
    (p : (((PBordFrGamma 1 1).obj m).obj K).obj c) :
    (toContBord.app (m, K)).app c ((((PBordFrGamma.mod 1 1).obj m).obj K).mod.smul.app c (γ, p)) =
      ((reversal (γ s)).hom.app (m, K)).app c ((toContBord.app (m, K)).app c p) := by
  have h : γ = ContinuousMap.const (ExtSimplex c.unop.len) (γ s) :=
    ContinuousMap.ext fun t => (apply_eq_signOf (c := c) γ t).trans (apply_eq_signOf γ s).symm
  change (toContBord.app (m, K)).app c (StableStrTuple.rotate γ p) = _
  rw [h]
  exact toContBord_rotate m K _ c p

attribute [local instance] contModObj

/-- At every index, restriction to topological simplices is a weak equivalence, and it is
equivariant from the action of the simplicial group of the orthogonal group to reversal. -/
theorem isWeakEquivalence_and_isModHom :
    IsWeakEquivalence (toContBord.app (m, K)) ∧
      letI := (((PBordFrGamma.mod 1 1).obj m).obj K).mod
      IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (M := ((PBordFrGamma 1 1).obj m).obj K) (N := contBord.obj (m, K))
        (toContBord.app (m, K)) :=
  ⟨isWeakEquivalence_toContBord_app (m, K), isModHom_toContBord_app (m, K)⟩

end Published2.Links.CobordismLow
