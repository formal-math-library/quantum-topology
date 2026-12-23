import Canon.HigherCat.Truncation
import Canon.Other.Proofs.HigherCategory.Morita.Pointed

/-!
# Truncation in several directions of diagrams of multi-simplicial spaces

A diagram of `(k + m)`-uple simplicial spaces over finite pointed sets is truncated to `k`
directions value by value: at every finite pointed set the truncation is
`HigherCat.NUpleSimplicialSpace.truncation k m`.
-/

universe u

namespace Published3.Links.TruncateTo

open CategoryTheory Opposite HigherCat

/-- Both functors append `m` entries `[0]` to a multi-index. -/
theorem padZeros_eq_appendZeroFunctor (k m : ℕ) :
    Canon.MultiSimplex.padZeros k m = appendZeroFunctor k m := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.addCases with
  | left i =>
    rw [appendZeroFunctor_comp_eval_castAdd, Canon.MultiSimplex.padZeros, Functor.assoc,
      Canon.MultiSimplex.joinIndex_eval_castAdd]
    rfl
  | right i =>
    rw [appendZeroFunctor_comp_eval_natAdd, Canon.MultiSimplex.padZeros, Functor.assoc,
      Canon.MultiSimplex.joinIndex_eval_natAdd]
    rfl

/-- The truncation of a diagram is the diagram of the truncations of its values. -/
theorem truncateTo_levels {k m : ℕ} (A : Canon.GammaSpace.{u} (k + m)) :
    A.truncateTo.levels = A.levels ⋙ NUpleSimplicialSpace.truncation k m := by
  have h : A.truncateTo = (𝟭 Canon.SegalGamma).prod (appendZeroFunctor k m).op ⋙ A := by
    rw [← padZeros_eq_appendZeroFunctor]
    rfl
  rw [h]
  refine Functor.hext (fun m => rfl) fun a b f => heq_of_eq (NatTrans.ext (funext fun K => ?_))
  have e : ∀ L (g g' : (L : (Canon.MultiSimplex (k + m))ᵒᵖ) ⟶ L), g = g' →
      A.map ((f, g) : (a, L) ⟶ (b, L)) = A.map ((f, g') : (a, L) ⟶ (b, L)) := by
    rintro L g g' rfl
    rfl
  exact e _ _ _ ((appendZeroFunctor k m).op.map_id K)

end Published3.Links.TruncateTo
