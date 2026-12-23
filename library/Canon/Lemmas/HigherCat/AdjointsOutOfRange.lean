import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjoints outside the range of dimensions

An n-uple simplicial space with `N` indices admits adjoints for `j`-morphisms for an empty
reason when `j = 0` or `j > N`: the bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms
is then constant in its first direction, so that each of its 1-morphisms is an identity, which
is adjoint to itself.

## Main statements

* `HigherCat.AdmitsAdjoints.of_eq_zero_or_lt`: adjoints for `j`-morphisms when `j = 0` or
  `N < j`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ}

/-- For `j = 0` and for `j > N` the index functor of `j`-morphisms does not use the first
simplex of a pair: it sends a map of pairs that is an identity on the second simplex to an
identity. -/
theorem cellIndexFunctor_map_prod_id {j : ℕ} (hj : j = 0 ∨ N < j) {a : SimplexCategory}
    (φ : a ⟶ a) (b : SimplexCategory) :
    (cellIndexFunctor j N).map ((φ, 𝟙 b) : (a, b) ⟶ (a, b)) = 𝟙 _ := by
  have key : ∀ F : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
      ((∃ c, F = (Functor.const _).obj c) ∨ F = CategoryTheory.Prod.snd _ _) →
        F.map ((φ, 𝟙 b) : (a, b) ⟶ (a, b)) = 𝟙 _ := by
    rintro F (⟨c, rfl⟩ | rfl) <;> rfl
  funext i
  have hi : ¬ ((i : ℕ) + 1 = j) := by
    have := i.isLt
    omega
  refine key _ ?_
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨_, rfl⟩

/-- For `j = 0` and for `j > N` every n-uple simplicial space with `N` indices admits adjoints
for `j`-morphisms: each 1-morphism of its bisimplicial space of `j`-morphisms is the identity of
an object, which is adjoint to itself. -/
theorem AdmitsAdjoints.of_eq_zero_or_lt {j : ℕ} (X : NUpleSimplicialSpace.{u} N)
    (hj : j = 0 ∨ N < j) : AdmitsAdjoints j X := by
  intro f
  have hf : degenerateSimplex (X.cells j) 1
      ((((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f) =
        f := by
    have h := cellIndexFunctor_map_prod_id hj
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ⦋0⦌
    have h' : ((X.cells j).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) = 𝟙 _ := by
      exact (congrArg (fun t => X.map t.op) h).trans (X.map_id _)
    have h'' := congrArg (fun t => t.app (op ⦋0⦌) f) h'
    simp only [op_comp, Functor.map_comp] at h''
    exact h''
  have h : AdmitsAdjoints.IsAdjointPair (X.cells j)
      (degenerateSimplex (X.cells j) 1
        ((((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f))
      (degenerateSimplex (X.cells j) 1
        ((((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f)) :=
    exists_simplex_edges_degenerateSimplex (X.cells j) _ (unitCounitCell_degenerateSimplex _)
      1 2 2 3
  rw [hf] at h
  exact ⟨⟨f, h⟩, ⟨f, h⟩⟩

end HigherCat
