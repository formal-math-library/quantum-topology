import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveGroupoid

/-!
# Constant cocones in the nerve of a category

In the nerve of a category, the constant cocone at an object, on the constant diagram indexed
by a simplicial set with a vertex from which every vertex receives an edge, is a colimit
cocone: the colimit of a constant diagram of connected shape is its value.

* `InfinityCat.isColimitCocone_const_nerve`: the statement.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- In the nerve of a category, the constant cocone at a vertex `x`, on the constant diagram
indexed by a simplicial set `K` with a vertex `k₀` from which every vertex of `K` receives an
edge, is a colimit cocone. -/
theorem isColimitCocone_const_nerve {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}
    (x : (nerve D) _⦋0⦌) (k₀ : K _⦋0⦌) (hk : ∀ k : K _⦋0⦌, Nonempty (Edge k₀ k)) :
    IsColimitCocone (const x : K ⊗ Δ[1] ⟶ nerve D) x := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact isColimitCocone_nerve_of_isIso_legs.{v, u} (K := K) (p := const (nerveEquiv.symm a))
    (const (nerveEquiv.symm a)) (comp_const _ _) (a := a) (comp_const _ _) (α := fun _ => 𝟙 a)
    (fun k => const_app_one_eq_mk₁_id a _) (fun _ => IsIso.id a) k₀ hk

end InfinityCat
