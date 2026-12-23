import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Discrete diagrams in simplicial sets

A family of vertices of a simplicial set `C` indexed by a type `S` is a map to `C` from the
discrete simplicial set on `S`, whose nondegenerate simplices are its vertices, the elements of
`S`.  An edge of the nerve of a preorder runs from a smaller element to a larger one.

## Main results

* `InfinityCat.DiscreteDiagram.hom`: the map from the discrete simplicial set on `S` with given
  values on the vertices.
* `InfinityCat.DiscreteDiagram.mk_N_le`: the discrete simplicial set on `S` has at most as
  many nondegenerate simplices as `S` has elements.
* `InfinityCat.DiscreteDiagram.le_of_nerve_edge`: the source of an edge of the nerve of a
  preorder is at most its target.
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace InfinityCat.DiscreteDiagram

/-- The discrete simplicial set on a type `S`: its simplices of every dimension are the elements
of `S`, and every face and degeneracy map is the identity. -/
abbrev sset (S : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj S

variable {S : Type u} {C : SSet.{u}}

/-- The map from the discrete simplicial set on `S` to `C` that sends the vertex `s` to the
vertex `x s`. -/
def hom (x : S → C _⦋0⦌) : sset S ⟶ C where
  app n := ↾fun s => C.map (n.unop.const ⦋0⦌ 0).op (x s)
  naturality m n f := by
    ext s
    change C.map (n.unop.const ⦋0⦌ 0).op (x s) = C.map f (C.map (m.unop.const ⦋0⦌ 0).op (x s))
    rw [← Functor.map_comp_apply]
    rfl

/-- The map `hom x` sends the vertex `s` of the discrete simplicial set to the vertex `x s`. -/
theorem hom_app_zero (x : S → C _⦋0⦌) (s : S) : (hom x).app (op ⦋0⦌) s = x s := by
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (x s) = x s
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- The vertices of the discrete simplicial set on `S` are all its nondegenerate simplices. -/
theorem exists_surjective_N (S : Type u) : ∃ f : S → (sset S).N, Function.Surjective f := by
  refine ⟨fun s => SSet.N.mk (n := 0) (X := sset S) s (by rw [SSet.nondegenerate_zero]; trivial),
    fun t => ?_⟩
  obtain ⟨n, y, rfl⟩ := t.mk_surjective
  rcases n with _ | n
  · exact ⟨y.1, rfl⟩
  · exact absurd (show y.1 ∈ (sset S).degenerate (n + 1) from
      SSet.σ_mem_degenerate (X := sset S) 0 (show (sset S) _⦋n⦌ from y.1)) y.2

/-- The discrete simplicial set on `S` has at most as many nondegenerate simplices as `S` has
elements. -/
theorem mk_N_le (S : Type u) : Cardinal.mk (sset S).N ≤ Cardinal.mk S := by
  obtain ⟨f, hf⟩ := exists_surjective_N S
  exact Cardinal.mk_le_of_surjective hf

/-- If `S` has cardinality less than `κ`, then so has the set of nondegenerate simplices of the
discrete simplicial set on `S`. -/
theorem hasCardinalLT_N {κ : Cardinal.{w}} (h : HasCardinalLT S κ) :
    HasCardinalLT (sset S).N κ := by
  obtain ⟨f, hf⟩ := exists_surjective_N S
  exact h.of_surjective f hf

/-- A simplicial set has at most as many vertices as nondegenerate simplices. -/
theorem hasCardinalLT_vertices {K : SSet.{u}} {κ : Cardinal.{w}} (h : HasCardinalLT K.N κ) :
    HasCardinalLT (K _⦋0⦌) κ :=
  h.of_injective (fun v => SSet.N.mk v (by rw [SSet.nondegenerate_zero]; trivial))
    fun v v' e => (SSet.S.ext_iff v v').1 (congrArg SSet.N.toS e)

/-- The source of an edge of the nerve of a preorder is at most its target. -/
theorem le_of_nerve_edge {P : Type u} [Preorder P] (e : (nerve P) _⦋1⦌) :
    ((nerve P).δ 1 e).obj 0 ≤ ((nerve P).δ 0 e).obj 0 :=
  leOfHom (e.map (homOfLE (Fin.zero_le 1)))

/-- The face of an edge opposite its vertex `0` is its vertex `1`. -/
theorem δ_zero_eq_map_const (e : C _⦋1⦌) :
    C.δ 0 e = C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op e := by
  refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => C.map φ.op e)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
  fin_cases a
  rfl

end InfinityCat.DiscreteDiagram
