import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteSegal
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# The boundary of the triangle

The boundary `∂Δ[2]` of the standard 2-simplex has the vertices and the edges of the
2-simplex but no triangle on them. So it is not strict Segal
(`not_isStrictSegal_boundary_two`), and its simplicial space with discrete levels is not a
Segal space (`not_isSegalSpace_boundary_two_comp_discrete`), although its inclusion into the
2-simplex is bijective on vertices and on edges (`bijective_boundary_ι_app`), hence on the
edges between any two vertices (`bijective_edge_map_of_bijective`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The boundary of the 2-simplex is not strict Segal: its edges `0 ⟶ 1` and `1 ⟶ 2` are not
the front and back faces of any of its `2`-simplices. -/
theorem not_isStrictSegal_boundary_two : ¬ (∂Δ[2] : SSet.{u}).IsStrictSegal := by
  intro h
  let y : (∂Δ[2] : SSet.{u}) _⦋1⦌ :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2),
      (SSet.boundary_obj_eq_univ 1 2).symm ▸ Set.mem_univ _⟩
  let z : (∂Δ[2] : SSet.{u}) _⦋1⦌ :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0),
      (SSet.boundary_obj_eq_univ 1 2).symm ▸ Set.mem_univ _⟩
  have hyz : (∂Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op y =
      (∂Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ :=
    existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal _) 1 1 y z hyz
  have e : x.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
    apply SSet.stdSimplex.ext
    intro i
    have h₁ := fun j => congrArg (fun w : (∂Δ[2] : SSet.{u}) _⦋1⦌ => w.1 j) hx₁
    have h₂ := fun j => congrArg (fun w : (∂Δ[2] : SSet.{u}) _⦋1⦌ => w.1 j) hx₂
    fin_cases i
    · exact h₁ 0
    · exact h₁ 1
    · exact h₂ 1
  exact x.2 (e ▸ fun i => ⟨i, rfl⟩)

/-- The simplicial space with discrete levels of the boundary of the 2-simplex is not a Segal
space. -/
theorem not_isSegalSpace_boundary_two_comp_discrete :
    ¬ IsSegalSpace ((∂Δ[2] : SSet.{u}) ⋙ discrete) := fun h =>
  not_isStrictSegal_boundary_two
    ((forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 h.2)

/-- The inclusion of the boundary of the `n`-simplex is bijective on the simplices of dimension
less than `n`. -/
theorem bijective_boundary_ι_app (m n : ℕ) (h : m < n) :
    Function.Bijective ((SSet.boundary.{u} n).ι.app (op ⦋m⦌)) :=
  ⟨fun _ _ h' => Subtype.ext h', fun s =>
    ⟨⟨s, (SSet.boundary_obj_eq_univ m n h).symm ▸ Set.mem_univ _⟩, rfl⟩⟩

/-- A map of simplicial sets that is injective on vertices and bijective on edges is bijective
on the sets of edges between any two vertices. -/
theorem bijective_edge_map_of_bijective {N M : SSet.{u}} (φ : N ⟶ M)
    (h₀ : Function.Injective (φ.app (op ⦋0⦌))) (h₁ : Function.Bijective (φ.app (op ⦋1⦌)))
    (x x' : N _⦋0⦌) : Function.Bijective (fun e : N.Edge x x' => e.map φ) := by
  constructor
  · intro e e' he
    exact SSet.Edge.ext (h₁.1 (congrArg SSet.Edge.edge he))
  · intro e'
    obtain ⟨s, hs⟩ := h₁.2 e'.edge
    refine ⟨SSet.Edge.mk s (h₀ ?_) (h₀ ?_), SSet.Edge.ext hs⟩
    · exact (NatTrans.naturality_apply φ (SimplexCategory.δ 1).op s).trans
        ((congrArg (M.δ 1) hs).trans e'.src_eq)
    · exact (NatTrans.naturality_apply φ (SimplexCategory.δ 0).op s).trans
        ((congrArg (M.δ 0) hs).trans e'.tgt_eq)

end HigherCat
