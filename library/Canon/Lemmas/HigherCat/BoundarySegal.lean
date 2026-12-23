import Canon.Lemmas.HigherCat.StrictSegalGlue
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The boundary of the tetrahedron and the Segal condition

In the boundary `∂Δ[3]` two composable edges are two sides of exactly one triangle, as in the
nerve of a category, but the edges `0 ⟶ 1 ⟶ 2 ⟶ 3` are the spine of no tetrahedron. So the
Segal condition for pairs of edges does not imply it for longer chains.

## Main results

* `HigherCat.existsUnique_glue_boundary_three`: pairs of edges.
* `HigherCat.not_isStrictSegal_boundary_three`: a chain of three edges.
-/

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace HigherCat

/-- Two composable edges of `∂Δ[3]` are the front and back faces of exactly one triangle. -/
theorem existsUnique_glue_boundary_three (y z : (∂Δ[3] : SSet.{u}) _⦋1⦌)
    (h : (∂Δ[3] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op y =
      (∂Δ[3] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z) :
    ∃! x : (∂Δ[3] : SSet.{u}) _⦋1 + 1⦌,
      (∂Δ[3] : SSet.{u}).map (subinterval 0 1 (by omega)).op x = y ∧
        (∂Δ[3] : SSet.{u}).map (subinterval 1 1 le_rfl).op x = z := by
  have hyz : y.1 1 = z.1 0 := congrArg (fun w : (∂Δ[3] : SSet.{u}) _⦋0⦌ => w.1 0) h
  have hy : y.1 0 ≤ y.1 1 := (SSet.stdSimplex.asOrderHom y.1).monotone (by decide)
  have hz : z.1 0 ≤ z.1 1 := (SSet.stdSimplex.asOrderHom z.1).monotone (by decide)
  let x : (Δ[3] : SSet.{u}) _⦋1 + 1⦌ := SSet.stdSimplex.objMk
    ⟨![y.1 0, y.1 1, z.1 1], Fin.monotone_iff_le_succ.2 fun i => by
      fin_cases i
      · exact hy
      · exact hyz.le.trans hz⟩
  refine ⟨⟨x, (SSet.boundary_obj_eq_univ 2 3).ge trivial⟩,
    ⟨Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_),
      Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)⟩, ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i
    · exact hyz
    · rfl
  · rintro x' ⟨rfl, rfl⟩
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i <;> rfl

/-- The boundary `∂Δ[3]` is not strict Segal: its triangle `0, 1, 2` and its edge `2 ⟶ 3` are not
the front and back faces of any of its `3`-simplices. -/
theorem not_isStrictSegal_boundary_three : ¬ (∂Δ[3] : SSet.{u}).IsStrictSegal := by
  intro h
  let y : (∂Δ[3] : SSet.{u}) _⦋2⦌ := ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 3),
    (SSet.boundary_obj_eq_univ 2 3).ge trivial⟩
  let z : (∂Δ[3] : SSet.{u}) _⦋1⦌ := ⟨SSet.stdSimplex.objEquiv.symm (subinterval 2 1 (by omega)),
    (SSet.boundary_obj_eq_univ 1 3).ge trivial⟩
  have hyz : (∂Δ[3] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op y =
      (∂Δ[3] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ :=
    existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal _) 2 1 y z hyz
  refine x.2 fun j => ?_
  have h₁ := fun j => congrArg (fun w : (∂Δ[3] : SSet.{u}) _⦋2⦌ => w.1 j) hx₁
  have h₂ := fun j => congrArg (fun w : (∂Δ[3] : SSet.{u}) _⦋1⦌ => w.1 j) hx₂
  fin_cases j
  · exact ⟨0, h₁ 0⟩
  · exact ⟨1, h₁ 1⟩
  · exact ⟨2, h₁ 2⟩
  · exact ⟨3, h₂ 1⟩

end HigherCat
