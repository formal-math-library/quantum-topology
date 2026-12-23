/-
The action on the homotopy fibre over a fixed vertex.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedVertexFibre
import Canon.Published2.SimplicialAction.HomotopyFibre

/-!
# The action on the homotopy fibre over a fixed vertex

The proofs let a simplicial group act on the homotopy fibre of an equivariant map over a vertex that
is fixed together with its degenerate simplices. This is the official action
`Published2.SimplicialAction.homotopyFibreAction`.

## Main statement

* `Published2.Links.SimplicialAction.fixedVertexFibreModObj_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Published2.HomotopyFixedPoints
  Published2.SimplicialAction FusionFieldTheory

namespace Published2.Links.SimplicialAction

variable {G Y R : SSet.{u}} [GrpObj G] [ModObj G R] {r : R _⦋0⦌}

/-- A vertex is fixed when every simplex of the group fixes the degenerate simplex at the vertex. -/
theorem mem_fixedPoints_iff : r ∈ (fixedPoints G R).obj (op ⦋0⦌) ↔
    ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r) = R.map (c.unop.const ⦋0⦌ 0).op r := by
  refine ⟨fun h c g => h c _ g, fun h c b g => ?_⟩
  obtain rfl : b = (c.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact h c g

/-- **The action on the homotopy fibre**: over a fixed vertex, the action of the proofs on the
homotopy fibre of an equivariant map is the official one. -/
theorem fixedVertexFibreModObj_eq [ModObj G Y] (f : Y ⟶ R) [IsModHom G f]
    (hr : r ∈ (fixedPoints G R).obj (op ⦋0⦌)) :
    fixedVertexFibreModObj f r (mem_fixedPoints_iff.1 hr) = homotopyFibreAction f hr := by
  refine ModObj.ext _ _ (hoPullback.hom_ext ?_ (by ext) ?_)
  · exact (isModHom_fixedVertexFibre_fst f r (mem_fixedPoints_iff.1 hr)).smul_hom.trans
      (hoPullback.mk_fst _ _ _ _ _).symm
  · exact (Limits.pullback.lift_snd _ _ _).trans (hoPullback.mk_path _ _ _ _ _).symm

end Published2.Links.SimplicialAction
