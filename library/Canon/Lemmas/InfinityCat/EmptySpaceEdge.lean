import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.SSet.CommaNerve

/-!
# The edge from the empty space to the point

In the infinity-category of spaces the inclusion of the empty space into the point is an edge,
and there is no edge back.

## Main results

* `SSet.kanComplexNerve.exists_edge_to_point_not_from`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace SSet

/-- Some space has an edge to the point and none from it. -/
theorem kanComplexNerve.exists_edge_to_point_not_from :
    ∃ x : kanComplexNerve.{u} _⦋0⦌, Nonempty (Edge x kanComplexNerve.point) ∧
      IsEmpty (Edge kanComplexNerve.point x) := by
  let E : SSet.{u} := (Functor.const _).obj PEmpty
  have hE : IsEmpty (E _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
  let K : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
    ⟨E, kanComplex_of_isEmpty_vertices hE⟩
  let P := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  let f : K ⟶ P := ObjectProperty.homMk
    { app := fun _ => ↾fun e => PEmpty.elim e
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun e => PEmpty.elim e }
  let ε := (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  refine ⟨kanComplexNerve.{u}.δ 1 ε, ⟨Edge.mk ε rfl ?_⟩, ⟨fun e => ?_⟩⟩
  · have h : CoherentNerve.vertexOf P = kanComplexNerve.point :=
      (KanNerveConstColimit.eq_vertexOf _).symm
    exact (KanNerveConstColimit.eq_vertexOf _).trans h
  · obtain ⟨s, h₁, h₀⟩ := e
    have hs : (s.obj ⟨⟨1⟩⟩ : ObjectProperty.FullSubcategory _) = K :=
      (congrArg (fun v : kanComplexNerve.{u} _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h₀).trans rfl
    have hp : (s.obj ⟨⟨0⟩⟩ : ObjectProperty.FullSubcategory _) = P :=
      congrArg (fun v : kanComplexNerve.{u} _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h₁
    let m : P.obj ⟶ E :=
      eqToHom (congrArg (fun Y => Y.obj) hp).symm ≫ kanComplexNerve.edgeMap s ≫
        eqToHom (congrArg (fun Y => Y.obj) hs)
    exact hE.false (m.app _ (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))

end SSet
