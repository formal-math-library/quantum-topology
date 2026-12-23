import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Zero functors out of a category whose objects are all isomorphic

If all objects of `J` are isomorphic to `a`, a functor out of `J` is a zero object as soon as its
value at `a` is.

## Main results

* `FurtherTheory.isZeroVertex_functors_of_evalAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

/-- Isomorphic objects are isomorphic vertices of the nerve. -/
theorem nonempty_iso_nerve {J : Type u} [SmallCategory J] {a b : J} (i : a ≅ b) :
    Nonempty (hoObj (X := nerve J) (ComposableArrows.mk₀ a) ≅ hoObj (ComposableArrows.mk₀ b)) := by
  obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ i.hom
  let I' : Edge.InvStruct (nerve.edgeMk i.hom) := I.ofEq rfl
  exact nonempty_hoIso_of_edge (nerve.edgeMk i.hom)
    ⟨I'.inv, I'.inv, ⟨I'.homInvId⟩, ⟨I'.invHomId⟩⟩

/-- If all objects of `J` are isomorphic to `a`, a functor out of `J` vanishes when its value at
`a` does. -/
theorem isZeroVertex_functors_of_evalAt {J : Type u} [SmallCategory J] {a : J}
    (ha : ∀ b : J, Nonempty (a ≅ b)) {C : SSet.{u}} [Quasicategory C]
    {v : ((ihom (nerve J)).obj C) _⦋0⦌}
    (hv : IsZeroVertex C ((SSet.evalAt C (ComposableArrows.mk₀ a)).app _ v)) :
    IsZeroVertex ((ihom (nerve J)).obj C) v := by
  rw [← SSet.diagramVertex_homOfVertex_eq v] at hv ⊢
  refine isZeroVertex_of_evalAt fun k => ?_
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective k
  obtain ⟨e⟩ := nonempty_iso_nerve (ha b).some
  have h (j : (nerve J) _⦋0⦌) := congrArg (IsZeroVertex C)
    (SSet.evalAt_app_diagramVertex (SSet.homOfVertex v) j)
  exact (h _).mpr (isZeroVertex_of_iso ((hoFunctor.map (SSet.homOfVertex v)).toFunctor.mapIso e)
    ((h _).mp hv))

end FurtherTheory
