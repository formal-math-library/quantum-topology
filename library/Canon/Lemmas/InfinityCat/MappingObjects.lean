import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.InfinityCat.AdjointCriteria

/-!
# Mapping objects from adjunctions

If tensoring with `x` has a right adjoint `m`, then `m y` is the mapping object from `x` to `y`:
the component of the counit at `y` is the evaluation.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.1 and Proposition 7.3.2.

## Main results

* `InfinityCat.Adjunction.exists_isMappingObject`: the counit is a universal arrow.
* `InfinityCat.exists_isMappingObject_of_isLeftAdjoint`: mapping objects from a right adjoint.
* `InfinityCat.IsUnitConstraint.exists_edge_tensorWith`: tensoring with `x` sends `S` to `x`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Adjunction

variable {U C : SSet.QCat.{u}} {F : U ⟶ C} {m : C ⟶ U}

/-- If tensoring with `x` is a left adjoint, the values of the right adjoint are mapping objects,
the counit being the evaluation. -/
theorem exists_isMappingObject (adj : InfinityCat.Adjunction F m) (a : U.obj ⊗ C.obj ⟶ C.obj)
    (x : C.obj _⦋0⦌) (hF : F.hom = tensorWith a x) (y : C.obj _⦋0⦌) :
    ∃ ev : Edge (a.app (Opposite.op ⦋0⦌) (m.hom.app _ y, x)) y, IsMappingObject a x ev := by
  obtain ⟨F⟩ := F
  subst hF
  obtain ⟨-, -, h⟩ := adj.op.isUnitTransformation
  obtain ⟨e, -, he⟩ := h (opObjEquiv.symm y)
  refine ⟨Edge.mk (opObjEquiv e.edge)
    (((congrArg opObjEquiv (op_δ C.obj 0 e.edge)).symm.trans (congrArg opObjEquiv e.tgt_eq)).trans
      (tensorWith_app a x _))
    ((congrArg opObjEquiv (op_δ C.obj 1 e.edge)).symm.trans (congrArg opObjEquiv e.src_eq)), ?_⟩
  exact he

end Adjunction

/-- Mapping objects out of `x` exist when tensoring with `x` has a right adjoint. -/
theorem exists_isMappingObject_of_isLeftAdjoint {U C : SSet.{u}} [U.Quasicategory]
    [C.Quasicategory] (a : U ⊗ C ⟶ C) (x : C _⦋0⦌) {m : C ⟶ U}
    (hm : IsLeftAdjoint (tensorWith a x) m) (y : C _⦋0⦌) :
    ∃ (M : U _⦋0⦌) (ev : Edge (a.app (op ⦋0⦌) (M, x)) y), IsMappingObject a x ev := by
  let U' : SSet.QCat.{u} := ⟨U, inferInstance⟩
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
    (F := (ObjectProperty.homMk (tensorWith a x) : U' ⟶ C')) (G := ObjectProperty.homMk m) hm
  exact ⟨_, adj.exists_isMappingObject a x rfl y⟩

/-- Tensoring with an object `x` sends `S` to `x`, up to the unit constraint. -/
theorem IsUnitConstraint.exists_edge_tensorWith {U C : SSet.{u}} {S : U _⦋0⦌} {a : U ⊗ C ⟶ C}
    {η : C ⊗ Δ[1] ⟶ C} (hη : IsUnitConstraint S a η) (x : C _⦋0⦌) :
    ∃ e : Edge ((tensorWith a x).app _ S) x, IsInvertibleEdge e := by
  have hx : (tensorWith a x).app _ S = (lift (SSet.const S) (𝟙 C) ≫ a).app _ x :=
    (tensorWith_app a x S).trans
      (congrArg (fun s => a.app _ (s, x)) (const_app_zero S x).symm)
  exact ⟨(MapEdge.component η hη.1 hη.2.1 x).ofEq hx.symm rfl, isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η)))
    (f' := (MapEdge.component η hη.1 hη.2.1 x).ofEq hx.symm rfl) rfl (hη.2.2 x)⟩

end InfinityCat
