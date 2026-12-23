import Canon.Lemmas.IntegralTransform.BaseChange.Pointwise
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction

/-!
# Invertible 2-cells pass to limits

A limit in a quasicategory is a colimit in the opposite. So a 2-cell between functors whose
opposites carry a colimit cocone to colimit cocones is invertible at the vertex as soon as it is
at the values of the diagram. This extends invertibility from cofree objects to all objects of a
comonadic infinity-category, each of them being a limit of cofree ones.

## Main results

* `InfinityCat.TwoCells.isIso_pointMap_whiskerLeft_of_isColimitCocone_op`: the criterion.
* `InfinityCat.TwoCells.isColimitCocone_comp_op_of_adjunction`: right adjoints carry such cocones
  to such cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatLimitPointwise (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D : SSet.QCat.{u}}

/-- The component of the opposite of a transformation is the opposite of its component. -/
theorem isInvertibleEdge_component_op_iff (h : C.obj ⊗ Δ[1] ⟶ D.obj) (x : C.obj _⦋0⦌) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (opObjEquiv.symm x : C.obj.op _⦋0⦌)) (𝟙 Δ[1]) ≫
          opCylinder C.obj ≫ opFunctor.map h))) ↔
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) := by
  have he : (InfinityCat.opEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))).edge =
      SSet.yonedaEquiv (lift (SSet.const (opObjEquiv.symm x : C.obj.op _⦋0⦌)) (𝟙 Δ[1]) ≫
          opCylinder C.obj ≫ opFunctor.map h) := by
    refine congrArg (fun z => opObjEquiv.symm (h.app _ z)) (Prod.ext ?_ ?_)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.obj.map φ.op x) (Subsingleton.elim _ _)
    · exact asOrderHom_injective fun i => (Fin.rev_rev i).symm
  rw [← isInvertibleEdge_opEdge_iff
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))]
  exact ⟨fun hi => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) he.symm hi,
    fun hi => isInvertibleEdge_of_edge_eq (f' := Edge.mk' _) he hi⟩

/-- **Invertibility passes to limits.**  A 2-cell between functors whose opposites carry a
colimit cocone to colimit cocones is invertible at its vertex as soon as it is invertible at the
values of the diagram. -/
theorem isIso_pointMap_whiskerLeft_of_isColimitCocone_op {f g : C ⟶ D} (m : f ⟶ g) {K : SSet.{u}}
    {c : K ⊗ Δ[1] ⟶ C.obj.op} {x : C.obj _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const (opObjEquiv.symm x))
    (hf : IsColimitCocone (c ≫ opFunctor.map f.hom) (opObjEquiv.symm (f.hom.app _ x)))
    (hg : IsColimitCocone (c ≫ opFunctor.map g.hom) (opObjEquiv.symm (g.hom.app _ x)))
    (hm : ∀ k, IsIso (Bicategory.whiskerLeft (pointMap (opObjEquiv ((ι₀ ≫ c).app _ k))) m)) :
    IsIso (Bicategory.whiskerLeft (pointMap x) m) := by
  have := C.property
  have := D.property
  have : Quasicategory D.obj.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  refine (isIso_pointMap_whiskerLeft_iff h h₀ h₁ x).2
    ((isInvertibleEdge_component_op_iff h x).1
      (IsColimitCocone.isInvertibleEdge_component (opCylinder C.obj ≫ opFunctor.map h) hx ?_ ?_
        fun k => ?_))
  · rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, h₁]
    exact hg
  · rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, h₀]
    exact hf
  · exact (isInvertibleEdge_component_op_iff h (opObjEquiv ((ι₀ ≫ c).app _ k))).2
      ((isIso_pointMap_whiskerLeft_iff h h₀ h₁ _).1 (hm k))

/-- The opposite of a right adjoint carries colimit cocones to colimit cocones: a right adjoint
preserves limits. -/
theorem isColimitCocone_comp_op_of_adjunction {l : D ⟶ C} {r : C ⟶ D}
    (adj : Bicategory.Adjunction l r) {K : SSet.{u}} {c : K ⊗ Δ[1] ⟶ C.obj.op} {x : C.obj _⦋0⦌}
    (hc : IsColimitCocone c (opObjEquiv.symm x)) :
    IsColimitCocone (c ≫ opFunctor.map r.hom) (opObjEquiv.symm (r.hom.app _ x)) := by
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory l r).2 ⟨adj⟩
  exact a.op.isColimitCocone_comp hc

end InfinityCat.TwoCells
