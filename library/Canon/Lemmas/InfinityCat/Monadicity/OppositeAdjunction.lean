/-
Adjunctions, invertible edges and equivalences of opposite infinity-categories.
-/
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Adjunctions of opposite infinity-categories

Reversing simplices turns an adjunction `F ⊣ G` into an adjunction `Gᵒᵖ ⊣ Fᵒᵖ`, reflects
invertibility of edges, and so preserves conservative maps and equivalences.  It carries the
monadicity theorem to comonads.

## Main definitions and results

* `InfinityCat.isInvertibleEdge_opEdge_iff`
* `InfinityCat.isConservative_opFunctor_map_iff`
* `InfinityCat.IsEquivalence.op`
* `InfinityCat.qcatOp`, `InfinityCat.Adjunction.op`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y A : SSet.{u}}

/-! ### Edges -/

/-- The opposite of a composition triangle composes the opposite edges in the other order. -/
theorem nonempty_compStruct_opEdge {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (s : Edge.CompStruct f g h) :
    Nonempty (Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) := by
  refine ⟨Edge.CompStruct.mk (opObjEquiv.symm s.simplex) ?_ ?_ ?_⟩
  all_goals rw [op_δ, Equiv.apply_symm_apply]
  · exact congrArg opObjEquiv.symm s.d₀
  · exact congrArg opObjEquiv.symm s.d₂
  · exact congrArg opObjEquiv.symm s.d₁

/-- The opposite of an invertible edge is invertible. -/
theorem IsInvertibleEdge.opEdge {x y : X _⦋0⦌} {f : Edge x y} (hf : IsInvertibleEdge f) :
    IsInvertibleEdge (InfinityCat.opEdge f) := by
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := hf
  refine ⟨InfinityCat.opEdge l, InfinityCat.opEdge g, ?_, ?_⟩
  · rw [← opEdge_id]
    exact nonempty_compStruct_opEdge t
  · rw [← opEdge_id]
    exact nonempty_compStruct_opEdge s

/-- The opposite of an edge, mapped by the opposite of a map, is the opposite of the image. -/
theorem opEdge_map (F : X ⟶ Y) {x y : X _⦋0⦌} (f : Edge x y) :
    (opEdge f).map (opFunctor.map F) = opEdge (f.map F) :=
  Edge.ext rfl

/-- A map is conservative exactly when its opposite is. -/
theorem isConservative_opFunctor_map_iff (F : X ⟶ Y) :
    IsConservative (opFunctor.map F) ↔ IsConservative F := by
  constructor
  · intro h x y e he
    exact (isInvertibleEdge_opEdge_iff e).1 (h (opEdge e) (by
      rw [opEdge_map]
      exact he.opEdge))
  · intro h x y e he
    obtain ⟨e', rfl⟩ : ∃ e' : Edge (X := X) (opObjEquiv y) (opObjEquiv x), opEdge e' = e :=
      ⟨Edge.mk (opObjEquiv e.edge)
        ((congrArg opObjEquiv (op_δ X 0 e.edge)).symm.trans (congrArg opObjEquiv e.tgt_eq))
        ((congrArg opObjEquiv (op_δ X 1 e.edge)).symm.trans (congrArg opObjEquiv e.src_eq)),
        Edge.ext rfl⟩
    exact (h e' ((isInvertibleEdge_opEdge_iff _).1 (isInvertibleEdge_of_edge_eq rfl he))).opEdge

/-! ### Transformations -/

/-- The opposite of a family over a simplex, as a family over the same simplex. -/
noncomputable def opStdFamily (A : SSet.{u}) (n : SimplexCategory) :
    A.op ⊗ stdSimplex.obj n ⟶ (A ⊗ stdSimplex.obj n).op :=
  A.op ◁ (stdSimplex.opIso n).inv ≫ opTensor A (stdSimplex.obj n)

/-- On an interval the opposite family is the opposite cylinder. -/
theorem opStdFamily_one (A : SSet.{u}) : opStdFamily A ⦋1⦌ = opCylinder A :=
  rfl

/-- The opposite family is natural in the parameter. -/
theorem whiskerRight_opStdFamily {B : SSet.{u}} (f : A ⟶ B) (n : SimplexCategory) :
    opFunctor.map f ▷ stdSimplex.obj n ≫ opStdFamily B n =
      opStdFamily A n ≫ opFunctor.map (f ▷ stdSimplex.obj n) :=
  rfl

/-- The opposite family forgets to the parameter. -/
theorem opStdFamily_fst (A : SSet.{u}) (n : SimplexCategory) :
    opStdFamily A n ≫ opFunctor.map (fst A (stdSimplex.obj n)) = fst A.op _ :=
  rfl

/-- Faces of the opposite family are the reversed faces. -/
theorem whiskerLeft_δ_opStdFamily (A : SSet.{u}) {n : ℕ} (i : Fin (n + 2)) :
    A.op ◁ stdSimplex.δ i ≫ opStdFamily A ⦋n + 1⦌ =
      opStdFamily A ⦋n⦌ ≫ opFunctor.map (A ◁ stdSimplex.δ i.rev) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg opObjEquiv.symm (Prod.ext rfl ?_)
  refine asOrderHom_injective fun l => ?_
  exact Fin.rev_succAbove i _

/-- The opposite of an invertible transformation is invertible. -/
theorem IsInvertibleTransformation.op {h : A ⊗ Δ[1] ⟶ X} (hh : IsInvertibleTransformation h) :
    IsInvertibleTransformation (opCylinder A ≫ opFunctor.map h) := by
  intro k
  refine isInvertibleEdge_of_edge_eq (f := InfinityCat.opEdge (Edge.mk'
    (yonedaEquiv (lift (SSet.const (opObjEquiv k)) (𝟙 Δ[1]) ≫ h)))) ?_ (hh (opObjEquiv k)).opEdge
  refine congrArg (fun z => opObjEquiv.symm (h.app _ z)) (Prod.ext ?_ ?_)
  · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => A.map φ.op (opObjEquiv k)) (Subsingleton.elim _ _)
  · exact asOrderHom_injective fun i => (Fin.rev_rev i).symm

/-- The opposite of an equivalence is an equivalence. -/
theorem IsEquivalence.op {F : X ⟶ Y} (hF : IsEquivalence F) :
    IsEquivalence (opFunctor.map F) := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := hF
  refine ⟨SSet.JoyalHorn.quasicategory_op, SSet.JoyalHorn.quasicategory_op, opFunctor.map G,
    ?_, ?_⟩
  · have := SSet.JoyalHorn.quasicategory_op (S := X)
    have := h₁.op
    rw [Functor.map_comp, opFunctor.map_id] at this
    exact this.symm
  · have := SSet.JoyalHorn.quasicategory_op (S := Y)
    have := h₂.op
    rw [Functor.map_comp, opFunctor.map_id] at this
    exact this.symm

/-! ### Adjunctions -/

/-- The opposite of a quasicategory, as an object of quasicategories. -/
noncomputable def qcatOp (C : SSet.QCat.{u}) : SSet.QCat.{u} :=
  ⟨C.obj.op, have := C.property; SSet.JoyalHorn.quasicategory_op⟩

/-- The opposite of a map of quasicategories. -/
noncomputable def qcatOpMap {C D : SSet.QCat.{u}} (F : C ⟶ D) : qcatOp C ⟶ qcatOp D :=
  ObjectProperty.homMk (opFunctor.map F.hom)

/-- An adjunction `F ⊣ G` gives the adjunction `Gᵒᵖ ⊣ Fᵒᵖ`, with unit the opposite of the
counit and counit the opposite of the unit. -/
noncomputable def Adjunction.op {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) : Adjunction (qcatOpMap G) (qcatOpMap F) where
  unit := opCylinder D.obj ≫ opFunctor.map adj.counit
  counit := opCylinder C.obj ≫ opFunctor.map adj.unit
  ι₀_unit := (reassoc_of% ι₀_opCylinder D.obj) _ |>.trans
    ((opFunctor.map_comp _ _).symm.trans
      ((congrArg opFunctor.map adj.ι₁_counit).trans (opFunctor.map_id _)))
  ι₁_unit := (reassoc_of% ι₁_opCylinder D.obj) _ |>.trans
    ((opFunctor.map_comp _ _).symm.trans
      ((congrArg opFunctor.map adj.ι₀_counit).trans (opFunctor.map_comp _ _)))
  ι₀_counit := (reassoc_of% ι₀_opCylinder C.obj) _ |>.trans
    ((opFunctor.map_comp _ _).symm.trans
      ((congrArg opFunctor.map adj.ι₁_unit).trans (opFunctor.map_comp _ _)))
  ι₁_counit := (reassoc_of% ι₁_opCylinder C.obj) _ |>.trans
    ((opFunctor.map_comp _ _).symm.trans
      ((congrArg opFunctor.map adj.ι₀_unit).trans (opFunctor.map_id _)))
  left_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨opStdFamily D.obj ⦋2⦌ ≫ opFunctor.map τ, ?_, ?_, ?_⟩
    · exact (reassoc_of% whiskerLeft_δ_opStdFamily D.obj 2) _ |>.trans (congrArg _
        ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map h₀).trans
          (opFunctor.map_comp _ _))))
    · exact (reassoc_of% whiskerLeft_δ_opStdFamily D.obj 0) _ |>.trans (congrArg _
        ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map h₂).trans
          (opFunctor.map_comp _ _))))
    · exact (reassoc_of% whiskerLeft_δ_opStdFamily D.obj 1) _ |>.trans (congrArg _
        ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map h₁).trans
          (opFunctor.map_comp _ _))))
  right_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨opStdFamily C.obj ⦋2⦌ ≫ opFunctor.map σ, ?_, ?_, ?_⟩
    · exact (reassoc_of% whiskerLeft_δ_opStdFamily C.obj 2) _ |>.trans (congrArg _
        ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map h₀).trans
          (opFunctor.map_comp _ _))))
    · exact (reassoc_of% whiskerLeft_δ_opStdFamily C.obj 0) _ |>.trans (congrArg _
        ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map h₂).trans
          (opFunctor.map_comp _ _))))
    · exact (reassoc_of% whiskerLeft_δ_opStdFamily C.obj 1) _ |>.trans (congrArg _
        ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map h₁).trans
          (opFunctor.map_comp _ _))))

end InfinityCat
