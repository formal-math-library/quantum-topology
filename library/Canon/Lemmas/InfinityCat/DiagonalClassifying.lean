import Canon.Lemmas.InfinityCat.GammaDiagonal
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Maps to classifying diagrams from maps out of diagonals

An element of bidegree `(k, l)` of a simplicial space `X` gives a map `Δ[k] ⊗ Δ[l] ⟶ diag X`.
So a map `v : diag X ⟶ S` to a quasicategory that sends the edges with constant first direction
to invertible edges gives a map from `X` to the classifying diagram of `S`.

## Main definitions

* `InfinityCat.diagonalCell p`: the map of an element.
* `InfinityCat.diagonalVertical X`: the space of objects, as part of the diagonal.
* `InfinityCat.toClassifying v hv`: the map to the classifying diagram, natural in both sides.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HigherCat (NUpleSimplicialSpace)

namespace InfinityCat

variable {X X' : NUpleSimplicialSpace.{w} 1}

/-- An element of bidegree `(k, l)`, pulled back along the pairs of maps to `[k]` and `[l]`. -/
def diagonalCell {K : (Fin 1 → SimplexCategory)ᵒᵖ} {d : SimplexCategoryᵒᵖ}
    (p : (X.obj K).obj d) :
    SSet.stdSimplex.{w}.obj (K.unop 0) ⊗ SSet.stdSimplex.{w}.obj d.unop ⟶ diagonal.obj X where
  app n := ↾fun ab => (X.map (indexHom (SSet.stdSimplex.objEquiv ab.1)).op).app n
    ((X.obj K).map (SSet.stdSimplex.objEquiv ab.2).op p)
  naturality {n n'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
    change (X.map (indexHom (θ.unop ≫ SSet.stdSimplex.objEquiv a)).op).app n'
        ((X.obj K).map (θ.unop ≫ SSet.stdSimplex.objEquiv b).op p) =
      (X.obj _).map θ ((X.map (Quiver.Hom.op (fun _ => θ.unop :
          (fun _ : Fin 1 => n'.unop) ⟶ fun _ : Fin 1 => n.unop))).app n
        ((X.map (indexHom (SSet.stdSimplex.objEquiv a)).op).app n
          ((X.obj K).map (SSet.stdSimplex.objEquiv b).op p)))
    rw [indexHom_comp, op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app_apply,
      op_comp, Functor.map_comp_apply, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    rfl

/-- The element of a restricted element in the second direction. -/
theorem diagonalCell_map {K : (Fin 1 → SimplexCategory)ᵒᵖ} {d d' : SimplexCategoryᵒᵖ}
    (β : d ⟶ d') (p : (X.obj K).obj d) :
    diagonalCell ((X.obj K).map β p) = _ ◁ SSet.stdSimplex.map β.unop ≫ diagonalCell p := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_)
  exact congrArg ((X.map (indexHom (SSet.stdSimplex.objEquiv a)).op).app n)
    (ConcreteCategory.congr_hom ((X.obj K).map_comp β (SSet.stdSimplex.objEquiv b).op) p).symm

/-- The element of a restricted element in the first direction. -/
theorem diagonalCell_app {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} {d : SimplexCategoryᵒᵖ}
    (γ : K ⟶ K') (p : (X.obj K).obj d) :
    diagonalCell ((X.map γ).app d p) = SSet.stdSimplex.map (γ.unop 0) ▷ _ ≫ diagonalCell p := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_)
  change (X.map (indexHom (SSet.stdSimplex.objEquiv a)).op).app n
      ((X.obj K').map (SSet.stdSimplex.objEquiv b).op ((X.map γ).app d p)) =
    (X.map (indexHom (SSet.stdSimplex.objEquiv a ≫ γ.unop 0)).op).app n
      ((X.obj K).map (SSet.stdSimplex.objEquiv b).op p)
  rw [← NatTrans.naturality_apply, indexHom_comp_right, op_comp, Quiver.Hom.op_unop,
    CategoryTheory.Functor.map_comp, NatTrans.comp_app_apply]

/-- The element of the image of an element. -/
theorem diagonalCell_natural (φ : X ⟶ X') {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    {d : SimplexCategoryᵒᵖ} (p : (X.obj K).obj d) :
    diagonalCell ((φ.app K).app d p) = diagonalCell p ≫ diagonal.map φ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_)
  change (X'.map (indexHom (SSet.stdSimplex.objEquiv a)).op).app n
      ((X'.obj K).map (SSet.stdSimplex.objEquiv b).op ((φ.app K).app d p)) =
    (φ.app (op fun _ => n.unop)).app n ((X.map (indexHom (SSet.stdSimplex.objEquiv a)).op).app n
      ((X.obj K).map (SSet.stdSimplex.objEquiv b).op p))
  rw [← NatTrans.naturality_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    φ.naturality]

/-- The space of objects, as the simplices of the diagonal with constant first direction. -/
def diagonalVertical (X : NUpleSimplicialSpace.{w} 1) :
    X.obj (op fun _ => ⦋0⦌) ⟶ diagonal.obj X where
  app n := (X.map (indexHom (K := fun _ => ⦋0⦌) (n.unop.const ⦋0⦌ 0)).op).app n
  naturality {n n'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change (X.map (indexHom (θ.unop ≫ n.unop.const ⦋0⦌ 0)).op).app n'
        ((X.obj _).map θ z) = (X.obj _).map θ ((X.map (Quiver.Hom.op (fun _ => θ.unop :
          (fun _ : Fin 1 => n'.unop) ⟶ fun _ : Fin 1 => n.unop))).app n
        ((X.map (indexHom (K := fun _ => ⦋0⦌) (n.unop.const ⦋0⦌ 0)).op).app n z))
    rw [indexHom_comp, op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app_apply,
      ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]

/-- The component of the map of an element at a vertex of the first simplex is the space of
objects at the corresponding face. -/
theorem lift_const_diagonalCell {K : (Fin 1 → SimplexCategory)ᵒᵖ} {d : SimplexCategoryᵒᵖ}
    (p : (X.obj K).obj d) (k : (SSet.stdSimplex.{w}.obj (K.unop 0)) _⦋0⦌) :
    yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ diagonalCell p) =
      (diagonalVertical X).app d
        ((X.map (indexHom (n := ⦋0⦌) (SSet.stdSimplex.objEquiv k)).op).app d p) := by
  change (X.map (indexHom (d.unop.const ⦋0⦌ 0 ≫ SSet.stdSimplex.objEquiv k)).op).app d
      ((X.obj K).map (𝟙 d.unop).op p) =
    (X.map (indexHom (K := fun _ => ⦋0⦌) (d.unop.const ⦋0⦌ 0)).op).app d
      ((X.map (indexHom (n := ⦋0⦌) (SSet.stdSimplex.objEquiv k)).op).app d p)
  rw [op_id, Functor.map_id_apply, ← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp,
    ← op_comp, indexHom_comp]
  refine congrArg (fun t => (X.map (t ≫ indexHom _).op).app d p) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ j => exact j.elim0

variable {S S' : SSet.{w}} [Quasicategory S]

section

variable (v : diagonal.obj X ⟶ S)
  (hv : ∀ y : (X.obj (op fun _ => ⦋0⦌)) _⦋1⦌,
    S.IsInvertibleEdge (v.app _ ((diagonalVertical X).app _ y)))

include hv in
/-- The images of the elements lie in the cores. -/
theorem curry_diagonalCell_mem_core {K : (Fin 1 → SimplexCategory)ᵒᵖ} {d : SimplexCategoryᵒᵖ}
    (p : (X.obj K).obj d) :
    yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)) ∈
      (core ((ihom (SSet.stdSimplex.{w}.obj (K.unop 0))).obj S)).obj d := by
  intro e
  have h := isInvertibleEdge_curry_of_components
    (diagonalCell ((X.obj K).map e.op p) ≫ v) fun k => by
      rw [← Category.assoc, yonedaEquiv_comp, lift_const_diagonalCell]
      exact hv _
  rw [diagonalCell_map, Category.assoc, MonoidalClosed.curry_natural_left,
    ← yonedaEquiv_naturality] at h
  obtain ⟨I⟩ := h
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The map to the classifying diagram given by a map out of the diagonal. -/
noncomputable def toClassifying : X ⟶ classifyingSegalSpace.obj S where
  app K :=
    { app := fun d => ↾fun p => ⟨yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)),
        curry_diagonalCell_mem_core v hv p⟩
      naturality := fun {d d'} β => by
        refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
        change yonedaEquiv (MonoidalClosed.curry (diagonalCell ((X.obj K).map β p) ≫ v)) = _
        rw [diagonalCell_map, Category.assoc, MonoidalClosed.curry_natural_left,
          ← yonedaEquiv_naturality]
        rfl }
  naturality {K K'} γ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_)
    change yonedaEquiv (MonoidalClosed.curry (diagonalCell ((X.map γ).app d p) ≫ v)) =
      ((MonoidalClosed.pre (SSet.stdSimplex.map (γ.unop 0))).app S).app d
        (yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)))
    rw [diagonalCell_app, Category.assoc, ← yonedaEquiv_comp, MonoidalClosed.curry_pre_app]

/-- The map to the classifying diagram at an element. -/
theorem toClassifying_app_coe {K : (Fin 1 → SimplexCategory)ᵒᵖ} {d : SimplexCategoryᵒᵖ}
    (p : (X.obj K).obj d) :
    (((toClassifying v hv).app K).app d p).1 =
      yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)) :=
  rfl

end

variable [Quasicategory S']

/-- The maps to classifying diagrams are natural in both sides. -/
theorem comp_toClassifying {v : diagonal.obj X ⟶ S} {v' : diagonal.obj X' ⟶ S'}
    (hv : ∀ y : (X.obj (op fun _ => ⦋0⦌)) _⦋1⦌,
      S.IsInvertibleEdge (v.app _ ((diagonalVertical X).app _ y)))
    (hv' : ∀ y : (X'.obj (op fun _ => ⦋0⦌)) _⦋1⦌,
      S'.IsInvertibleEdge (v'.app _ ((diagonalVertical X').app _ y)))
    (φ : X ⟶ X') (ψ : S ⟶ S') (h : diagonal.map φ ≫ v' = v ≫ ψ) :
    φ ≫ toClassifying v' hv' = toClassifying v hv ≫ classifyingSegalSpace.map ψ := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_))
  change yonedaEquiv (MonoidalClosed.curry (diagonalCell ((φ.app K).app d p) ≫ v')) =
    ((ihom (SSet.stdSimplex.{w}.obj (K.unop 0))).map ψ).app d
      (yonedaEquiv (MonoidalClosed.curry (diagonalCell p ≫ v)))
  rw [diagonalCell_natural, Category.assoc, h, ← yonedaEquiv_comp, ← Category.assoc,
    MonoidalClosed.curry_natural_right]

end InfinityCat
