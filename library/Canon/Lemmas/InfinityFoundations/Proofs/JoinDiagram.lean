import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transport
import Canon.InfinityFoundations.KanExtension
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# Diagrams on the join with a point

Let `x` be an object of `C`.  A map `g` from `K` to the slice `C_{/x}` is a map `K ⋆ Δ[0] ⟶ C` whose
value at the cone point is `x`.  Followed by a functor `G : C ⟶ E` it is a cocone, in the sense of
joins, on the diagram `K ⟶ C ⟶ E`.  In an ∞-category `E` this is a colimit diagram exactly when the
natural transformation given by the tautological cone on the slice is a colimit cocone.

## Main results

* `InfinityFoundations.joinDiagram`: the map `K ⋆ Δ[0] ⟶ C ⟶ E`.
* `InfinityFoundations.isColimitVertex_joinDiagram_iff`: when it is a colimit diagram.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open ComparisonTheorems.ColimitSlice (cylinder)
open CartesianMonoidalCategory (fst)

noncomputable section

namespace InfinityFoundations

variable {K C E : SSet.{u}} {x : C _⦋0⦌}

/-- The map `K ⋆ Δ[0] ⟶ C ⟶ E` given by a map `g` from `K` to the slice over `x` and a map
`G : C ⟶ E`, as a vertex of the slice under the diagram `K ⟶ C ⟶ E`: on the join of a simplex `σ` of
`K` with the point it is the image under `G` of the simplex `g σ` of `C`, which ends at `x`. -/
def joinDiagram (g : K ⟶ sliceOverVertex x) (G : C ⟶ E) :
    (sliceUnder (g ≫ Export.sliceOverVertexForget x ≫ G)) _⦋0⦌ :=
  ⟨{ app b := ↾fun κ ↦ (match b, κ with
        | ⟨.of a⟩, κ => G.app _ (coneOver (g.app (op a) κ))
        | ⟨.star⟩, _ => G.app _ x)
     naturality := by
      rintro ⟨a | a⟩ ⟨b | b⟩ f
      · refine ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
        have h : g.app (op b) (K.map (WithInitial.down f.unop).op κ) =
            (sliceOverVertex x).map (WithInitial.down f.unop).op (g.app (op a) κ) :=
          NatTrans.naturality_apply g _ κ
        exact (congrArg (fun s ↦ G.app _ (coneOver s)) h).trans (NatTrans.naturality_apply G
          (tensorHomOf (WithInitial.down f.unop) (𝟙 ⦋0⦌)).op (coneOver (g.app (op a) κ)))
      · refine ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
        change G.app _ x = E.map (inr' a ⦋0⦌).op (G.app _ (coneOver (g.app (op a) κ)))
        rw [← NatTrans.naturality_apply, coneOver_vertex]
      · exact (show PEmpty from f.unop).elim
      · exact ConcreteCategory.hom_ext _ _ fun κ ↦ (E.map_id_apply _ _).symm }, by
    rintro ⟨a | a⟩ κ
    · change E.map (inl' a ⦋0⦌).op (G.app _ (coneOver (g.app (op a) κ))) =
        G.app _ ((Export.sliceOverVertexForget x).app _ (g.app _ κ))
      rw [← NatTrans.naturality_apply, coneOver_base]
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _⟩

/-- The natural transformation of the diagram on the join is the image of the tautological cone on
the slice. -/
theorem cylinder_joinDiagram (g : K ⟶ sliceOverVertex x) (G : C ⟶ E) :
    cylinder (joinDiagram g G) = fst K Δ[0] ▷ Δ[1] ≫ g ▷ Δ[1] ≫ sliceOverCone x ≫ G := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine (NatTrans.naturality_apply G _ (coneOver (g.app m z.1.1))).symm.trans ?_
  refine congrArg (fun φ ↦ G.app m (C.map (Quiver.Hom.op φ) (coneOver (g.app m z.1.1)))) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  exact ite_congr rfl (fun _ ↦ rfl) fun _ ↦ congrArg _ (Subsingleton.elim (α := Fin 1) _ _)

/-- **Colimit diagrams on the join.** The map `K ⋆ Δ[0] ⟶ C ⟶ E` of a map from `K` to the slice over
`x` is a colimit diagram exactly when the image of the tautological cone on the slice is a colimit
cocone. -/
theorem isColimitVertex_joinDiagram_iff [Quasicategory E] (g : K ⟶ sliceOverVertex x)
    (G : C ⟶ E) : IsColimitVertex (joinDiagram g G) ↔
      InfinityCat.IsColimitCocone (g ▷ Δ[1] ≫ sliceOverCone x ≫ G) (G.app _ x) := by
  have h₀ : ι₀ ≫ g ▷ Δ[1] ≫ sliceOverCone x ≫ G = g ≫ Export.sliceOverVertexForget x ≫ G := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, InfinityCat.KanExtensions.ι₀_sliceOverCone]
  have h₁ : ι₁ ≫ g ▷ Δ[1] ≫ sliceOverCone x ≫ G = const (G.app _ x) := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, InfinityCat.KanExtensions.ι₁_sliceOverCone,
      const_comp, comp_const]
  rw [ComparisonTheorems.ColimitSlice.isColimitVertex_iff_comparison,
    InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ h₀ h₁]
  exact iff_of_eq (congrArg _ (Subtype.ext (Prod.ext (cylinder_joinDiagram g G)
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans
      (yonedaEquiv_const _).symm)))))

end InfinityFoundations

end
