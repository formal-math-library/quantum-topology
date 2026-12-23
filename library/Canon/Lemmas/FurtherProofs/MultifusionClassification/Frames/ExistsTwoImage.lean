/-
2-morphisms of a linear Gray category give modifications of free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ColumnHoms
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Columns
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Modifications

/-!
# Modifications with the values of a 2-morphism

Let two parallel 1-morphisms of a linear Gray category with frames and two transformations of free
left modules have the same values at the frames.  Then every 2-morphism between the 1-morphisms has
the values of a modification of the transformations.

## Main results

* `exists_isImageTwo`: every 2-morphism has an image.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid ModuleHom
open Cells (left right tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}
  {x x' : W.hom i j} {U V : (moduleFamily hA).Fun i j} {f f' : x ⟶ x'}
  {T T' : ActedFamily.Trans U V}

/-- The components at the free left module on the unit of the image of a 2-morphism. -/
theorem IsImage.exists_component (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) (h : IsImage θ y f T)
    (h' : IsImage θ y f' T') (η : f ⟶ f') (l : G j) :
    ∃ κ : T.app (l, D.unit 0) ⟶ T'.app (l, D.unit 0), ∀ g : G i, Cells.cell (component κ g) =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (tensorRight W (y j l).obj (Cells.cell η))) := by
  have e {x : W.hom i j} {U : (moduleFamily hA).Fun i j} (hx : IsNamed θ y hA x U) :
      ∃ (g : G i) (r : W.hom o o), W.tensor x (y j l).obj = W.tensor (y i g).obj r ∧
        U.obj (l, D.unit 0) = (g, θ.obj 0 0 r) := by
    obtain ⟨g, r, h₁, h₂⟩ := hx.exists_eq hy l (W.unit o)
    exact ⟨g, r, (congrArg (W.tensor x) (W.tensor_unit _)).symm.trans h₁,
      (congrArg (fun s => U.obj (l, s)) (θ.obj_unit 0).symm).trans h₂⟩
  obtain ⟨g, r, h₁, h₂⟩ := e hx
  obtain ⟨g', r', h₁', h₂'⟩ := e hx'
  have hT := h.isColumn l
  have hT' := h'.isColumn l
  generalize T.app (l, D.unit 0) = p at hT ⊢
  generalize T'.app (l, D.unit 0) = p' at hT' ⊢
  revert p p'
  rw [h₂, h₂', Cells.mapFun_cell (W.right _)]
  exact fun p hT p' hT' => hT.exists_hom (hy i) h₁ h₁' hT' _

/-- **Every 2-morphism has an image.** -/
theorem exists_isImageTwo (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (hx : IsNamed θ y hA x U)
    (hx' : IsNamed θ y hA x' V) (h : IsImage θ y f T) (h' : IsImage θ y f' T') (η : f ⟶ f') :
    ∃ κ : T ⟶ T', IsImageTwo θ y η κ := by
  choose κ hκ using h.exists_component hy hx hx' h' η
  refine ⟨⟨extend κ, extend_mem_modifications κ fun l m => isNaturalAt_of_values fun g => ?_⟩,
    fun l g => (congrArg (fun t => Cells.cell (component t g)) (extend_unit κ l)).trans (hκ l g)⟩
  have e := congrArg (mapFun (frameFun θ (y i) g))
    (Cells.cross_natural_left W η (rightArr W (y j l).obj (y j m).ev).hom)
  rw [map_mul, map_mul] at e
  refine (congrArg₂ (· * ·) ?_ ((h'.cell_nat l m g).trans
    (mapFun_frameFun θ (y i) g _).symm)).trans (e.trans (congrArg₂ (· * ·)
      ((mapFun_frameFun θ (y i) g _).trans (h.cell_nat l m g).symm) ?_))
  · rw [Cells.mapFun_cell (W.right _), Cells.mapFun_right]
    refine congrArg₂ (fun p t => p t)
      (right_of_arr (((isColumn_evaluation hy l m).map hy hx').arr_app g)) ?_
    refine (cell_component_extend κ _ g).trans ((congrArg₂ (fun r t => tensorRight D r t)
      ((D.tensor_unit _).trans (obj_eq hy m l)) (hκ m g)).trans
        ((Cells.mapFun_tensorRight θ (i := 0) (j := 0) (l := 0) _ _).symm.trans
          ((congrArg (mapFun (θ.fn 0 0)) ?_).trans ((mapFun_frameFun θ (y i) g _).symm.trans
            (Cells.mapFun_cell (frameFun θ (y i) g) _)))))
    rw [← Cells.mapFun_cell]
    exact (Cells.tensorLeft_tensorRight W _ _ _).symm.trans (congrArg (tensorLeft W _)
      ((Cells.tensorRight_tensor W _ _ _).symm.trans (congrArg (fun r => tensorRight W r
        (Cells.cell η)) ((congrArg (W.tensor · _) (y j m).isEvaluation.left).trans
          (W.tensor_assoc _ _ _)).symm)))
  · rw [Cells.mapFun_cell (W.right _), Cells.mapFun_left]
    refine congrArg₂ (fun p t => p t)
      (left_of_arr (((isColumn_evaluation hy l m).map hy hx).arr_app g)).symm ?_
    refine Eq.trans ?_ ((hκ l g).symm.trans
      (congrArg (fun t => Cells.cell (component t g)) (extend_unit κ l)).symm)
    rw [← Cells.mapFun_cell (frameFun θ (y i) g), ← Cells.mapFun_cell (W.right _)]
    exact (mapFun_frameFun θ (y i) g _).trans (congrArg (fun r => mapFun (θ.fn 0 0)
      (tensorLeft W (y i g).dual (tensorRight W r (Cells.cell η))))
        ((congrArg (W.tensor · _) (y j m).isEvaluation.right).trans (W.unit_tensor _)))

end FurtherProofs.MultifusionClassification
