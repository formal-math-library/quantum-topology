import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Adjunctions
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLower

/-!
# Right adjoint arrows of a complete 2-fold Segal space

The proofs on fusion categories read an adjunction between two arrows of a complete 2-fold Segal
space in the homotopy bicategory of its cells.  `CobordismProgram.IsRightAdjointArrow` asks for an
adjoint pair in the full sub-(∞,2)-category on the two objects, with fixed ends, for arrows of the
truncation.  The two conditions agree.

## Main definitions and results

* `Published3.Links.RightAdjointArrow.truncArrow`: an arrow as an arrow of the truncation, with the
  same point and the same paths.
* `Published3.Links.RightAdjointArrow.hasRightAdjointArr_iff`: the two conditions agree.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open FusionFieldTheory.Dualizable (arr pairPins)

namespace Published3.Links.RightAdjointArrow

variable {X : NUpleSimplicialSpace.{0} 2}

/-- Operators of a space compose on points. -/
theorem map_map_apply {K L M : Fin 2 → SimplexCategory} (f : K ⟶ L) (g : L ⟶ M)
    (z : (X.obj (op M)) _⦋0⦌) :
    (X.map f.op).app (op ⦋0⦌) ((X.map g.op).app (op ⦋0⦌) z) =
      (X.map (f ≫ g).op).app (op ⦋0⦌) z :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X f g) (op ⦋0⦌)) z).symm

/-- The index of the arrows of the truncation, as the index of the arrows with no second
direction. -/
def truncIndex (a : SimplexCategory) :
    (appendZeroFunctor 1 1).obj ((consFunctor 0).obj (a, zeroIndex 0)) ⟶
      (consFunctor 1).obj (a, zeroIndex 1) :=
  fun j => match j with
    | ⟨0, _⟩ => 𝟙 a
    | ⟨1, _⟩ => 𝟙 ⦋0⦌

/-- The indices are natural in the first entry. -/
theorem truncIndex_naturality {a b : SimplexCategory} (θ : a ⟶ b) :
    truncIndex a ≫ (consFunctor 1).map (Prod.mkHom θ (𝟙 (zeroIndex 1))) =
      (appendZeroFunctor 1 1).map
        ((consFunctor 0).map (Prod.mkHom θ (𝟙 (zeroIndex 0)))) ≫ truncIndex b :=
  funext fun j => match j with
    | ⟨0, _⟩ => (Category.id_comp θ).trans (Category.comp_id θ).symm
    | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The arrows of `X` between two objects, as arrows of the truncation: the same points with the
same paths from their ends. -/
noncomputable def truncArrows (u v : X.Obj) :
    (X.homSpace u v).obj (op (zeroIndex 1)) ⟶
      (((truncation 1 1).obj X).homSpace (toTruncObj X u) (toTruncObj X v)).obj
        (op (zeroIndex 0)) :=
  hoPullback.map
    (f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1)))
    (g := (lift (X.objPoint u) (X.objPoint v)).app (op (zeroIndex 1)))
    (f' := (lift (((truncation 1 1).obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (((truncation 1 1).obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op (zeroIndex 0)))
    (g' := (lift (((truncation 1 1).obj X).objPoint (toTruncObj X u))
      (((truncation 1 1).obj X).objPoint (toTruncObj X v))).app (op (zeroIndex 0)))
    (X.map (truncIndex ⦋1⦌).op) (𝟙 _)
    (X.map (truncIndex ⦋0⦌).op ⊗ₘ X.map (truncIndex ⦋0⦌).op)
    (by
      have h := fun θ : ⦋0⦌ ⟶ ⦋1⦌ => ((mapOp_comp X _ _).symm.trans
        (congrArg (fun t => X.map t.op) (truncIndex_naturality θ))).trans (mapOp_comp X _ _)
      exact CartesianMonoidalCategory.hom_ext _ _ (h (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
        (h (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
    (by
      have h : ∀ w : X.Obj, (X.objPoint w).app (op (zeroIndex 1)) ≫ X.map (truncIndex ⦋0⦌).op =
          (((truncation 1 1).obj X).objPoint (toTruncObj X w)).app (op (zeroIndex 0)) := by
        intro w
        refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
        refine (map_map_apply _ _ _).trans (Eq.trans ?_ (map_map_apply _ _ _).symm)
        exact congrArg (fun t : _ ⟶ zeroIndex 2 => (X.map t.op).app (op ⦋0⦌) w)
          (hom_zeroIndex_ext _ _)
      exact CartesianMonoidalCategory.hom_ext _ _ (h u) (h v))

/-- The arrows of `X` between two objects are all the arrows of the truncation between them. -/
theorem isIso_truncArrows (u v : X.Obj) : IsIso (truncArrows u v) := by
  have h : ∀ a, IsIso (truncIndex a) := fun a =>
    ⟨levelRelabel a, funext fun j => match j with
        | ⟨0, _⟩ => Category.id_comp (𝟙 a)
        | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _,
      funext fun j => match j with
        | ⟨0, _⟩ => Category.comp_id (𝟙 a)
        | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩
  have h' : ∀ a, IsIso (X.map (truncIndex a).op) := fun a => by
    have := h a
    infer_instance
  have h₀ : IsIso (X.map (truncIndex ⦋0⦌).op ⊗ₘ X.map (truncIndex ⦋0⦌).op) :=
    have := h' ⦋0⦌
    inferInstance
  exact @hoPullback.isIso_map _ _ _ _ _ _ _ _ _ _ _ _ _ (h' ⦋1⦌) inferInstance h₀ _ _

/-- An arrow of `X`, as an arrow of the truncation. -/
noncomputable def truncArrow {u v : X.Obj} (d : (X.homSpace u v).Obj) :
    (((truncation 1 1).obj X).homSpace (toTruncObj X u) (toTruncObj X v)).Obj :=
  (truncArrows u v).app (op ⦋0⦌) d

/-- A level of arrows, read in the truncation, is the same level of the cells. -/
theorem map_truncIndex_comp (a : SimplexCategory) :
    X.map (truncIndex a).op ≫ (cellsColumnIso X).inv.app (op a) =
      (X.curry.obj (op a)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
        (FusionFieldTheory.Dualizable.placeInv X (op a)).app (op ⦋0⦌) := by
  have e : (cellsIndexIso a).hom ≫ truncIndex a = cellPlaceInv (n := 0) a ⦋0⦌ ≫
      (consFunctor 1).map (Prod.mkHom (𝟙 a) (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) :=
    funext fun j => match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  exact ((mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) e)).trans (mapOp_comp X _ _)

/-- The 1-morphism of an arrow lies over the arrow of the truncation. -/
theorem edge_arr (hX : IsCompleteNFoldSegal X) (H : HasCompleteCells X) {u v : X.Obj}
    (d : (X.homSpace u v).Obj) :
    (arr (n := 0) hX d).edge = (homArr H (truncArrow d)).edge := by
  let τ : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ zeroIndex 1 := toZero _
  have key : (truncArrows u v ≫ mapSpace.map (cellsColumnIso X).inv _ _ ≫
      arrowPins (cellPoint (toTruncObj X u)) (cellPoint (toTruncObj X v))) =
      (X.homSpace u v).map τ.op ≫ (pairPins X u v).app (op ⦋0⦌) := by
    simp only [truncArrows, arrowPins, mapSpace.map, pairPins, hoPullbackFunctor.map]
    refine hoPullback_map_chain_eq (k₁ := (NatTrans.naturality _ _).symm)
      (k₂ := (NatTrans.naturality _ _).symm) ?_ ?_ ?_
    · exact (congrArg (X.map (truncIndex ⦋1⦌).op ≫ ·) (Category.comp_id _)).trans
        (map_truncIndex_comp ⦋1⦌)
    · have h : ∀ w : X.Obj, Noncompact.cellPoint (toTruncObj X w) =
          FusionFieldTheory.Dualizable.objMark X w := fun w =>
        (map_map_apply _ _ _).trans ((map_map_apply _ _ _).trans
          (congrArg (fun t : _ ⟶ zeroIndex 2 => (X.map t.op).app (op ⦋0⦌) w)
            (hom_zeroIndex_ext _ _)))
      refine vertexPower.hom_ext (a := op ⦋1⦌) fun i => ?_
      match i with
      | (0 : Fin 2) => exact congrArg SSet.const (h u)
      | (1 : Fin 2) => exact congrArg SSet.const (h v)
    · refine vertexPower.hom_ext (a := op ⦋1⦌) fun i => ?_
      match i with
      | (0 : Fin 2) => exact congrArg (fst _ _ ≫ ·) (map_truncIndex_comp ⦋0⦌)
      | (1 : Fin 2) => exact congrArg (snd _ _ ≫ ·) (map_truncIndex_comp ⦋0⦌)
  exact congrArg (fun k => k.app (op ⦋0⦌) d) key.symm

/-- The cells of a complete 2-fold Segal space are complete. -/
theorem hasCompleteCells_of_isComplete (hX : IsCompleteNFoldSegal X) : HasCompleteCells X :=
  ⟨fun a => CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) a,
    fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b⟩

/-- The 1-morphism of an arrow has the class of the arrow of the truncation. -/
theorem reads_arr (hX : IsCompleteNFoldSegal X) (H : HasCompleteCells X) {u v : X.Obj}
    (d : (X.homSpace u v).Obj) :
    Reads H (A := hoCat.mk (toTruncObj X u)) (B := hoCat.mk (toTruncObj X v))
      (arr (n := 0) hX d) (hoCat.homMk (truncArrow d)) := by
  have key : ∀ {a b a' b' : H.Bicat} (F : a ⟶ b) (F' : a' ⟶ b'), F.edge = F'.edge →
      Reads H (A := hoCat.mk (toTruncObj X u)) (B := hoCat.mk (toTruncObj X v)) F'
        (hoCat.homMk (truncArrow d)) →
      Reads H (A := hoCat.mk (toTruncObj X u)) (B := hoCat.mk (toTruncObj X v)) F
        (hoCat.homMk (truncArrow d)) := by
    rintro ⟨a⟩ ⟨b⟩ ⟨a'⟩ ⟨b'⟩ ⟨e, hs, ht⟩ ⟨e', hs', ht'⟩ rfl h
    obtain rfl : a = a' := hs.symm.trans hs'
    obtain rfl : b = b' := ht.symm.trans ht'
    exact h
  exact key _ _ (edge_arr hX H d) (reads_homArr H (truncArrow d))

/-- **Right adjoint arrows.**  For arrows `d` and `g` in opposite directions between two objects of
a complete 2-fold Segal space, the 1-morphism of `g` is right adjoint to that of `d` in the homotopy
bicategory of the cells exactly when `g` is right adjoint to `d` with fixed ends. -/
theorem hasRightAdjointArr_iff (hX : IsCompleteNFoldSegal X) {u v : X.Obj}
    (d : (X.homSpace u v).Obj) (g : (X.homSpace v u).Obj) :
    FusionFieldTheory.Extension.HasRightAdjointArr hX d g ↔
      IsRightAdjointArrow X (truncArrow d) (truncArrow g) := by
  have H := hasCompleteCells_of_isComplete hX
  exact ⟨fun h => (isRightAdjointArrow_iff H _ _).2
      ⟨_, _, _, _, reads_arr hX H d, reads_arr hX H g, h⟩,
    fun h => ((isRightAdjointArrow_iff H _ _).1 h).nonempty_adjunction (reads_arr hX H d)
      (reads_arr hX H g)⟩

end Published3.Links.RightAdjointArrow
