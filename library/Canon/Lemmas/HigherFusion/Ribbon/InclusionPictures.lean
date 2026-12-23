/-
Inclusions of boxes as framed pictures.
-/
import Canon.HigherFusion.Ribbon.Picture

/-!
# Inclusions of boxes as framed pictures

The inclusion of a cell in one with more intervals, over an operator on the parameters, is a tube
whose map is the identity of space.  With the constant frame it is a framed picture.

## Main definitions

* `HigherFusion.inclusionPicture`: the framed picture of an inclusion.
-/

open scoped Matrix

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

/-- The framed picture of an inclusion of cells: the inclusion tube, the rotation `1` and the
constant frame. -/
def inclusionPicture (J K : Cell) (param : Fin (J.dim + 1) →o Fin (K.dim + 1))
    (hbox : ∀ x, x ∈ boxFamily J.I → (x.1, ExtSimplex.map param x.2) ∈ boxFamily K.I)
    (hslab : ∀ i x, J.InSlab i x → K.InSlab i (x.1, ExtSimplex.map param x.2)) :
    FramedPictureCell.mk J ⟶ FramedPictureCell.mk K :=
  ⟨⟨(TubeMap.inclusion J K param hbox hslab, 1,
      (TubeMap.inclusion J K param hbox hslab).U.indicator 1), by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
    · rw [Set.indicator_of_notMem hx]
      rfl
    · exact (continuousOn_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ))).congr fun p hp =>
        congrFun (Set.indicator_of_mem hp.1 _) p.2
    · rw [Set.indicator_of_mem hx]
      exact (TubeMap.spaceJacobian_indicator_fst
        (TubeMap.inclusion J K param hbox hslab).isOpen hx).symm
    · rw [Set.indicator_of_mem hx]
      simp
    · rw [Set.indicator_of_mem hx]
      rfl⟩, rfl⟩

end HigherFusion
