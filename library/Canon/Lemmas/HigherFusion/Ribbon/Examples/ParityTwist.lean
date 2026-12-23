import Canon.Lemmas.HigherFusion.Ribbon.Delooping.PathValue
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParityExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.TurnLift

/-!
# The full turn of lines with a parity

Around the full turn the lift of a frame to unit quaternions changes its sign, whatever the frame
it starts from.  So the two paths of the full turn at a value differ, read in lines with a parity,
by the parity of the value, and the truncation has the parity as its twist.

## Main results

* `HigherFusion.ParityExample.gridValue_map_endHom`: the paths at the two ends differ by the twist.
* `HigherFusion.ParityExample.exists_ribbon_truncationComparisons`: the induced ribbon structure.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open HigherFusion.RotationLift HigherFusion.ParityGrid

noncomputable section

namespace HigherFusion.ParityExample

/-- The morphisms of equalities have no sign. -/
theorem eqToHom_sign {x y : ParityLine} (h : x = y) : (eqToHom h).1 = 0 := by
  subst h
  rfl

/-- The chain of the operator at an end of the interval. -/
abbrev endChain (v : Fin 2) : ComposableArrows BoxCellᵒᵖ 1 :=
  ComposableArrows.mk₁ (squareVertexOperator v).op

/-- The comparison at an end of the interval, as a morphism of grids. -/
def endMorphism (x : Value (PictureCell.mk (squareCell 1))) (v : Fin 2) :=
  (compareValue (endChain v)).map
    ((𝟙 x, homOfLE (Fin.zero_le 1)) : (x, (0 : Fin 2)) ⟶ (x, 1))

/-- The sign at an end is that of the restriction times the parity. -/
theorem endMorphism_value (x : Value (PictureCell.mk (squareCell 1))) (v : Fin 2)
    (t : Fin 1) :
    ((gridDiagram.value t (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
        (endMorphism x v)).1 =
      shift (fun _ : Fin 1 => v) x.frame *
        ((gridDiagram.value t (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj
          ((compareValue (endChain v)).obj (x, 0))).deg := by
  have e₀ : chainSign (endChain v) 0 x = 0 := by
    have := shift_comp id id x.frame
    rw [show carry id x.frame = x.frame from
      ContinuousMap.ext fun s => congrArg x.frame (ExtSimplex.map_id s)] at this
    exact left_eq_add.1 this
  let β := ((gridDiagram.value t (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj
    ((compareValue (endChain v)).obj (x, 0))).deg
  change (0 : ZMod 2) + (chainSign (endChain v) 0 x + chainSign (endChain v) 1 x).val • β =
    chainSign (endChain v) 1 x * β
  rw [e₀, zero_add, zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val]

variable (a : (ribbon.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)

/-- The value over the interval. -/
def turnedValue : Value (PictureCell.mk (squareCell 1)) :=
  (restrict fullTurnPicture).obj ((a : ComposableArrows (Value _) 0).obj 0)

/-- **The morphism at an end, read in lines with a parity.** -/
theorem gridValue_map_endHom (v : Fin 2) :
    ((gridValue ParityLine).map (ribbon.endHom a v)).1 =
      shift (fun _ : Fin 1 => v) (turnedValue a).frame *
        ((gridValue ParityLine).obj (ribbon.objectClass a)).deg := by
  let w := endMorphism (turnedValue a) v
  let K := ((gridDiagram ParityLine).map
    (eqToHom RotatedPictureExtension.toIndex_squareBox.symm).op).toFunctor
  let L := ((gridDiagram ParityLine).map ((consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌)
    ((consFunctor 1).map (Prod.mkHom (𝟙 ⦋1⦌)
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))))).op).toFunctor
  obtain ⟨p, q, h⟩ := exists_gridValue_map_homOfPath_eq ParityLine (ribbon.endPath a v)
    (ribbon.intervalVertex_zero_endPath a v) (ribbon.intervalVertex_one_endPath a v)
    (L.map (K.map w)) (by
      refine ComposableArrows.ext₁ rfl rfl
        (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm)
      refine congrArg (fun u : (turnedValue a, (0 : Fin 2)) ⟶ (turnedValue a, 1) =>
        L.map (K.map ((compareValue (endChain v)).map u))) (Prod.ext ?_ (Subsingleton.elim _ _))
      exact (congrArg (restrict fullTurnPicture).map
        ((a : ComposableArrows (Value _) 0).map_id 0)).trans
        ((restrict fullTurnPicture).map_id _))
  let P : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶
      BoxCell.toIndex.obj (squareBox 0) := eqToHom RotatedPictureExtension.toIndex_squareBox.symm
  let j : Fin 1 :=
    (P 2).toOrderHom ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) 0).toOrderHom 0)
  have h₀ : P 0 = 𝟙 ⦋1⦌ := eq_of_heq (eqToHom_place_heq _ 0)
  have h₁ : P 1 = 𝟙 ⦋1⦌ := eq_of_heq (eqToHom_place_heq _ 1)
  let x₀ := (compareValue (endChain v)).obj (turnedValue a, (0 : Fin 2))
  let x₁ := (compareValue (endChain v)).obj (turnedValue a, (1 : Fin 2))
  have p' := p.trans (value_restrict_id_obj h₀ h₁ x₀.of j)
  have q' := q.trans (value_restrict_id_obj h₀ h₁ x₁.of j)
  have hw := (conj_eqToHom_iff_heq _ _ p' q').2 (((conj_eqToHom_iff_heq _ _ p q).1 h).trans
    (value_restrict_id_heq h₀ h₁ w.iso.hom j))
  have hd := (congrArg ParityLine.deg p').symm.trans
    ((gridValue ParityLine).map (ribbon.endHom a v)).2
  refine (congrArg Subtype.val hw).trans ?_
  change (eqToHom p').1 + (_ + (eqToHom q'.symm).1) = _
  rw [eqToHom_sign, eqToHom_sign, zero_add, add_zero]
  exact (endMorphism_value (turnedValue a) v 0).trans
    (congrArg (shift (fun _ : Fin 1 => v) (turnedValue a).frame * ·) hd)

/-- **The full turn is the parity.** -/
theorem gridValue_endHom_comp_twist :
    (gridValue ParityLine).map (ribbon.endHom a 0) ≫
        ParityLine.twist.hom.app ((gridValue ParityLine).obj (ribbon.objectClass a)) =
      (gridValue ParityLine).map (ribbon.endHom a 1) := by
  refine ParityLine.hom_ext ?_
  refine (congrArg (· + ((gridValue ParityLine).obj (ribbon.objectClass a)).deg)
    (gridValue_map_endHom a 0)).trans (Eq.trans ?_ (gridValue_map_endHom a 1).symm)
  exact ((congrArg (· * ((gridValue ParityLine).obj (ribbon.objectClass a)).deg)
    (shift_turned (Picture.tube fullTurnPicture).param
      ((a : ComposableArrows (Value _) 0).obj 0).frame)).trans
        ((add_mul _ _ _).trans (congrArg _ (one_mul _)))).symm

/-- **The truncation has the parity as its twist: a ribbon structure that is not trivial.** -/
theorem exists_ribbon_truncationComparisons :
    ∃ (_ : MonoidalCategory (BraidedTruncation ribbon.Y))
      (_ : BraidedCategory (BraidedTruncation ribbon.Y))
      (_ : RigidCategory (BraidedTruncation ribbon.Y))
      (θ : 𝟭 (BraidedTruncation ribbon.Y) ≅ 𝟭 (BraidedTruncation ribbon.Y)),
      Nonempty (ribbon.FullTurnTwistComparisons θ) ∧ TensorCat.IsRibbon θ ∧ θ ≠ Iso.refl _ := by
  obtain ⟨m, b, r, θ, hG, F, hF, -, hθ, hp, -, -, ⟨hc⟩⟩ :=
    exists_ribbon_gridValue ParityLine ParityLine.twist ParityLine.isRibbon_twist
  let : MonoidalCategory (BraidedTruncation ribbon.Y) := m
  let : BraidedCategory (BraidedTruncation ribbon.Y) := b
  refine ⟨m, b, r, θ, ⟨⟨hc, fun a => (gridValue ParityLine).map_injective ?_⟩⟩, hθ, fun h => ?_⟩
  · exact ((gridValue ParityLine).map_comp _ _).trans
      ((congrArg (_ ≫ ·) (hp _)).trans (gridValue_endHom_comp_twist a))
  · let X := (gridValue ParityLine).objPreimage ⟨1⟩
    let i := (gridValue ParityLine).objObjPreimageIso ⟨1⟩
    have e := congrArg Subtype.val ((hp X).symm.trans (congrArg (gridValue ParityLine).map
      (congrArg (fun φ => φ.hom.app X) h)))
    have hX : ((gridValue ParityLine).obj X).deg = 1 := i.hom.2
    refine absurd (e.trans (congrArg Subtype.val ((gridValue ParityLine).map_id X))) ?_
    change ((gridValue ParityLine).obj X).deg ≠ 0
    rw [hX]
    decide

end HigherFusion.ParityExample

end
