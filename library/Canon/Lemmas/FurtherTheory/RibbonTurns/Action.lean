/-
The action of paths of rotations on graphical calculi.
-/
import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.FurtherTheory.RibbonTurns.Basic
import Canon.Lemmas.HigherCat.CoherentReindexEquivalence

/-!
# The action on calculi

A path of rotations from the identity turns every framed picture at both ends: an automorphism of
the category of framed pictures that fixes the operators of cells, and this is an action of the
group of such paths.  So it turns the diagrams on framed pictures without changing their values on
cells.

## Main definitions and results

* `FurtherTheory.RibbonTurns.turnFramed`: the automorphism of framed pictures.
* `FurtherTheory.RibbonTurns.toFramed_comp_turnFramed`: it fixes the operators of cells.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

/-- The paths of rotations from the identity, under pointwise multiplication. -/
def framePaths : Subgroup C(unitInterval, Matrix.rotationGroup 3) where
  carrier := {q | q 0 = 1}
  mul_mem' {p q} hp hq := by
    change p 0 * q 0 = 1
    rw [hp, hq, mul_one]
  one_mem' := rfl
  inv_mem' {p} hp := by
    change (p 0)⁻¹ = 1
    rw [hp, inv_one]

/-- A path of rotations as a constant family of turns. -/
def pathTurn (q : framePaths) (l : ℕ) : turns l :=
  constantTurn q.1 q.2 l

/-- A product of paths gives the product of the turns. -/
theorem pathTurn_mul (q r : framePaths) (l : ℕ) :
    pathTurn (q * r) l = pathTurn q l * pathTurn r l :=
  rfl

/-- The constant path gives the trivial turn. -/
theorem pathTurn_one (l : ℕ) : pathTurn 1 l = 1 :=
  rfl

variable {J K N : Cell}

/-- A picture turned at both ends along one path. -/
theorem conjugatePicture_pathTurn (g : Picture J K) (q : framePaths) :
    conjugatePicture g (pathTurn q K.dim) =
      (turnPicture J (pathTurn q J.dim)⁻¹).comp (g.comp (turnPicture K (pathTurn q K.dim))) :=
  rfl

/-- Turning by one path commutes with composition. -/
theorem conjugatePicture_comp (g : Picture J K) (g' : Picture K N) (q : framePaths) :
    conjugatePicture (g.comp g') (pathTurn q N.dim) =
      (conjugatePicture g (pathTurn q K.dim)).comp (conjugatePicture g' (pathTurn q N.dim)) := by
  rw [conjugatePicture_pathTurn, conjugatePicture_pathTurn, conjugatePicture_pathTurn]
  simp only [Picture.comp_assoc]
  congr 2
  rw [← Picture.comp_assoc (turnPicture K (pathTurn q K.dim)), turnPicture_comp_inv,
    Picture.id_comp]

/-- Turning by one path keeps the identities. -/
theorem conjugatePicture_id (J : Cell) (q : framePaths) :
    conjugatePicture (Picture.id J) (pathTurn q J.dim) = Picture.id J := by
  rw [conjugatePicture_pathTurn, Picture.id_comp, turnPicture_inv_comp]

/-- Turning by a product of paths is turning by the factors. -/
theorem conjugatePicture_mul (g : Picture J K) (q r : framePaths) :
    conjugatePicture g (pathTurn (q * r) K.dim) =
      conjugatePicture (conjugatePicture g (pathTurn r K.dim)) (pathTurn q K.dim) := by
  rw [conjugatePicture_pathTurn, conjugatePicture_pathTurn, conjugatePicture_pathTurn,
    pathTurn_mul, pathTurn_mul, mul_inv_rev, ← turnPicture_comp, ← turnPicture_comp]
  simp only [Picture.comp_assoc]

/-- Turning by the constant path changes nothing. -/
theorem conjugatePicture_one (g : Picture J K) : conjugatePicture g (pathTurn 1 K.dim) = g := by
  rw [conjugatePicture_pathTurn, pathTurn_one, pathTurn_one, inv_one, turnPicture_one,
    turnPicture_one, Picture.id_comp, Picture.comp_id]

/-- Turning fixes the picture of an operator of cells. -/
theorem conjugatePicture_operator (e : CellOperator J K) (q : framePaths) :
    conjugatePicture (CellOperator.picture e) (pathTurn q K.dim) = CellOperator.picture e := by
  set g := CellOperator.picture e
  have ht : (conjugatePicture g (pathTurn q K.dim)).tube = g.tube := by
    rw [conjugatePicture, tube_turn_comp, tube_comp_turn]
  refine picture_ext ht (rot_conjugatePicture g rfl _) fun x hx t => ?_
  rw [ht] at hx
  have hx' : x ∈ (g.comp (turnPicture K (pathTurn q K.dim))).tube.U := by
    rw [tube_comp_turn]
    exact hx
  rw [conjugatePicture, frame_turn_comp _ _ hx', frame_comp_turn _ _ hx]
  have h1 : g.frame x t = 1 := congrFun (Set.indicator_of_mem hx _) t
  rw [h1, mul_one]
  change rotationMatrix (q.1 t * (q.1 t)⁻¹) = 1
  rw [mul_inv_cancel]
  rfl

/-- The automorphism of framed pictures that turns the frames at both ends along a path. -/
def turnFramed (q : framePaths) : FramedPictureCell ⥤ FramedPictureCell where
  obj J := J
  map {_ K} g := ⟨conjugatePicture g.1 (pathTurn q K.cell.dim), rot_conjugatePicture g.1 g.2 _⟩
  map_id J := Subtype.ext (conjugatePicture_id J.cell q)
  map_comp g g' := Subtype.ext (conjugatePicture_comp g.1 g'.1 q)

/-- Turning by the constant path is the identity. -/
theorem turnFramed_one : turnFramed 1 = 𝟭 FramedPictureCell :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun J K g => by
    refine Subtype.ext ?_
    change conjugatePicture g.1 (pathTurn 1 K.cell.dim) =
      (Picture.id J.cell).comp (g.1.comp (Picture.id K.cell))
    rw [Picture.id_comp, Picture.comp_id]
    exact conjugatePicture_one g.1

/-- Turning by a product is turning by the factors. -/
theorem turnFramed_mul (q r : framePaths) :
    turnFramed (q * r) = turnFramed r ⋙ turnFramed q :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun J K g => by
    refine Subtype.ext ?_
    change conjugatePicture g.1 (pathTurn (q * r) K.cell.dim) = (Picture.id J.cell).comp
      ((conjugatePicture (conjugatePicture g.1 (pathTurn r K.cell.dim))
        (pathTurn q K.cell.dim)).comp (Picture.id K.cell))
    rw [Picture.id_comp, Picture.comp_id]
    exact conjugatePicture_mul g.1 q r

/-- Turning fixes the operators of cells, whose frames are constant. -/
theorem toFramed_comp_turnFramed (q : framePaths) :
    BoxCell.toFramed ⋙ turnFramed q = BoxCell.toFramed := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun J K e => Subtype.ext ?_
  change conjugatePicture (CellOperator.picture (J := J.cell) (K := K.cell) e)
      (pathTurn q K.cell.dim) =
    (Picture.id J.cell).comp ((CellOperator.picture (J := J.cell) (K := K.cell) e).comp
      (Picture.id K.cell))
  rw [Picture.id_comp, Picture.comp_id]
  exact conjugatePicture_operator e q

end FurtherTheory.RibbonTurns

end
