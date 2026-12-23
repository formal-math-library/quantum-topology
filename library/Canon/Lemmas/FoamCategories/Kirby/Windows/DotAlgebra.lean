/-
Two dots at boundary points of a stage.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Two dots on a stage

The dots at two boundary points of a shifted complex commute, and two dots at one point vanish.

## Main results

* `FoamCat.stageDot_comm`: dots at boundary points of a stage commute.
* `FoamCat.stageDot_self`: two dots at one point vanish.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

universe v u u₁

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u₁} [Category.{v} D]
  [Preadditive D] {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- On formal sums transformations compose summand by summand. -/
theorem matNatTrans_comp (α : F ⟶ G) (β : G ⟶ H) (M : Mat_ C) :
    (matNatTrans α).app M ≫ (matNatTrans β).app M = (matNatTrans (α ≫ β)).app M := by
  funext i j
  refine (Mat_.comp_apply _ _ _ _).trans ?_
  change ∑ w, (F.map ((𝟙 M : M ⟶ M) i w) ≫ α.app (M.X w)) ≫
      G.map ((𝟙 M : M ⟶ M) w j) ≫ β.app (M.X j) =
    F.map ((𝟙 M : M ⟶ M) i j) ≫ (α ≫ β).app (M.X j)
  refine (Fintype.sum_eq_single j fun w hw => ?_).trans ?_
  · rw [Mat_.id_apply_of_ne M w j hw, G.map_zero, Limits.zero_comp, Limits.comp_zero]
  · erw [Mat_.id_apply_self, G.map_id, Category.id_comp, Category.assoc]
    rfl

variable {k : Type} [CommRing k] {n b : ℕ}

/-- Dots at boundary points commute. -/
theorem boundaryDot_comm (x y : Fin n) (q : ℤ) :
    boundaryDot k x q ≫ boundaryDot k y (q + 2) = boundaryDot k y q ≫ boundaryDot k x (q + 2) :=
  NatTrans.ext (funext fun _ => WideSubcategory.hom_ext _ (homMk_dotAt_comp k x _))

/-- Two dots at one boundary point vanish. -/
theorem boundaryDot_self (x : Fin n) (q : ℤ) (P : ShiftedDotted k n) :
    (boundaryDot k x q ≫ boundaryDot k x (q + 2)).app P = 0 := by
  refine WideSubcategory.hom_ext _ ?_
  change Cob3Dotl.homMk k (dotAt P.smoothing (Sum.inl x)) ≫
    Cob3Dotl.homMk k (dotAt P.smoothing (Sum.inl x)) = 0
  rw [Cob3Dotl.homMk_comp, comp_dotAt]
  refine Cob3Dotl.homMk_eq_zero_of_two_le_dots k _ (Sum.inl x) ?_
  simp [dotAt, DottedCobordism.addDots, topPort]

/-- Dots on a shifted complex commute. -/
theorem shiftDot_comm (X : TangleKom k (n + b)) (x y : Fin (n + b)) (h q : ℤ) :
    shiftDot X x h q ≫ shiftDot X y h (q + 2) = shiftDot X y h q ≫ shiftDot X x h (q + 2) := by
  simp only [shiftDot]
  refine (toHtpy.map_comp _ _).symm.trans ((congrArg toHtpy.map ?_).trans (toHtpy.map_comp _ _))
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  refine (matNatTrans_comp _ _ _).trans (Eq.trans ?_ (matNatTrans_comp _ _ _).symm)
  rw [boundaryDot_comm]

/-- Two dots at one point of a shifted complex vanish. -/
theorem shiftDot_self (X : TangleKom k (n + b)) (x : Fin (n + b)) (h q : ℤ) :
    shiftDot X x h q ≫ shiftDot X x h (q + 2) = 0 := by
  simp only [shiftDot]
  refine (toHtpy.map_comp _ _).symm.trans ((congrArg toHtpy.map ?_).trans (toHtpy.map_zero _ _))
  refine HomologicalComplex.hom_ext _ _ fun r => (matNatTrans_comp _ _ _).trans ?_
  funext i j
  exact (congrArg (_ ≫ ·) (boundaryDot_self x q _)).trans Limits.comp_zero

variable {w : List PlanarPiece} {hw : wordAfter n w = b}

/-- **Dots at boundary points of a stage commute.** -/
theorem stageDot_comm (h q : ℤ) (x y : Fin (n + b)) :
    stageDot (k := k) h q w hw x ≫ stageDot h (q + 2) w hw y =
      stageDot h q w hw y ≫ stageDot h (q + 2) w hw x := by
  simp only [stageDot, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% shiftDot_comm (castTop hw (wordComplex k n w)) x y h q]

/-- **Two dots at one point of a stage vanish.** -/
theorem stageDot_self (h q : ℤ) (x : Fin (n + b)) :
    stageDot (k := k) h q w hw x ≫ stageDot h (q + 2) w hw x = 0 := by
  simp only [stageDot, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% shiftDot_self (castTop hw (wordComplex k n w)) x h q]
  simp

end FoamCat

end
