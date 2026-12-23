import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells

/-!
# The laws of the two actions on the endomorphisms of a 1-morphism

The endomorphisms of the units of the source and of the target of a 1-morphism `x` act on the
endomorphisms of `x` by tensoring, and the interchange moves their values past all endomorphisms of
`x`.  These exchanges are half-braidings: natural, multiplicative in both arguments, and on the
values of the same action they are the image of the braiding or of its reverse.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory HigherFusion LinearTwoCat
open ShortProofs.HigherFusion.WittBimodule FurtherProofs.MultifusionClassification

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- The exchange of the right action is natural. -/
theorem swapRight_natural {x y : D.hom i j} (z : D.EndUnit i) {f f' : x ⟶ y} (η : f ⟶ f') :
    SquareComm (D.swapRight z f) (D.swapRight z f') η η := by
  have h : SquareComm (D.interchange z f) (D.interchange z f') (((D.left (D.unit i)).map x y).map η)
    (((D.left (D.unit i)).map x y).map η) := D.interchange_natural_right z η
  apply eq_of_cell
  simpa using congrArg cell h

theorem legsComm_swapRight {b b' : D.EndUnit i} (θ : b ⟶ b') {a a' : D.hom i j} (f : a ⟶ a') :
    LegsComm (D.swapRight b f) (D.swapRight b' f) ((D.actRight a).map θ)
      ((D.actRight a').map θ) := by
  apply eq_of_cell
  simpa using congrArg cell (D.interchange_natural_left θ f)

theorem ε_actLeft (x : D.hom i j) : ∃ h, Functor.LaxMonoidal.ε (D.actLeft x) = eqToHom h :=
  ⟨((congrArg (castEnd (D.tensor_unit x)).obj ((D.left x).map_id (D.unit j))).trans
    (castEnd_id _)).symm, rfl⟩

theorem μ_actLeft (x : D.hom i j) (z z' : D.EndUnit j) :
    Functor.LaxMonoidal.μ (D.actLeft x) z z' = eqToHom (D.actLeft_comp x z z').symm := rfl

theorem ε_actRight (x : D.hom i j) : ∃ h, Functor.LaxMonoidal.ε (D.actRight x) = eqToHom h :=
  ⟨((congrArg (castEnd (D.unit_tensor x)).obj ((D.right x).map_id (D.unit i))).trans
    (castEnd_id _)).symm, rfl⟩

theorem μ_actRight (x : D.hom i j) (z z' : D.EndUnit i) :
    Functor.LaxMonoidal.μ (D.actRight x) z z' = eqToHom (D.actRight_comp x z z').symm := rfl

/-- The action is compatible with the half-braidings at the unit. -/
theorem ε_actLeft_comm (x : D.hom i j) (f : x ⟶ x) :
    Bicategory.whiskerRight (Functor.LaxMonoidal.ε (D.actLeft x)) f ≫
        (D.swapLeft (𝟙 (D.unit j)) f).hom =
      ((Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv) ≫
        Bicategory.whiskerLeft f (Functor.LaxMonoidal.ε (D.actLeft x)) := by
  obtain ⟨h, h'⟩ := D.ε_actLeft x
  apply eq_of_cell
  rw [h', Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, cell_eqToHom_comp,
    cell_comp_eqToHom]
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

theorem μ_actLeft_comm (x : D.hom i j) (z z' : D.EndUnit j) (f : x ⟶ x) :
    Bicategory.whiskerRight (Functor.LaxMonoidal.μ (D.actLeft x) z z') f ≫
        (D.swapLeft (z ≫ z') f).hom =
      (sqVPaste (D.swapLeft z f) (D.swapLeft z' f)).hom ≫
        Bicategory.whiskerLeft f (Functor.LaxMonoidal.μ (D.actLeft x) z z') := by
  apply eq_of_cell
  rw [μ_actLeft, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, cell_eqToHom_comp,
    cell_comp_eqToHom]
  simp [sqVPaste, crossInv_comp_right]

/-- The action is compatible with the half-braidings at the unit. -/
theorem ε_actRight_comm (x : D.hom i j) (f : x ⟶ x) :
    Bicategory.whiskerRight (Functor.LaxMonoidal.ε (D.actRight x)) f ≫
        (D.swapRight (𝟙 (D.unit i)) f).hom =
      ((Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv) ≫
        Bicategory.whiskerLeft f (Functor.LaxMonoidal.ε (D.actRight x)) := by
  obtain ⟨h, h'⟩ := D.ε_actRight x
  apply eq_of_cell
  rw [h', Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, cell_eqToHom_comp,
    cell_comp_eqToHom]
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

theorem μ_actRight_comm (x : D.hom i j) (z z' : D.EndUnit i) (f : x ⟶ x) :
    Bicategory.whiskerRight (Functor.LaxMonoidal.μ (D.actRight x) z z') f ≫
        (D.swapRight (z ≫ z') f).hom =
      (sqVPaste (D.swapRight z f) (D.swapRight z' f)).hom ≫
        Bicategory.whiskerLeft f (Functor.LaxMonoidal.μ (D.actRight x) z z') := by
  apply eq_of_cell
  rw [μ_actRight, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    cell_eqToHom_comp, cell_comp_eqToHom]
  simp [sqVPaste, cross_comp_left]

/-- The braiding of endomorphisms of a unit, without its ends. -/
theorem cell_braiding_hom {i : ι} (z z' : D.EndUnit i) :
    cell (f := z ≫ z') (g := z' ≫ z) (β_ z z').hom = crossInv D (arr z') (arr z) := by
  refine cell_eq_of_heq ?_ ?_ ((D.grayMonoid i).endUnitBraiding_inv z' z)
  · simp
  · simp

/-- The inverse braiding of endomorphisms of a unit, without its ends. -/
theorem cell_braiding_inv {i : ι} (z z' : D.EndUnit i) :
    cell (f := z' ≫ z) (g := z ≫ z') (β_ z z').inv = cross D (arr z') (arr z) := by
  refine cell_eq_of_heq ?_ ?_ ((D.grayMonoid i).endUnitBraiding_hom z' z)
  · simp
  · simp

theorem actLeft_braiding (x : D.hom i j) (z z' : D.EndUnit j) :
    Functor.LaxMonoidal.μ (D.actLeft x) z z' ≫ (D.actLeft x).map (β_ z z').hom =
      (D.swapLeft z ((D.actLeft x).obj z')).hom ≫ Functor.LaxMonoidal.μ (D.actLeft x) z' z := by
  apply eq_of_cell
  rw [μ_actLeft, μ_actLeft, cell_eqToHom_comp, cell_comp_eqToHom]
  refine Eq.trans ?_ ((congrArg (leftCell D x) (D.cell_braiding_hom z z')).trans ?_)
  · simp
  · simp

theorem actRight_braiding (x : D.hom i j) (z z' : D.EndUnit i) :
    Functor.LaxMonoidal.μ (D.actRight x) z z' ≫ (D.actRight x).map (β_ z' z).inv =
      (D.swapRight z ((D.actRight x).obj z')).hom ≫ Functor.LaxMonoidal.μ (D.actRight x) z' z := by
  apply eq_of_cell
  rw [μ_actRight, μ_actRight, cell_eqToHom_comp, cell_comp_eqToHom]
  refine Eq.trans ?_ ((congrArg (rightCell D x) (D.cell_braiding_inv z' z)).trans ?_)
  · simp
  · simp

/-- The exchanges of the two actions with each other are inverse to each other. -/
theorem swapRight_actLeft (x : D.hom i j) (z : D.EndUnit j) (z' : D.EndUnit i) :
    (D.swapRight z' ((D.actLeft x).obj z)).hom = (D.swapLeft z ((D.actRight x).obj z')).inv := by
  apply eq_of_cell
  simp [cross_middle]

end HigherFusion.LinearGrayCat
