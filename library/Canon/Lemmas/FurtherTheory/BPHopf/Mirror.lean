/-
Hopf algebras in the category with the reversed tensor product.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Copairing
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# The mirror image of a Hopf algebra with integrals

The category `Cᴹᵒᵖ` has the tensor product of `C` in the opposite order and the braiding of `C`, a
crossing turned around a vertical axis being the same crossing.  A Hopf object of `C` is a Hopf
object of `Cᴹᵒᵖ` with the same structure morphisms, and so are the integrals of a BP Hopf algebra.
An identity of `C` thus gives the identity with left and right exchanged.

## Main definitions

* `CategoryTheory.mopHopfObj M`: the Hopf object `mop M`.
* `HandleCalculus.Integrals.mirror`: its integrals.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A comonoid object of `C` is a comonoid object of `Cᴹᵒᵖ`. -/
@[instance_reducible]
def mopComonObj (M : C) [ComonObj M] : ComonObj (mop M) where
  comul := Δ[M].mop
  counit := ε[M].mop
  counit_comul := Quiver.Hom.unmop_inj (by simp)
  comul_counit := Quiver.Hom.unmop_inj (by simp)
  comul_assoc := Quiver.Hom.unmop_inj (by simp)

variable [BraidedCategory C]

/-- The exchange of the two middle factors is symmetric under reversal. -/
theorem unmop_tensorμ (X Y Z W : C) :
    (tensorμ (mop X) (mop Y) (mop Z) (mop W)).unmop = tensorμ W Z Y X := by
  simp [tensorμ]

/-- A Hopf object of `C` is a Hopf object of `Cᴹᵒᵖ`. -/
@[instance_reducible]
def mopHopfObj (M : C) [HopfObj M] : HopfObj (mop M) where
  __ := MonObj.mopMonObj M
  __ := mopComonObj M
  mul_comul := Quiver.Hom.unmop_inj (by
    refine (BimonObj.mul_comul M).trans ?_
    rw [unmop_comp, unmop_comp, unmop_tensorμ]
    rfl)
  one_comul := Quiver.Hom.unmop_inj (by
    refine (BimonObj.one_comul M).trans ?_
    rw [MonObj.tensorObj.one_def, MonObj.tensorObj.one_def, unitors_inv_equal]
    rfl)
  mul_counit := Quiver.Hom.unmop_inj (by
    refine (BimonObj.mul_counit M).trans ?_
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, unitors_equal]
    rfl)
  one_counit := Quiver.Hom.unmop_inj (BimonObj.one_counit M)
  antipode := 𝒮[M].mop
  antipode_left := Quiver.Hom.unmop_inj (HopfObj.antipode_right M)
  antipode_right := Quiver.Hom.unmop_inj (HopfObj.antipode_left M)

end CategoryTheory

namespace HandleCalculus.Integrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]
  (I : Integrals X)

/-- The integrals of the Hopf object of `Cᴹᵒᵖ`. -/
def mirror : letI := mopHopfObj X; Integrals (mop X) :=
  letI := mopHopfObj X
  { antiInv := I.antiInv.mop
    antipode_antiInv := Quiver.Hom.unmop_inj I.antipode_antiInv
    antiInv_antipode := Quiver.Hom.unmop_inj I.antiInv_antipode
    lam := I.lam.mop
    Lam := I.Lam.mop
    comul_lam := Quiver.Hom.unmop_inj I.comul_lam'
    Lam_mul := Quiver.Hom.unmop_inj I.mul_Lam
    Lam_lam := Quiver.Hom.unmop_inj I.Lam_lam
    Lam_antipode := Quiver.Hom.unmop_inj I.Lam_antipode
    antipode_lam := Quiver.Hom.unmop_inj I.antipode_lam }

end HandleCalculus.Integrals
