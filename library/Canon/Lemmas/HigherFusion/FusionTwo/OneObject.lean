import Canon.HigherFusion.FusionTwo.Classification.EndUnit

/-!
# Linear Gray categories with one object

A linear Gray category with one object is a linear Gray monoid, that is a linear monoidal
2-category in the semistrict form.

## Main results

* `HigherFusion.LinearGrayCat.exists_equiv_grayMonoid`
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

/-- **The linear Gray categories with one object are the linear Gray monoids**: linear 2-categories
with a Gray monoid structure whose tensor products with an object are linear. -/
theorem LinearGrayCat.exists_equiv_grayMonoid (k : Type w) [Field k] :
    ∃ e : LinearGrayCat.{w, u} k Unit ≃ {M : Σ B : LinearTwoCat.{w, u} k, GrayMonoid B.Obj //
        ∀ a x y : M.1, ((@GrayMonoid.leftTensor _ _ _ M.2 a x y).Additive ∧
          (@GrayMonoid.leftTensor _ _ _ M.2 a x y).Linear k) ∧
          (@GrayMonoid.rightTensor _ _ _ M.2 a x y).Additive ∧
            (@GrayMonoid.rightTensor _ _ _ M.2 a x y).Linear k},
      ∀ D, (e D).1 = ⟨D.hom () (), D.grayMonoid ()⟩ :=
  ⟨{ toFun D := ⟨⟨D.hom () (), D.grayMonoid ()⟩,
        fun a x y => ⟨(D.left a).linear x y, (D.right a).linear x y⟩⟩
     invFun M :=
       { hom _ _ := M.1.1
         unit _ := M.1.2.tensorUnit
         tensor a b := M.1.2.tensorObj a b
         tensor_assoc := M.1.2.tensorObj_assoc
         unit_tensor := M.1.2.tensorObj_unit_left
         tensor_unit := M.1.2.tensorObj_unit_right
         left a :=
           { map _ _ := M.1.2.leftTensor a
             linear x y := (M.2 a x y).1
             map_id := M.1.2.leftTensor_id a
             map_comp := M.1.2.leftTensor_comp a
             map_whiskerLeft p _ _ θ := M.1.2.leftTensor_whiskerLeft a p θ
             map_whiskerRight η q := M.1.2.leftTensor_whiskerRight a η q }
         right b :=
           { map _ _ := M.1.2.rightTensor b
             linear x y := (M.2 b x y).2
             map_id := M.1.2.rightTensor_id b
             map_comp := M.1.2.rightTensor_comp b
             map_whiskerLeft p _ _ θ := M.1.2.rightTensor_whiskerLeft b p θ
             map_whiskerRight η q := M.1.2.rightTensor_whiskerRight b η q }
         left_unit := M.1.2.leftTensor_unit
         right_unit := M.1.2.rightTensor_unit
         left_tensor := M.1.2.leftTensor_tensor
         right_tensor := M.1.2.rightTensor_tensor
         left_right := M.1.2.leftTensor_rightTensor
         interchange := M.1.2.interchange
         interchange_natural_left := M.1.2.interchange_naturality_left
         interchange_natural_right := M.1.2.interchange_naturality_right
         interchange_comp_left := M.1.2.interchange_comp_left
         interchange_comp_right := M.1.2.interchange_comp_right
         left_interchange := M.1.2.leftTensor_interchange
         right_interchange := M.1.2.rightTensor_interchange
         middle_interchange := M.1.2.interchange_middle }
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ => rfl⟩

end HigherFusion
