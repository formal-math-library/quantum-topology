/-
The equivalence along which a bimodule category is transported, as a functor of bimodule categories.
-/
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Published3.ModuleCategory.TransportBimodule
import Canon.TensorCat.BimoduleBalanced

/-!
# Transport of bimodule categories: the equivalence as a functor of bimodule categories

Let `M` be a bimodule category and `e : M ≌ N` an equivalence of categories. With the transported
actions on `N` both `e` and its inverse are functors of bimodule categories.

* `Published3.transportFunctorLeftLinear`, `Published3.transportFunctorRightLinear` and
  `Published3.transportFunctor_middle` for `e`,
* `Published3.transportInverseLeftLinear`, `Published3.transportInverseRightLinear` and
  `Published3.transportInverse_middle` for the inverse.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published3

variable {A B M N : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [Category N]

section Left

open MonoidalLeftAction

variable [MonoidalLeftAction A M] (e : M ≌ N)

/-- The equivalence `e` commutes with the left actions, by `e (a ⊙ m) ≅ e (a ⊙ e⁻¹ (e m))`. -/
@[instance_reducible]
def transportFunctorLeftLinear :
    letI := transportLeftAction (A := A) e
    e.functor.LeftLinear A :=
  letI := transportLeftAction (A := A) e
  leftLinearOfLineator e.functor (fun a m => e.functor.mapIso (actUnitIso e a m))
    (fun f m => by
      change e.functor.map _ ≫ e.functor.map _ = e.functor.map _ ≫ e.functor.map _
      rw [← Functor.map_comp, ← Functor.map_comp, actUnitIso_naturality_left])
    (fun a _ _ f => by
      change e.functor.map _ ≫ e.functor.map _ = e.functor.map _ ≫ e.functor.map _
      rw [← Functor.map_comp, ← Functor.map_comp, actUnitIso_naturality_right])
    (fun a a' m => by
      change e.functor.map _ ≫ e.functor.map (_ ≫ _) =
        e.functor.map _ ≫ e.functor.map _ ≫ e.functor.map (a ⊴ₗ e.inverse.map (e.functor.map _))
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, actUnitIso_tensor_assoc,
        actUnitIso_naturality_right])
    (fun m => by
      change e.functor.map _ ≫ e.functor.map _ ≫ e.counit.app _ = e.functor.map _
      simp)

/-- The inverse of `e` commutes with the left actions, by `a ⊙ e⁻¹ n ≅ e⁻¹ (e (a ⊙ e⁻¹ n))`. -/
@[instance_reducible]
def transportInverseLeftLinear :
    letI := transportLeftAction (A := A) e
    e.inverse.LeftLinear A :=
  letI := transportLeftAction (A := A) e
  leftLinearOfLaxLineator e.inverse (fun a n => e.unitIso.app (a ⊙ₗ e.inverse.obj n))
    (fun f n => e.unit.naturality (f ⊵ₗ e.inverse.obj n))
    (fun a _ _ g => e.unit.naturality (a ⊴ₗ e.inverse.map g))
    (fun a a' n =>
      (e.unit.naturality ((αₗ a a' (e.inverse.obj n)).hom ≫ (actUnitIso e a _).hom)).symm.trans
        (Category.assoc _ _ _))
    (fun n => by
      change _ = _ ≫ e.inverse.map (e.functor.map _ ≫ e.counit.app n)
      simp)

end Left

section Right

open MonoidalRightAction

variable [MonoidalRightAction B M] (e : M ≌ N)

/-- The equivalence `e` commutes with the right actions, by `e (m ⊙ b) ≅ e (e⁻¹ (e m) ⊙ b)`. -/
@[instance_reducible]
def transportFunctorRightLinear :
    letI := transportRightAction (B := B) e
    e.functor.RightLinear B :=
  letI := transportRightAction (B := B) e
  rightLinearOfLineator e.functor (fun m b => e.functor.mapIso (unitActIso e m b))
    (fun m _ _ f => by
      change e.functor.map _ ≫ e.functor.map _ = e.functor.map _ ≫ e.functor.map _
      rw [← Functor.map_comp, ← Functor.map_comp, unitActIso_naturality_right])
    (fun f b => by
      change e.functor.map _ ≫ e.functor.map _ = e.functor.map _ ≫ e.functor.map _
      rw [← Functor.map_comp, ← Functor.map_comp, unitActIso_naturality_left])
    (fun m b b' => by
      change e.functor.map _ ≫ e.functor.map (_ ≫ _) =
        e.functor.map _ ≫ e.functor.map _ ≫ e.functor.map (e.inverse.map (e.functor.map _) ⊵ᵣ b')
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, unitActIso_naturality_left]
      simp)
    (fun m => by
      change e.functor.map _ ≫ e.functor.map _ ≫ e.counit.app _ = e.functor.map _
      simp)

/-- The inverse of `e` commutes with the right actions, by `e⁻¹ n ⊙ b ≅ e⁻¹ (e (e⁻¹ n ⊙ b))`. -/
@[instance_reducible]
def transportInverseRightLinear :
    letI := transportRightAction (B := B) e
    e.inverse.RightLinear B :=
  letI := transportRightAction (B := B) e
  rightLinearOfLaxLineator e.inverse (fun n b => e.unitIso.app (e.inverse.obj n ⊙ᵣ b))
    (fun n _ _ f => e.unit.naturality (e.inverse.obj n ⊴ᵣ f))
    (fun g b => e.unit.naturality (e.inverse.map g ⊵ᵣ b))
    (fun n b b' =>
      (e.unit.naturality ((αᵣ (e.inverse.obj n) b b').hom ≫ (unitActIso e _ b').hom)).symm.trans
        (Category.assoc _ _ _))
    (fun n => by
      change _ = _ ≫ e.inverse.map (e.functor.map _ ≫ e.counit.app n)
      simp)

end Right

section Bimodule

open MonoidalLeftAction MonoidalRightAction
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleAction A B M] (e : M ≌ N)

/-- The equivalence `e` is a functor of bimodule categories. -/
theorem transportFunctor_middle (a : A) (m : M) (b : B) :
    letI := transportLeftAction (A := A) e
    letI := transportRightAction (B := B) e
    letI := transportBimodule (A := A) (B := B) e
    letI := transportFunctorLeftLinear (A := A) e
    letI := transportFunctorRightLinear (B := B) e
    e.functor.map (BimoduleAction.middleAssoc a m b).hom ≫ δₗ e.functor a (m ⊙ᵣ b) ≫
        a ⊴ₗ δᵣ e.functor m b =
      δᵣ e.functor (a ⊙ₗ m) b ≫ δₗ e.functor a m ⊵ᵣ b ≫
        (BimoduleAction.middleAssoc a (e.functor.obj m) b).hom := by
  change e.functor.map _ ≫ e.functor.map _ ≫ e.functor.map (a ⊴ₗ e.inverse.map (e.functor.map _)) =
    e.functor.map _ ≫ e.functor.map (e.inverse.map (e.functor.map _) ⊵ᵣ b) ≫
      e.functor.map (actActIso e a _ b).hom
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    actUnitIso_naturality_right, ← actUnitIso_middleAssoc_assoc, unitActIso_naturality_left_assoc,
    actActIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- The inverse of `e` is a functor of bimodule categories. -/
theorem transportInverse_middle (a : A) (n : N) (b : B) :
    letI := transportLeftAction (A := A) e
    letI := transportRightAction (B := B) e
    letI := transportBimodule (A := A) (B := B) e
    letI := transportInverseLeftLinear (A := A) e
    letI := transportInverseRightLinear (B := B) e
    e.inverse.map (BimoduleAction.middleAssoc a n b).hom ≫ δₗ e.inverse a (n ⊙ᵣ b) ≫
        a ⊴ₗ δᵣ e.inverse n b =
      δᵣ e.inverse (a ⊙ₗ n) b ≫ δₗ e.inverse a n ⊵ᵣ b ≫
        (BimoduleAction.middleAssoc a (e.inverse.obj n) b).hom := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (actUnitIso e a (e.inverse.obj n ⊙ᵣ b)).inv)
    (e.unitInv.naturality (actActIso e a (e.inverse.obj n) b).hom)).trans ?_)
  change (e.unitInv.app _ ≫ (actActIso e a (e.inverse.obj n) b).hom) ≫ _ = _
  rw [actActIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rfl

end Bimodule

end Published3
