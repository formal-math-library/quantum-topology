/-
The central charges of modular extensions and of their classes are official central charges.
-/
import Canon.Lemmas.Links2.Proofs.ModularExtension.CentralCharge
import Canon.Lemmas.ModularExtension.Mext.Torsor

/-!
# Central charges of modular extensions

A modular extension has a central charge, `TensorCat.ModularExtension.charge`, which depends on its
class only and so gives a function `TensorCat.Mext.charge` on the classes.  Both are the official
`TensorCat.centralCharge` for each choice of duals and the ribbon structure that gives every simple
object a positive dimension.  For super vector spaces the bijection
`TensorCat.Sixteen.Interface.chargeEquiv` takes a class to its official additive central charge.

## Main statements

* `Published2.Links.ModularExtension.charge_eq_iff`
* `Published2.Links.ModularExtension.mextCharge_eq_iff`
* `Published2.Links.ModularExtension.chargeEquiv_eq_additiveCentralCharge`
-/

universe v u

open CategoryTheory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace Published2.Links.ModularExtension

/-- **The charge of a modular extension** is the number that occurs as the official central charge
of its carrier for some choice of duals and some ribbon structure that gives every simple object a
positive dimension. -/
theorem charge_eq_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (E : ModularExtension B) (c : ℂ) :
    E.charge = c ↔ ∃ (_ : RightRigidCategory E.carrier) (θ : 𝟭 E.carrier ≅ 𝟭 E.carrier),
      IsPositiveTwist (RingHom.id ℂ) θ ∧ centralCharge (RingHom.id ℂ) θ = c := by
  constructor
  · rintro rfl
    let _ : RightRigidCategory E.carrier :=
      (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
    obtain ⟨θ, hθ⟩ := E.exists_isPositiveTwist
    exact ⟨inferInstance, θ, hθ, (E.charge_eq hθ).symm⟩
  · rintro ⟨_, θ, hθ, rfl⟩
    exact E.charge_eq hθ

/-- **The charge of a class of modular extensions** is the number that occurs as the official
central charge of the carrier of some extension in the class, for some choice of duals and some
ribbon structure that gives every simple object a positive dimension. -/
theorem mextCharge_eq_iff {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (x : Mext B) (c : ℂ) :
    x.charge = c ↔ ∃ (E : ModularExtension B) (_ : RightRigidCategory E.carrier)
      (θ : 𝟭 E.carrier ≅ 𝟭 E.carrier), Quot.mk _ E = x ∧ IsPositiveTwist (RingHom.id ℂ) θ ∧
        centralCharge (RingHom.id ℂ) θ = c := by
  constructor
  · intro h
    obtain ⟨E, rfl⟩ := Quot.exists_rep x
    obtain ⟨r, θ, hθ⟩ := (charge_eq_iff E c).1 h
    exact ⟨E, r, θ, rfl, hθ⟩
  · rintro ⟨E, r, θ, rfl, hθ⟩
    exact (charge_eq_iff E c).2 ⟨r, θ, hθ⟩

/-- **The bijection of the classes of modular extensions of super vector spaces with `(1/2)ℤ/8ℤ`**
takes a class to the official additive central charge of each minimal extension `M` equivalent to a
member of the class, for every choice of right duals and every positive spherical structure. -/
theorem chargeEquiv_eq_additiveCentralCharge (I : Sixteen.Interface) (E : ModularExtension SVec.1)
    {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] [RightRigidCategory M] [PivotalCategoryB M] (ι : SVec.1 ⥤ M) [ι.Braided]
    (hι : IsMinimalExtension ι) (hM : IsPositiveSpherical maxCyclotomicReal.toReal M)
    (h : IsEquivalentExtension E.ι ι) :
    (I.chargeEquiv (Quot.mk _ E) : AddCircle (8 : ℚ)) =
      additiveCentralCharge (pivotalTwist M pivotalIso pivotalIso_naturality) :=
  charge_eq_additiveCentralCharge I E ι hι hM h

end Published2.Links.ModularExtension
