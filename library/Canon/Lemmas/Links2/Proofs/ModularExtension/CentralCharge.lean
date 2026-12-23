/-
The central charge of a class of modular extensions of super vector spaces and the official one.
-/
import Canon.Lemmas.ModularExtension.Sixteen.Assembly

/-!
# The central charge of the modular extensions of super vector spaces

The proofs define the additive central charge `TensorCat.Sixteen.Interface.charge` of a class of
modular extensions of super vector spaces by a braiding invariant of the extensions.  It is the
official `TensorCat.additiveCentralCharge` of every minimal extension of the class, for every choice
of duals and every positive spherical structure.
-/

open CategoryTheory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace Published2.Links.ModularExtension

/-- Let `M` be a minimal extension of super vector spaces equivalent to the modular extension `E`,
with any right duals and any positive spherical structure.  Then the additive central charge of the
class of `E` in the sense of the proofs is the official additive central charge of `M`. -/
theorem charge_eq_additiveCentralCharge (I : Sixteen.Interface) (E : ModularExtension SVec.1)
    {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] [RightRigidCategory M] [PivotalCategoryB M] (ι : SVec.1 ⥤ M) [ι.Braided]
    (hι : IsMinimalExtension ι) (hM : IsPositiveSpherical maxCyclotomicReal.toReal M)
    (h : IsEquivalentExtension E.ι ι) :
    (I.charge (Quot.mk _ E) : AddCircle (8 : ℚ)) =
      additiveCentralCharge (pivotalTwist M pivotalIso pivotalIso_naturality) := by
  rw [I.charge_mk, additiveCentralCharge_eq, I.centralCharge_eq ι hι hM
    (I.inv_of_equiv E.ι ι E.isMinimalExtension h (I.inv_spec E))]

/-- Every modular extension of super vector spaces has, for every choice of right duals, a positive
spherical structure for which its official additive central charge is that of the proofs. -/
theorem exists_additiveCentralCharge_eq_charge (I : Sixteen.Interface)
    (E : ModularExtension SVec.1) [RightRigidCategory E.carrier] :
    ∃ _ : PivotalCategoryB E.carrier, IsPositiveSpherical maxCyclotomicReal.toReal E.carrier ∧
      additiveCentralCharge (pivotalTwist E.carrier pivotalIso pivotalIso_naturality) =
        I.charge (Quot.mk _ E) := by
  obtain ⟨P, hP, -⟩ := I.spherical E.ι E.isMinimalExtension
  exact ⟨P, hP, (charge_eq_additiveCentralCharge I E E.ι E.isMinimalExtension hP
    (IsEquivalentExtension.refl E.ι)).symm⟩

end Published2.Links.ModularExtension
