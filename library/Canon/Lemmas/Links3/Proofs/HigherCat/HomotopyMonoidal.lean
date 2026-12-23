import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.HigherCat.HoMonoidal

/-!
# The symmetric monoidal homotopy category of a symmetric monoidal Segal space

The proofs that use `Canon.GammaSpace` read the homotopy category of a symmetric monoidal Segal
space and its symmetric monoidal structure off the diagram of the homotopy categories of its levels.
The result is equivalent to the official symmetric monoidal category.

## Main result

* `Published3.Links.HomotopyMonoidal.exists_braided_equivalence`
-/

open CategoryTheory HigherCat HigherCat.Bridge

namespace Published3.Links.HomotopyMonoidal

/-- **The homotopy category of a symmetric monoidal Segal space** is equivalent to the official one
by a braided monoidal functor. -/
theorem exists_braided_equivalence {A : Canon.GammaSpace.{0} 1}
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) :
    let S := hoSymmMonoidal (isSymmetricMonoidal_ofGammaSpace hA)
    ∃ F : A.HomotopyCategory hA ⥤ hoCat ((ofGammaSpace A).obj (1 : ℕ)), F.IsEquivalence ∧
      Nonempty (@Functor.Braided _ _ _ _ _ _ S.1 S.2.toBraidedCategory F) :=
  ⟨(toOtherHo hA 1).inv, @Functor.isEquivalence_inv _ _ _ _ _ (toOtherHo_isEquivalence hA 1),
    @nonempty_braided_toOtherHo_inv A hA (hoSymmMonoidal _).1 (hoSymmMonoidal _).2
      (hoSymmMonoidal_nonempty_comparisons (isSymmetricMonoidal_ofGammaSpace hA))⟩

end Published3.Links.HomotopyMonoidal
