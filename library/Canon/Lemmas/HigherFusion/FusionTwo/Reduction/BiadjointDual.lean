/-
Biadjoint endofunctors of a module are dual to each other.
-/
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.Bicategory.Monoidal.CuspEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Biadjoint

/-!
# Dual pairs from biadjunctions

A biadjunction between two linear module endofunctors makes them a dual pair in the monoidal
2-category of such endofunctors.

* `HigherFusion.LinearModuleEnd.exists_dualPair_of_isBiadjunction`: the dual pair.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.LinearModuleEnd

open ModuleTwoFunctor MonoidalBicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The inverse right unitor has identities as components. -/
def rInvCell (X : LinearModuleEnd k A) (m : M) :
    ((monoidal k A).rInv X).hom.trans.app m ≅ 𝟙 (X.1.obj m) :=
  (ρ_ _).symm ≪≫ cellIso k A ((monoidal k A).rInvHomId X) m

/-- The inverse left unitor has identities as components. -/
def lInvCell (X : LinearModuleEnd k A) (m : M) :
    ((monoidal k A).lInv X).hom.trans.app m ≅ 𝟙 (X.1.obj m) :=
  (ρ_ _).symm ≪≫ cellIso k A ((monoidal k A).lInvHomId X) m

/-- The inverse associator has identities as components. -/
def assocInvCell (X Y Z : LinearModuleEnd k A) (m : M) :
    ((monoidal k A).assocInvApp X Y Z).hom.trans.app m ≅ 𝟙 (Z.1.obj (Y.1.obj (X.1.obj m))) :=
  (ρ_ _).symm ≪≫ cellIso k A ((monoidal k A).assocInvHomId X Y Z) m

variable {k A}

/-- A 1-morphism with equivalences as components is an equivalence. -/
theorem isEquivalence_of_app {X Y : LinearModuleEnd k A} (f : X ⟶ Y)
    (h : ∀ m, IsEquivalence (f.hom.trans.app m)) : IsEquivalence f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := ModuleTwoFunctor.isEquivalence_of_app f.hom h
  exact ⟨InducedBicategory.mkHom g, ⟨InducedBicategory.isoMk η⟩, ⟨InducedBicategory.isoMk ε⟩⟩

/-- **Biadjunctions of endofunctors give dual pairs.** -/
theorem exists_dualPair_of_isBiadjunction (L R : LinearModuleEnd k A)
    (η : ModuleTwoFunctor.id A ⟶ R.1.comp L.1) (ε : L.1.comp R.1 ⟶ ModuleTwoFunctor.id A)
    (h : IsBiadjunction (F := R.1) (G := L.1) η ε) :
    ∃ P : (monoidal k A).DualPair, P.left = L ∧ P.right = R := by
  refine (monoidal k A).exists_dualPair_of_isEquivalence (L := L) (R := R)
    (InducedBicategory.mkHom ε) (InducedBicategory.mkHom η)
    (isEquivalence_of_app _ fun m => IsEquivalence.of_iso ?_ (h.zag m))
    (isEquivalence_of_app _ fun m => IsEquivalence.of_iso ?_ (h.zig m))
  · exact (whiskerRightIso (rInvCell k A L m) _ ≪≫ λ_ _ ≪≫
      whiskerRightIso (λ_ _) _ ≪≫ whiskerLeftIso _
        (whiskerRightIso (assocInvCell k A L R L m) _ ≪≫ λ_ _ ≪≫
          whiskerRightIso (ρ_ _) _ ≪≫ ρ_ _)).symm
  · exact (whiskerRightIso (lInvCell k A R m) _ ≪≫ λ_ _ ≪≫
      whiskerRightIso (ρ_ _) _ ≪≫ whiskerLeftIso _
        (λ_ _ ≪≫ ρ_ _ ≪≫
          whiskerRightIso ((L.1.toPseudofunctor.comp R.1.toPseudofunctor).mapId _) _ ≪≫ λ_ _)).symm

end HigherFusion.LinearModuleEnd

end
