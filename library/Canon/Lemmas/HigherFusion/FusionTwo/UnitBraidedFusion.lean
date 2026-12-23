/-
The endomorphisms of the unit of a fusion 2-category form a braided fusion category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap
import Canon.TensorCat.BraidedFusion

/-!
# The braided fusion category of endomorphisms of the unit

In a monoidal bicategory the two unitors of the unit object are isomorphic, by the 2-unitors and
the naturality of the unitors. So the endomorphisms of the unit are braided, and for a fusion
2-category over an algebraically closed field they form a braided fusion category.

## Main results

* `HigherFusion.nonempty_unitorsIso`: `l_I ≅ r_I`.
* `HigherFusion.nonempty_braidedCategory_endUnit`: the endomorphisms of the unit are braided.
* `HigherFusion.nonempty_braidedFusionCategory_endUnit`: for a fusion 2-category they form a
  braided fusion category.
-/

universe w w' v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B]

/-- Isomorphic composites with a 1-morphism that has an inverse on the right give isomorphic
1-morphisms. -/
theorem nonempty_iso_of_comp_right {a b c : B} {f g : a ⟶ b} {r : b ⟶ c} {r' : c ⟶ b}
    (u : r ≫ r' ≅ 𝟙 b) (i : f ≫ r ≅ g ≫ r) : Nonempty (f ≅ g) :=
  ⟨(ρ_ f).symm ≪≫ whiskerLeftIso f u.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i r' ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso g u ≪≫ ρ_ g⟩

/-- Isomorphic composites with a 1-morphism that has an inverse on the left give isomorphic
1-morphisms. -/
theorem nonempty_iso_of_comp_left {a b c : B} {f g : b ⟶ c} {r : a ⟶ b} {r' : b ⟶ a}
    (u : r' ≫ r ≅ 𝟙 b) (i : r ≫ f ≅ r ≫ g) : Nonempty (f ≅ g) :=
  ⟨(λ_ f).symm ≪≫ whiskerRightIso u.symm f ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso r' i ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso u g ≪≫ λ_ g⟩

/-- The two unitors of a monoidal bicategory at the unit object are isomorphic. -/
theorem nonempty_unitorsIso (M : MonoidalBicategory B) :
    Nonempty (M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit) := by
  obtain ⟨U, hU⟩ : ∃ U, U = M.tensorUnit := ⟨_, rfl⟩
  subst hU
  let U := M.tensorUnit
  let I := U.unit
  let ul : U.lApp I ≫ U.leftUnitor.inv.app I ≅ 𝟙 (M.tensorObj I I) :=
    { hom := U.leftUnitor.unit.inv.as.app I
      inv := U.leftUnitor.unit.hom.as.app I
      hom_inv_id := congrArg (fun m => m.as.app I) U.leftUnitor.unit.inv_hom_id
      inv_hom_id := congrArg (fun m => m.as.app I) U.leftUnitor.unit.hom_inv_id }
  obtain ⟨e₁⟩ := nonempty_iso_of_comp_right ul (U.lNat (U.lApp I))
  let e₂ : M.tensorHom (U.rApp I) (𝟙 I) ≅ M.tensorHom (U.lApp I) (𝟙 I) :=
    M.twoUnitors.mu I I ≪≫ whiskerLeftIso _ e₁ ≪≫ (M.twoUnitors.lambda I I).symm
  obtain ⟨e₃⟩ := nonempty_iso_of_comp_left (U.rCounitIso (M.tensorObj I I))
    ((U.rNat (U.lApp I)).symm ≪≫ whiskerRightIso e₂.symm (U.rApp I) ≪≫ U.rNat (U.rApp I))
  exact ⟨e₃⟩

/-- The endomorphisms of the unit object of a monoidal bicategory form a braided monoidal
category. -/
theorem nonempty_braidedCategory_endUnit (M : MonoidalBicategory B) :
    Nonempty (BraidedCategory (EndMonoidal M.tensorUnit.unit)) :=
  let ⟨θ⟩ := nonempty_unitorsIso M
  ⟨UnitBraiding.endSwapBraided M.tensorUnit θ⟩

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- The endomorphisms of the unit object of a fusion 2-category over an algebraically closed
field form a braided fusion category. -/
theorem nonempty_braidedFusionCategory_endUnit [IsAlgClosed k] {M : MonoidalBicategory B}
    (hM : IsFusionTwoCategory k M) :
    Nonempty (TensorCat.BraidedFusionCategory k (EndMonoidal M.tensorUnit.unit)) :=
  (nonempty_braidedCategory_endUnit M).map fun b => ⟨isFusion_endUnit hM, b⟩

end HigherFusion
