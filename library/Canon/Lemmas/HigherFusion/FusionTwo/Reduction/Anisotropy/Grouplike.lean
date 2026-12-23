/-
A fusion 2-category whose line operators are completely anisotropic is grouplike.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Grouplike
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.UnitAction
import Canon.Lemmas.TensorCat.CentralAlgebra.Central
import Canon.TensorCat.CompletelyAnisotropic

/-!
# Completely anisotropic line operators

For a dual pair `(L, R)` with a simple evaluation, a 2-morphism `ev ≫ γ ⟶ ev` that is not zero
gives a morphism `γ ⊗ 𝟙 ⟶ 𝟙` in the endomorphisms of `L` that is not zero. The orbit
`γ ↦ γ ⊗ 𝟙` is a central functor, so its algebra is a connected étale algebra receiving `γ`;
when the endomorphisms of the unit are completely anisotropic, `γ` is therefore the unit.

## Main results

* `HigherFusion.Reduction.nonempty_iso_id_of_anisotropic`: `γ` is the unit.
* `HigherFusion.Reduction.exists_inverse_of_completelyAnisotropic`: simple objects are invertible.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

section Iso

variable (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)

/-- Acting after a 1-morphism into the unit is acting by the orbit at its source. -/
def compUnitIso {X : B} (f : X ⟶ M.tensorUnit.unit)
    (γ : EndMonoidal M.tensorUnit.unit) :
    f ≫ γ ≅ (orbitFunctor (ModuleTwoCategory.regular M) X).obj γ ≫ f :=
  (λ_ _).symm ≪≫ whiskerRightIso (M.lInvHomId X).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (M.lInv X)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (M.tensorUnit.lNat f).symm γ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerRightIso θ γ ≪≫ (M.tensorUnit.rNat γ).symm ≪≫
          whiskerLeftIso _ θ.symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (M.interchange' γ f ≪≫ (M.interchange γ f).symm) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (M.tensorUnit.lNat f)) ≪≫
    whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm

/-- The orbit at a product is the orbit at the left factor, tensored. -/
def orbitTensorIso (L R : B) (γ : EndMonoidal M.tensorUnit.unit) :
    M.tensorHom ((orbitFunctor (ModuleTwoCategory.regular M) L).obj γ) (𝟙 R) ≅
      (orbitFunctor (ModuleTwoCategory.regular M) (M.tensorObj L R)).obj γ :=
  (M.compRightId _ _ R).symm ≪≫
    whiskerLeftIso _ ((M.compRightId _ _ R).symm ≪≫
      whiskerLeftIso _ (M.twoUnitors.leftApp L R).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (M.assocNat γ (𝟙 L) (𝟙 R) ≪≫
        whiskerLeftIso _ (M.tensorHomIso (Iso.refl γ) (M.tensorIdIso L R))) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (leftUnitInvTensor M L R) _

end Iso

variable {k : Type w₀} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

variable (hC : IsFusionTwoCategory k M) [IsAlgClosed k] [CharZero k]
  (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)
  (hA : letI := UnitBraiding.endSwapBraided M.tensorUnit θ
    IsCompletelyAnisotropic k (EndMonoidal M.tensorUnit.unit))

omit [IsAlgClosed k] [CharZero k] in
include hC in
/-- An action on a simple evaluation gives a morphism from the orbit to the identity. -/
theorem exists_orbit_to_id (Q : M.DualPair) [Simple Q.ev] (γ : EndMonoidal M.tensorUnit.unit)
    (τ : Q.ev ≫ γ ⟶ Q.ev) (hτ : τ ≠ 0)
    (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit) :
    ∃ t : (orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ ⟶ 𝟙 Q.left, t ≠ 0 := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  have hfs := hB.isFiniteSemisimple (M.tensorObj Q.left Q.right) M.tensorUnit.unit
  have := hfs.1
  obtain ⟨T, hT, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero hτ
  have : IsIso (ι ≫ τ) := hfs.isIso_of_ne_zero hι
  let e := compUnitIso θ Q.ev γ ≪≫ whiskerRightIso (orbitTensorIso Q.left Q.right γ).symm Q.ev
  let s : Q.ev ⟶
      M.tensorHom ((orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ) (𝟙 Q.right) ≫ Q.ev :=
    inv (ι ≫ τ) ≫ ι ≫ e.hom
  have hs : s ≫ e.inv ≫ τ = 𝟙 Q.ev := by simp [s]
  let S : (M.tensorObj Q.left Q.right ⟶ M.tensorUnit.unit) ⥤ (Q.left ⟶ Q.left) :=
    tensorRightFunctor M _ _ (𝟙 Q.left) ⋙ postcomp _ (M.tensorUnit.lApp Q.left) ⋙
      precomp _ (M.rInv Q.left ≫ M.tensorHom (𝟙 Q.left) Q.coev ≫
        M.assocInvApp Q.left Q.right Q.left)
  let u : S.obj (M.tensorHom ((orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ)
        (𝟙 Q.right) ≫ Q.ev) ≅
      (orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
      (leftMateIso M Q ((orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ)).symm
  let u₀ : S.obj Q.ev ≅ 𝟙 Q.left := α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ Q.cuspLeft
  refine ⟨u.inv ≫ S.map (e.inv ≫ τ) ≫ u₀.hom, fun h0 => ?_⟩
  have := simple_left_of_simple_ev hC Q
  refine id_nonzero (𝟙 Q.left) ?_
  calc 𝟙 (𝟙 Q.left) = u₀.inv ≫ S.map (s ≫ e.inv ≫ τ) ≫ u₀.hom := by simp [hs]
    _ = (u₀.inv ≫ S.map s ≫ u.hom) ≫ u.inv ≫ S.map (e.inv ≫ τ) ≫ u₀.hom := by
        simp only [S.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    _ = 0 := by rw [h0, comp_zero]

include hC hA in
/-- **In the completely anisotropic case only the unit acts on a simple evaluation.** -/
theorem nonempty_iso_id_of_anisotropic (Q : M.DualPair) (hev : Simple Q.ev)
    (γ : M.tensorUnit.unit ⟶ M.tensorUnit.unit) (hγ : Simple γ)
    (τ : Q.ev ≫ γ ⟶ Q.ev) (hτ : τ ≠ 0) : Nonempty (γ ≅ 𝟙 M.tensorUnit.unit) := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have := hC.simple_unit
  have := simple_left_of_simple_ev hC Q
  have := isLinear_regular k hC.isLinear
  have := monoidalPreadditive_end (B := B) k M.tensorUnit.unit
  have := monoidalLinear_end (B := B) k M.tensorUnit.unit
  have := monoidalPreadditive_end (B := B) k Q.left
  have := monoidalLinear_end (B := B) k Q.left
  have := isFusion_endUnit hC
  have := isFusion_end (k := k) hB Q.left
  let _ := UnitBraiding.endSwapBraided M.tensorUnit θ
  obtain ⟨t, ht⟩ := exists_orbit_to_id hC Q γ τ hτ θ
  obtain ⟨Φ, _, hΦ, -⟩ := exists_braided_orbit (ModuleTwoCategory.regular M) Q.left θ
  have := orbitFunctor_additive (k := k) (ModuleTwoCategory.regular M) Q.left
  have := orbitFunctor_linear (k := k) (ModuleTwoCategory.regular M) Q.left
  have : (Φ ⋙ DrinfeldCenter.forget _).Additive := by rw [hΦ]; infer_instance
  have : (Φ ⋙ DrinfeldCenter.forget _).Linear k := by
    revert this
    rw [hΦ]
    infer_instance
  obtain ⟨A, _, hAc, hdim⟩ := exists_condensable_of_central k Φ
  obtain ⟨e, -⟩ := hA A hAc
  have hdimγ := hdim γ
  rw [hΦ] at hdimγ
  have : FiniteDimensional k ((orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ
        ⟶ 𝟙 Q.left) :=
    (hB.isFiniteSemisimple Q.left Q.left).2.1 _ _
  have : Nontrivial ((orbitFunctor (ModuleTwoCategory.regular M) Q.left).obj γ
        ⟶ 𝟙 Q.left) := ⟨⟨t, 0, ht⟩⟩
  have hpos : 0 < Module.finrank k (γ ⟶ A) := by
    rw [hdimγ]
    exact Module.finrank_pos
  obtain ⟨f, hf⟩ : ∃ f : γ ⟶ A, f ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton (γ ⟶ A) := ⟨fun a b => (h a).trans (h b).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hpos
    exact lt_irrefl 0 hpos
  have hfe : f ≫ e.hom ≠ 0 := fun h0 => hf (by
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h0, zero_comp])
  have : IsIso (f ≫ e.hom) :=
    (hB.isFiniteSemisimple M.tensorUnit.unit M.tensorUnit.unit).isIso_of_ne_zero
      (S := γ) (T := 𝟙 M.tensorUnit.unit) hfe
  exact ⟨asIso (f ≫ e.hom)⟩

include hC hA in
/-- **With completely anisotropic line operators every simple object is invertible.** -/
theorem exists_inverse_of_completelyAnisotropic (X : B) [Simple (𝟙 X)] :
    ∃ Y : B, Simple (𝟙 Y) ∧ Equivalent B (M.tensorObj Y X) M.tensorUnit.unit ∧
      Equivalent B (M.tensorObj X Y) M.tensorUnit.unit :=
  exists_inverse_of_anisotropic hC (nonempty_iso_id_of_anisotropic hC θ hA) X

end HigherFusion.Reduction

end
