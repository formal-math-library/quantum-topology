import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.GeneratorMaps
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionVect
import Canon.Lemmas.FurtherProofs.WittPowers.UnitLabels
import Canon.PrTensor.Scalar
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Endofunctors of the vector spaces

A bimodule endofunctor of the vector spaces is determined by its value at the ground field.  So an
invertible one is the identity functor, and the automorphisms of the identity functor are the
invertible scalars, which have roots over an algebraically closed field.

## Main results

* `FurtherProofs.WittPowers.threeClass_eq_id`: invertible 3-endomorphisms of the second identity
  of the vector spaces are the identity.
* `FurtherProofs.WittPowers.exists_pow_eq`: automorphisms of the third identity of the vector
  spaces have roots.
-/

universe v u

open CategoryTheory Limits MonoidalCategory HigherCat NUpleSimplicialSpace PrTensor
open BraidedDualizability BraidedDualizability.Reading
open BrTensPresentation.IsScalarValue (unitBimod)

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace FurtherProofs.WittPowers

variable {k : Type u} [Field k]

/-- A natural transformation of bimodule functors commutes with the action of vector spaces. -/
theorem leftLineator_comp_app {D : TensCat k} {M N : BimodCatB (BrTensCat.vect k).toTensCat D}
    (F G : M ⟶ N) (t : F.toBimoduleFunctor.toFunctor ⟶ G.toBimoduleFunctor.toFunctor)
    (c : (BrTensCat.vect k).toTensCat.carrier) (m : M.carrier) :
    δₗ F.toBimoduleFunctor.toFunctor c m ≫ c ⊴ₗ t.app m =
      t.app (c ⊙ₗ m) ≫ δₗ G.toBimoduleFunctor.toFunctor c m := by
  have hF : PrTensor.IsCocontinuousLinear k F.toBimoduleFunctor.toFunctor :=
    ⟨F.toBimoduleFunctor.isRightExactLinear.1, F.toBimoduleFunctor.isRightExactLinear.2.1,
      F.preservesColimits⟩
  refine Canon.CocontinuousModule.hom_ext_of_points
    (isCocontinuousLinear_iff.1 ((M.leftAction_bilinear.2 m).comp k hF)) (V := c)
    fun (s : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ c) => ?_
  change F.toBimoduleFunctor.toFunctor.map (s ⊵ₗ m) ≫ _ =
    F.toBimoduleFunctor.toFunctor.map (s ⊵ₗ m) ≫ _
  rw [δₗ_naturality_left_assoc, t.naturality_assoc, δₗ_naturality_left,
    ← MonoidalLeftAction.action_exchange]
  have h (H : M ⟶ N) : δₗ H.toBimoduleFunctor.toFunctor
      (𝟙_ (BrTensCat.vect k).toTensCat.carrier) m =
        H.toBimoduleFunctor.toFunctor.map (λₗ m).hom ≫
          (λₗ (H.toBimoduleFunctor.toFunctor.obj m)).inv := by
    rw [Iso.eq_comp_inv, δₗ_unitality_hom]
  rw [h, h, Category.assoc, Category.assoc, ← t.naturality_assoc,
    MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]

/-- Endofunctors of the vector spaces with isomorphic values at the ground field are isomorphic. -/
theorem nonempty_iso_of_obj_unit {F G : unitBimod k ⟶ unitBimod k}
    (i : F.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ (BrTensCat.vect k).carrier) ≅
      G.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ (BrTensCat.vect k).carrier)) :
    Nonempty (F ≅ G) := by
  let K := (CentralAlg.regular (BrTensCat.vect k)).carrier
  let x : (unitBimod k).carrier := 𝟙_ (BrTensCat.vect k).carrier
  have : (MonoidalRightAction.actionLeft K x).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 K) (leftUnitorNatIso K).symm
  obtain ⟨t, ht⟩ := LevelOne.exists_natIso_of_obj_generator (K := K) x
    F.toHom.toBimoduleFunctor.toFunctor G.toHom.toBimoduleFunctor.toFunctor i
  let η : F ⟶ G := ⟨t.hom, leftLineator_comp_app F.toHom G.toHom t.hom, ht⟩
  have : IsIso η := TwoCells.isIso_of_isIso_app η fun m => inferInstanceAs (IsIso (t.hom.app m))
  exact ⟨asIso η⟩

/-- An invertible endofunctor of the vector spaces is isomorphic to the identity. -/
theorem nonempty_iso_id_of_comp {F G : unitBimod k ⟶ unitBimod k}
    (i : F ≫ G ≅ 𝟙 (unitBimod k)) (j : G ≫ F ≅ 𝟙 (unitBimod k)) :
    Nonempty (F ≅ 𝟙 (unitBimod k)) := by
  let F' : ModuleCat.{u} k ⥤ ModuleCat.{u} k := F.toHom.toBimoduleFunctor.toFunctor
  let G' : ModuleCat.{u} k ⥤ ModuleCat.{u} k := G.toHom.toBimoduleFunctor.toFunctor
  have : F'.IsEquivalence := .mk' G'
    ⟨i.inv.1, i.hom.1, congrArg Subtype.val i.inv_hom_id, congrArg Subtype.val i.hom_inv_id⟩
    ⟨j.hom.1, j.inv.1, congrArg Subtype.val j.hom_inv_id, congrArg Subtype.val j.inv_hom_id⟩
  have : Simple (F'.obj (ModuleCat.of k k)) := simple_obj F' _
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_finrank_eq_one.2
    (isSimpleModule_iff_finrank_eq_one.1
      (isSimpleModule_of_simple (F'.obj (ModuleCat.of k k))))
  exact nonempty_iso_of_obj_unit (G := 𝟙 (unitBimod k)) e.toModuleIso.symm

variable {S : SubBrTens k} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S B)

/-- Invertible 3-endomorphisms of the second identity of the vector spaces have the class of the
identity. -/
theorem threeClass_eq_id {f : S.Three (unitTwo S) (unitTwo S)} (hf : IsIso (threeClass P f)) :
    threeClass P f = 𝟙 (hoCat.mk (P.two (unitTwo S))) := by
  obtain ⟨g, hg⟩ := exists_threeClass_eq P (inv (threeClass P f))
  have h₁ : threeClass P f ≫ threeClass P g = 𝟙 _ := by rw [hg, IsIso.hom_inv_id]
  have h₂ : threeClass P g ≫ threeClass P f = 𝟙 _ := by rw [hg, IsIso.inv_hom_id]
  rw [threeClass_comp, ← threeClass_id, threeClass_eq_iff] at h₁ h₂
  rw [← threeClass_id, threeClass_eq_iff]
  exact nonempty_iso_id_of_comp h₁.some h₂.some

/-- Automorphisms of the third identity of the vector spaces have roots. -/
theorem exists_pow_eq [IsAlgClosed k] {N : ℕ} (hN : N ≠ 0)
    (f : Aut (hoCat.mk (P.three (unitThree S)))) :
    ∃ g : Aut (hoCat.mk (P.three (unitThree S))), g ^ N = f := by
  let σ : k → ((𝟙 (unitBimod k) : unitBimod k ⟶ unitBimod k) ⟶ 𝟙 (unitBimod k)) :=
    CenteredBimod.scalar (unitBimod k)
  let c (z : k) : hoCat.mk (P.three (unitThree S)) ⟶ hoCat.mk (P.three (unitThree S)) :=
    fourClass P (f := unitThree S) (g := unitThree S) (σ z)
  have hc (φ) : ∃ z, c z = φ := by
    obtain ⟨η, rfl⟩ := (bijective_fourClass P (unitThree S) (unitThree S)).2 φ
    obtain ⟨z, rfl⟩ := BimodCatB.exists_scalar_eq_vect η
    exact ⟨z, rfl⟩
  have hmul (y z : k) : c y ≫ c z = c (y * z) := (fourClass_comp P _ _).trans
    (congrArg (fourClass P) (CenteredBimod.scalar_mul (unitBimod k) y z).symm)
  have hone : c 1 = 𝟙 _ := (congrArg (fourClass P) (CenteredBimod.scalar_one (unitBimod k))).trans
    (fourClass_id P (unitThree S))
  have hinj : Function.Injective c := (bijective_fourClass P _ _).1.comp
    (CenteredBimod.scalar_injective (unitBimod k) (PrTensorLemmas.id_moduleCat_unit_ne_zero k))
  obtain ⟨z, hz⟩ := hc f.hom
  obtain ⟨w, hw⟩ := hc f.inv
  have hzw : z * w = 1 := hinj (by rw [← hmul, hz, hw, f.hom_inv_id, hone])
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hN)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [← hy, zero_pow hN, zero_mul] at hzw
    exact zero_ne_one hzw
  let g : Aut (hoCat.mk (P.three (unitThree S))) :=
    ⟨c y, c y⁻¹, by rw [hmul, mul_inv_cancel₀ hy0, hone], by rw [hmul, inv_mul_cancel₀ hy0, hone]⟩
  have hg (n : ℕ) : (g ^ n).hom = c (y ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, hone]; rfl
    | succ n ih => rw [pow_succ', pow_succ, ← hmul, ← ih]; rfl
  exact ⟨g, Iso.ext (by rw [hg, hy, hz])⟩

end FurtherProofs.WittPowers
