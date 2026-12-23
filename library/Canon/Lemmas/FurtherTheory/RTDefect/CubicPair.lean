/-
Two different ribbon categories of lines graded by the group of order three.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedSurface
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.RegionProduct

/-!
# Two different regions

The lines graded by `ℤ/3` over the field with seven elements are two ribbon categories: with the
braiding `2 ^ (x y)` and with the trivial one.

* `FurtherTheory.RTDefect.CubicPair.folded`, `FurtherTheory.RTDefect.CubicPair.regions`: their
  products.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect
open groupCohomology DefectTQFT.RTDefect.GradedAlgebra
open scoped TensorProduct

noncomputable section

attribute [local instance] homDecEq

namespace FurtherTheory.RTDefect.CubicPair

/-- The cocycle of the cubic braiding, or the trivial one. -/
abbrev braidingCocycle : Bool → mulAbelianCocycles₃ (Multiplicative (ZMod 3)) (ZMod 7)ˣ
  | true => CyclicLift.cocycle
  | false => 1

/-- The category of a region: `⟨true⟩` is cubic and `⟨false⟩` trivial. -/
abbrev Category (b : ULift.{1} Bool) : Type 1 :=
  VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle (braidingCocycle b.down))

/-- Its twist. -/
abbrev twist (b : ULift.{1} Bool) : 𝟭 (Category b) ≅ 𝟭 (Category b) :=
  VecG.twist (braidingCocycle b.down)

/-- It is a twist. -/
theorem isTwist (b : ULift.{1} Bool) : IsTwist (twist b) :=
  VecG.isTwist_twist _

/-- The category is semisimple. -/
theorem isSplitSemisimple (b : ULift.{1} Bool) : IsSplitSemisimple (ZMod 7) (Category b) :=
  IsSplitSemisimple.vecG _

/-- The constructed folded products. -/
abbrev folded (a b : ULift.{1} Bool) : FoldedProduct (ZMod 7) (twist a) (twist b) :=
  constructedFoldedProduct (k := ZMod 7) (isTwist a) (isTwist b) (isSplitSemisimple a)
    (isSplitSemisimple b)

/-- The constructed products of regions. -/
abbrev regions {n : ℕ} (f : Fin n → ULift.{1} Bool) :
    RegionProduct (ZMod 7) (C := fun a => Category (f a)) fun a => twist (f a) :=
  constructedRegionProduct (k := ZMod 7) (θ := fun a => twist (f a)) (fun a => isTwist (f a))
    fun a => isSplitSemisimple (f a)

/-- The twist of the trivial region is the identity. -/
theorem twist_trivial (X : Category ⟨false⟩) : (twist ⟨false⟩).hom.app X = 𝟙 X := by
  refine VecG.hom_ext fun i j => ?_
  rw [VecG.mat_twist_hom_app]
  rfl

/-- The values of the cubic twist are `1` and `2`. -/
theorem cubic_values (g : Multiplicative (ZMod 3)) :
    ((CyclicLift.cocycle.1.2 g g : (ZMod 7)ˣ) : ZMod 7) = 1 ∨
      ((CyclicLift.cocycle.1.2 g g : (ZMod 7)ˣ) : ZMod 7) = 2 := by
  revert g
  decide

/-- The entries of the inverse twist. -/
theorem mat_inv_twist (Y : Category ⟨true⟩) (i j : Y.ι) :
    VecG.mat ((twist ⟨true⟩).app Y).inv i j = if i = j then
      (((CyclicLift.cocycle.1.2 (Y.deg i) (Y.deg i) : (ZMod 7)ˣ) : ZMod 7))⁻¹ else 0 := by
  have h : VecG.mat ((twist ⟨true⟩).hom.app Y ≫ (twist ⟨true⟩).inv.app Y) i j =
      VecG.mat (𝟙 Y) i j :=
    congrArg (fun f => VecG.mat f i j) ((twist ⟨true⟩).hom_inv_id_app Y)
  rw [VecG.twist_hom_app] at h
  rw [VecG.mat_mono_comp, VecG.mat_id_apply] at h
  split_ifs at h ⊢ with hij
  · exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h)
  · exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)

/-- The inverse twist of the cubic region has the values `1` and `4`. -/
theorem inv_twist_quadratic (Y : Category ⟨true⟩) :
    (((twist ⟨true⟩).app Y).inv - 𝟙 _) ≫
      (((twist ⟨true⟩).app Y).inv - (4 : ZMod 7) • 𝟙 _) = 0 := by
  refine VecG.hom_ext fun i l => ?_
  rw [VecG.mat_comp_apply, VecG.mat_zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [VecG.mat_sub_apply, VecG.mat_sub_apply, VecG.mat_smul_apply, mat_inv_twist, mat_inv_twist]
  change ((if i = j then _ else 0) - VecG.mat (𝟙 Y) i j) *
    ((if j = l then _ else 0) - (4 : ZMod 7) * VecG.mat (𝟙 Y) j l) = 0
  rw [VecG.mat_id_apply, VecG.mat_id_apply]
  split_ifs with h₁ h₂
  · subst h₁ h₂
    rcases cubic_values (Y.deg i) with h | h <;> rw [h]
    · rw [inv_one, sub_self, zero_mul]
    · rw [show (2 : ZMod 7)⁻¹ = 4 from inv_eq_of_mul_eq_one_right (by decide), mul_one, sub_self,
        mul_zero]
  all_goals simp only [mul_zero, zero_mul, sub_zero]

/-- The group algebra of the cubic region paired with the trivial one. -/
abbrev pairedAll : (folded ⟨true⟩ ⟨false⟩).carrier :=
  (folded ⟨true⟩ ⟨false⟩).pairing.obj ((all : Category ⟨true⟩), 𝟙_ (Category ⟨false⟩))

/-- Its twist has the values `1` and `2` and is not the identity. -/
theorem twist_pairedAll :
    ((folded ⟨true⟩ ⟨false⟩).twist.hom.app pairedAll - 𝟙 _) ≫
        ((folded ⟨true⟩ ⟨false⟩).twist.hom.app pairedAll - (2 : ZMod 7) • 𝟙 _) = 0 ∧
      (folded ⟨true⟩ ⟨false⟩).twist.hom.app pairedAll ≠ 𝟙 _ := by
  let A : Category ⟨true⟩ := all
  let t : A ⟶ A := (twist ⟨true⟩).hom.app A
  obtain ⟨e, he⟩ := (folded ⟨true⟩ ⟨false⟩).isDeligneProduct.exists_homEquiv A A
    (𝟙_ (Category ⟨false⟩)) (𝟙_ (Category ⟨false⟩))
  have h1 : ((twist ⟨false⟩).symm.hom.app (𝟙_ (Category ⟨false⟩))) = 𝟙 _ := by
    have h := (twist ⟨false⟩).hom_inv_id_app (𝟙_ (Category ⟨false⟩))
    rw [twist_trivial] at h
    exact (Category.id_comp _).symm.trans h
  have hτ : e (t ⊗ₜ[ZMod 7] 𝟙 _) = (folded ⟨true⟩ ⟨false⟩).twist.hom.app pairedAll := by
    rw [he, (folded ⟨true⟩ ⟨false⟩).isProdTwist A (𝟙_ _), h1]
    rfl
  have hid : e (𝟙 A ⊗ₜ[ZMod 7] 𝟙 _) = 𝟙 pairedAll := by
    rw [he]
    exact (folded ⟨true⟩ ⟨false⟩).pairing.map_id _
  have hq : (t - 𝟙 A) ≫ (t - (2 : ZMod 7) • 𝟙 A) = 0 := by decide
  refine ⟨?_, fun h => ?_⟩
  · have ha : e ((t - 𝟙 A) ⊗ₜ[ZMod 7] 𝟙 _) =
        (folded ⟨true⟩ ⟨false⟩).twist.hom.app pairedAll - 𝟙 _ := by
      rw [TensorProduct.sub_tmul, map_sub, hτ, hid]
      rfl
    have hb : e ((t - (2 : ZMod 7) • 𝟙 A) ⊗ₜ[ZMod 7] 𝟙 _) =
        (folded ⟨true⟩ ⟨false⟩).twist.hom.app pairedAll - (2 : ZMod 7) • 𝟙 _ := by
      rw [TensorProduct.sub_tmul, map_sub, ← TensorProduct.smul_tmul', map_smul, hτ, hid]
      rfl
    refine (congrArg₂ (· ≫ ·) ha.symm hb.symm).trans ?_
    rw [he, he, ← Functor.map_comp]
    rw [show Prod.mkHom (t - 𝟙 A) (𝟙 (𝟙_ (Category ⟨false⟩))) ≫
        Prod.mkHom (t - (2 : ZMod 7) • 𝟙 A) (𝟙 _) = Prod.mkHom 0 (𝟙 _) from
      Prod.ext hq (Category.comp_id _), ← he, TensorProduct.zero_tmul, map_zero]
  · have h' : t ⊗ₜ[ZMod 7] 𝟙 (𝟙_ (Category ⟨false⟩)) = 𝟙 A ⊗ₜ[ZMod 7] 𝟙 _ :=
      e.injective (hτ.trans (h.trans hid.symm))
    have h₁ := congrArg (TensorProduct.lift ((LinearMap.mul (ZMod 7) (ZMod 7)).compl₁₂
      ({ toFun := fun g => VecG.mat g (1 : ZMod 3) (1 : ZMod 3)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (A ⟶ A) →ₗ[ZMod 7] ZMod 7)
      ({ toFun := fun g => VecG.mat g PUnit.unit PUnit.unit
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        (𝟙_ (Category ⟨false⟩) ⟶ 𝟙_ (Category ⟨false⟩)) →ₗ[ZMod 7] ZMod 7))) h'
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply] at h₁
    revert h₁
    change VecG.mat t (1 : ZMod 3) (1 : ZMod 3) *
      VecG.mat (𝟙 (𝟙_ (Category ⟨false⟩))) PUnit.unit PUnit.unit ≠
        VecG.mat (𝟙 A) (1 : ZMod 3) (1 : ZMod 3) *
      VecG.mat (𝟙 (𝟙_ (Category ⟨false⟩))) PUnit.unit PUnit.unit
    decide

end FurtherTheory.RTDefect.CubicPair

end
