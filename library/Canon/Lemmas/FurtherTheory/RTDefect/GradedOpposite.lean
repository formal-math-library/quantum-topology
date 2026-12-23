/-
The group algebra at a wall and its opposite.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedSurface
import Canon.Lemmas.FurtherTheory.RTDefect.PairAlgebra

/-!
# The group algebra at a wall and its opposite

The group algebra of the lines graded by `ℤ/3` is not commutative for the braiding `2 ^ (x y)`, and
neither is it as the label of a surface or at a wall of the region.

* `FurtherTheory.RTDefect.braiding_mul_surface_ne`: the label of a surface.
* `FurtherTheory.RTDefect.braiding_mul_ne`: at a wall it differs from its opposite.
* `FurtherTheory.RTDefect.braiding_mul_of_rightAction`: a criterion for commutativity.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat
open DefectTQFT.RTDefect DefectTQFT.RTDefect.GradedAlgebra

noncomputable section

namespace FurtherTheory.RTDefect

open scoped CategoryTheory.Obj in
/-- A braided functor carries an algebra to a commutative one only where it does not tell the
product from the exchanged one. -/
theorem map_braiding_mul {A B : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    [Category* B] [MonoidalCategory B] [BraidedCategory B] (F : A ⥤ B) [F.Braided] (X : A)
    [MonObj X] (h : (β_ (F.obj X) (F.obj X)).hom ≫ μ[F.obj X] = μ[F.obj X]) :
    F.map ((β_ X X).hom ≫ μ[X]) = F.map μ[X] := by
  simp only [Functor.obj.μ_def] at h
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, cancel_epi] at h
  exact h

/-- If the left multiplication of an algebra is also a right action after the inverse braiding, then
the algebra is commutative. -/
theorem braiding_mul_of_rightAction {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] {A M : D} [MonObj A] (f : M ≅ A) {a : A ⊗ M ⟶ M}
    (hf : a ≫ f.hom = A ◁ f.hom ≫ μ[A])
    (h : M ◁ μ[A] ≫ (β_ A M).inv ≫ a =
      (α_ M A A).inv ≫ ((β_ A M).inv ≫ a) ▷ A ≫ (β_ A M).inv ≫ a) :
    (β_ A A).hom ≫ μ[A] = μ[A] := by
  have hr : (β_ A M).inv ≫ a ≫ f.hom = f.hom ▷ A ≫ (β_ A A).inv ≫ μ[A] := by
    rw [hf, ← BraidedCategory.braiding_inv_naturality_left_assoc]
  have h1 : η[A] ▷ A ≫ (β_ A A).inv ≫ μ[A] = (λ_ A).hom := by
    rw [BraidedCategory.braiding_inv_naturality_left_assoc, MonObj.mul_one,
      braiding_inv_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : (η[A] ≫ f.inv) ▷ A ≫ (β_ A M).inv ≫ a = (λ_ A).hom ≫ f.inv := by
    rw [← cancel_mono f.hom]
    simp only [Category.assoc, hr, comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]
    rw [← comp_whiskerRight_assoc f.inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, h1]
  have h3 := congrArg ((η[A] ≫ f.inv) ▷ (A ⊗ A) ≫ · ≫ f.hom) h
  simp only [Category.assoc] at h3
  rw [← whisker_exchange_assoc, reassoc_of% h2, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, h2, hr, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc f.inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Category.comp_id, leftUnitor_naturality, ← Category.assoc (α_ _ _ _).inv,
    ← leftUnitor_tensor_hom, cancel_epi] at h3
  conv_lhs => rw [h3, Iso.hom_inv_id_assoc]

attribute [local instance] GradedAlgebra.frobenius homDecEq FrobeniusObj.instTensorUnit

section Surface

attribute [local instance] pairBraided pairingBraided pairAlgebra TensorCat.matCompletionLinear

/-- As the label of a surface the group algebra is not commutative either. -/
theorem braiding_mul_surface_ne :
    (β_ surface.obj surface.obj).hom ≫ μ[surface.obj] ≠ μ[surface.obj] := by
  intro h
  have h := map_braiding_mul (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)) pairObj h
  obtain ⟨e, he⟩ := (DeligneProduct.isDeligneProduct_box (ZMod 7) Graded
    (RevBraided Graded)).exists_homEquiv (all ⊗ all) all (𝟙_ (RevBraided Graded) ⊗ 𝟙_ _)
      (𝟙_ (RevBraided Graded))
  have h' := e.injective ((he _ _).trans (h.trans (he _ _).symm))
  have h₁ := congrArg (TensorProduct.lift ((LinearMap.mul (ZMod 7) (ZMod 7)).compl₁₂
    ({ toFun := fun g => VecG.mat g (((1 : ZMod 3), (2 : ZMod 3))) (0 : ZMod 3)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (all ⊗ all ⟶ all) →ₗ[ZMod 7] ZMod 7)
    ({ toFun := fun g => VecG.mat (g : 𝟙_ Graded ⊗ 𝟙_ Graded ⟶ 𝟙_ Graded)
         (PUnit.unit, PUnit.unit) PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (𝟙_ (RevBraided Graded) ⊗ 𝟙_ _ ⟶ 𝟙_ (RevBraided Graded)) →ₗ[ZMod 7] ZMod 7))) h'
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply] at h₁
  revert h₁
  change VecG.mat ((β_ all all).hom ≫ μ[all]) (((1 : ZMod 3), (2 : ZMod 3))) (0 : ZMod 3) *
      VecG.mat ((β_ (𝟙_ Graded) (𝟙_ Graded)).inv ≫ (λ_ (𝟙_ Graded)).hom) (PUnit.unit, PUnit.unit)
        PUnit.unit ≠ VecG.mat μ[all] (((1 : ZMod 3), (2 : ZMod 3))) (0 : ZMod 3) *
      VecG.mat (λ_ (𝟙_ Graded)).hom (PUnit.unit, PUnit.unit) PUnit.unit
  decide

end Surface

/-- At a wall the group algebra differs from its opposite. -/
theorem braiding_mul_ne {D : Type 1} [Category.{0} D] [MonoidalCategory D] [BraidedCategory D]
    (F G : Graded ⥤ D) [F.Braided] [G.Braided]
    (hF : Function.Injective (F.map : (all ⊗ all ⟶ all) → _)) (H : gradedProduct.carrier ⥤ D)
    [H.Monoidal] (e : gradedProduct.pairing ⋙ H ≅ F.prod G ⋙ RefinedNotions.foldedTensor D)
    (he : NatTrans.IsMonoidal e.hom) :
    let A := H.mapMon.obj ⟨surface.obj⟩
    (β_ A.X A.X).hom ≫ μ[A.X] ≠ μ[A.X] := by
  intro A h
  let B : Mon D := F.mapMon.obj ⟨all⟩
  let φ : A ≅ B := pairOneIso F G gradedProduct H e he ⟨all⟩
  have hm : μ[B.X] = (φ.inv.hom ⊗ₘ φ.inv.hom) ≫ μ[A.X] ≫ φ.hom.hom := by
    rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, ← Mon.comp_hom', Iso.inv_hom_id]
    simp
  have hB : (β_ B.X B.X).hom ≫ μ[B.X] = μ[B.X] := by
    rw [hm, ← BraidedCategory.braiding_naturality_assoc, reassoc_of% h]
  exact absurd (hF (map_braiding_mul F all hB)) (by decide)

end FurtherTheory.RTDefect

end
