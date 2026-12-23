/-
The trivial tensor subcategory of a semisimple tensor category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.CentralSeries
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# The trivial tensor subcategory of a semisimple tensor category

In a semisimple abelian monoidal category with duals, the direct summands of the finite direct sums
of copies of the unit object form a tensor Serre subcategory. So if every tensor Serre subcategory
of a semisimple tensor category contains all objects, then the category is tensor equivalent to the
category of finite-dimensional vector spaces.

* `FurtherNotions.UpperCentral.isSerreTensorSubcategory_unitSums`
* `FurtherNotions.UpperCentral.isTensorEquivalent_fgModuleCat_of_forall`
-/

namespace FurtherNotions.UpperCentral

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Pivotal CenterInduction

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

variable (C) in
/-- The objects whose identity is a finite sum of morphisms through the unit object, which are the
direct summands of the finite direct sums of copies of the unit object. -/
def unitSums : ObjectProperty C := fun X =>
  ∃ (J : Type) (_ : Fintype J) (i : J → (𝟙_ C ⟶ X)) (p : J → (X ⟶ 𝟙_ C)), ∑ j, p j ≫ i j = 𝟙 X

/-- A direct summand of an object of `unitSums C` lies in `unitSums C`. -/
theorem unitSums_of_retract {X Y : C} (r : Retract X Y) : unitSums C Y → unitSums C X := by
  rintro ⟨J, _, i, p, h⟩
  refine ⟨J, inferInstance, fun j => i j ≫ r.r, fun j => r.i ≫ p j, ?_⟩
  calc ∑ j, (r.i ≫ p j) ≫ i j ≫ r.r = r.i ≫ (∑ j, p j ≫ i j) ≫ r.r := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by rw [h, Category.id_comp, r.retract]

/-- In a semisimple abelian monoidal category the direct summands of the finite direct sums of
copies of the unit object form a Serre class. -/
theorem isSerreClass_unitSums [IsSemisimple C] : (unitSums C).IsSerreClass where
  exists_zero := ⟨_, isZero_zero C, Empty, inferInstance, nofun, nofun,
    (isZero_zero C).eq_of_src _ _⟩
  prop_of_mono {X Y} f _ hY := by
    obtain ⟨σ⟩ := Semisimple.nonempty_splitting_of_shortExact IsSemisimple.isSemisimpleObject
      (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
      { exact := ShortComplex.exact_cokernel f }
    exact unitSums_of_retract ⟨f, σ.r, σ.f_r⟩ hY
  prop_of_epi f _ hX := by
    have := IsSemisimple.isSplitEpi_of_epi f
    exact unitSums_of_retract ⟨section_ f, f, IsSplitEpi.id f⟩ hX
  prop_X₂_of_shortExact {S} hS := by
    rintro ⟨J, _, i, p, h⟩ ⟨J', _, i', p', h'⟩
    obtain ⟨σ⟩ :=
      Semisimple.nonempty_splitting_of_shortExact IsSemisimple.isSemisimpleObject S hS
    refine ⟨J ⊕ J', inferInstance, Sum.elim (fun j => i j ≫ S.f) fun j => i' j ≫ σ.s,
      Sum.elim (fun j => σ.r ≫ p j) fun j => S.g ≫ p' j, ?_⟩
    calc _ = σ.r ≫ (∑ j, p j ≫ i j) ≫ S.f + S.g ≫ (∑ j, p' j ≫ i' j) ≫ σ.s := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 S.X₂ := by rw [h, h', Category.id_comp, Category.id_comp, σ.id]

variable [MonoidalPreadditive C]

/-- The direct summands of the finite direct sums of copies of the unit object are closed under
tensor products and contain the unit object. -/
theorem isMonoidal_unitSums : (unitSums C).IsMonoidal where
  prop_unit := ⟨Unit, inferInstance, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩
  prop_tensor := by
    rintro X Y ⟨J, _, i, p, h⟩ ⟨J', _, i', p', h'⟩
    refine ⟨J × J', inferInstance, fun j => (λ_ (𝟙_ C)).inv ≫ (i j.1 ⊗ₘ i' j.2),
      fun j => (p j.1 ⊗ₘ p' j.2) ≫ (λ_ (𝟙_ C)).hom, ?_⟩
    calc _ = (∑ j, p j ≫ i j) ⊗ₘ (∑ j, p' j ≫ i' j) := by
          simp only [Fintype.sum_prod_type, sum_tensor, tensor_sum, Category.assoc,
            Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
          exact Finset.sum_comm
      _ = 𝟙 (X ⊗ Y) := by rw [h, h', id_tensorHom_id]

/-- A right dual of a direct summand of a finite direct sum of copies of the unit object is one. -/
theorem unitSums_rightDual (X Y : C) [ExactPairing X Y] : unitSums C X ↔ unitSums C Y := by
  constructor
  · rintro ⟨J, _, i, p, h⟩
    refine ⟨J, inferInstance, fun j => rightMate X Y (𝟙_ C) (𝟙_ C) (p j),
      fun j => rightMate (𝟙_ C) (𝟙_ C) X Y (i j), ?_⟩
    simp only [← rightMate_comp, ← rightMate_sum, h, rightMate_id]
  · rintro ⟨J, _, i, p, h⟩
    refine ⟨J, inferInstance, fun j => (rightMateEquiv (𝟙_ C) (𝟙_ C) X Y).symm (p j),
      fun j => (rightMateEquiv X Y (𝟙_ C) (𝟙_ C)).symm (i j), (rightMateEquiv X Y X Y).injective ?_⟩
    change rightMate X Y X Y _ = rightMate X Y X Y _
    rw [rightMate_sum, rightMate_id, ← h]
    exact Finset.sum_congr rfl fun j _ => (rightMate_comp (Y := 𝟙_ C) (Y' := 𝟙_ C) _ _).trans
      (congrArg₂ (· ≫ ·) ((rightMateEquiv (𝟙_ C) (𝟙_ C) X Y).apply_symm_apply (p j))
        ((rightMateEquiv X Y (𝟙_ C) (𝟙_ C)).apply_symm_apply (i j)))

/-- In a semisimple abelian monoidal category with duals, the direct summands of the finite direct
sums of copies of the unit object form a tensor Serre subcategory. -/
theorem isSerreTensorSubcategory_unitSums [IsSemisimple C] [RightRigidCategory C]
    [LeftRigidCategory C] : (unitSums C).IsSerreTensorSubcategory :=
  ⟨isSerreClass_unitSums, isMonoidal_unitSums, fun X hX =>
    ⟨(unitSums_rightDual X Xᘁ).1 hX, (unitSums_rightDual (ᘁX) X).2 hX⟩⟩

omit [MonoidalPreadditive C] in
/-- A semisimple tensor category all of whose objects lie in every tensor Serre subcategory is
tensor equivalent to the category of finite-dimensional vector spaces. -/
theorem isTensorEquivalent_fgModuleCat_of_forall (k : Type w) [Field k] [Linear k C]
    [IsTensor k C] [IsSemisimple C] [RightRigidCategory C] [LeftRigidCategory C]
    (h : ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → ∀ X, Q X) :
    IsTensorEquivalent k C (FGModuleCat.{w} k) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine isTensorEquivalent_fgModuleCat_of_sum_comp_eq_id fun X => ?_
  obtain ⟨J, _, i, p, hX⟩ := h _ isSerreTensorSubcategory_unitSums X
  let e := (Fintype.equivFin J).symm
  exact ⟨Fintype.card J, i ∘ e, p ∘ e, (e.sum_comp fun j => p j ≫ i j).trans hX⟩

end FurtherNotions.UpperCentral
