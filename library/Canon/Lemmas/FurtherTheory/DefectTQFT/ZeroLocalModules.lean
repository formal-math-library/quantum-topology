import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FRS.Frobenius
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.Modular
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal

/-!
# The zero algebra and its local modules

The zero object is a commutative Δ-separable symmetric Frobenius algebra that is not haploid.
Its local modules form a category without non-zero objects, which is ribbon and not fusion.

* `FurtherTheory.ZeroLocalModules.frobenius`: the Frobenius algebra on a zero object.
* `FurtherTheory.ZeroLocalModules.not_isModular`: no twist makes its local modules modular.
-/

noncomputable section

namespace FurtherTheory.ZeroLocalModules

open CategoryTheory MonoidalCategory Limits MonObj ComonObj TensorCat

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The product of a zero object with any object is zero. -/
theorem isZero_tensor {Z : C} (hZ : IsZero Z) (X : C) : IsZero (Z ⊗ X) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero Z).1 hZ,
    MonoidalPreadditive.zero_whiskerRight]

/-- A zero object is a Frobenius algebra, with all structure maps zero. -/
@[implicit_reducible]
def frobenius {Z : C} (hZ : IsZero Z) : FrobeniusObj Z where
  one := 0
  mul := 0
  one_mul := hZ.eq_of_tgt _ _
  mul_one := hZ.eq_of_tgt _ _
  mul_assoc := hZ.eq_of_tgt _ _
  counit := 0
  comul := 0
  counit_comul := hZ.eq_of_src _ _
  comul_counit := hZ.eq_of_src _ _
  comul_assoc := hZ.eq_of_src _ _
  mul_comul := (isZero_tensor hZ Z).eq_of_src _ _
  mul_comul' := (isZero_tensor hZ Z).eq_of_src _ _

variable [BraidedCategory C] {Z : C} (hZ : IsZero Z)

/-- The zero algebra is commutative. -/
theorem isCommMonObj : letI := frobenius hZ; IsCommMonObj Z :=
  letI := frobenius hZ
  ⟨hZ.eq_of_tgt _ _⟩

omit [BraidedCategory C] in
/-- The zero algebra is Δ-separable symmetric for every pivotal structure. -/
theorem isDeltaSeparableSymmetric [RightRigidCategory C] [PivotalCategoryB C] :
    letI := frobenius hZ; IsDeltaSeparableSymmetric Z :=
  letI := frobenius hZ
  ⟨hZ.eq_of_src _ _, hZ.eq_of_src _ _⟩

include hZ in
/-- Every module over the zero algebra is zero. -/
theorem isZero_module [MonObj Z] (M : LocalMod Z) : IsZero M.X := by
  have h0 : (η : 𝟙_ C ⟶ Z) = 0 := hZ.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (ρ_ M.X).hom, Category.comp_id, ← M.act_one,
    h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
    zero_comp]

include hZ in
/-- There is one morphism between two modules over the zero algebra. -/
theorem hom_eq [MonObj Z] {M N : LocalMod Z} (f g : M ⟶ N) : f = g :=
  Subtype.ext ((isZero_module hZ M).eq_of_src _ _)

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Every module over the zero algebra is dual to itself, by zero morphisms. -/
@[implicit_reducible]
def rightRigid : letI := frobenius hZ; letI := isCommMonObj hZ;
    RightRigidCategory (LocalMod Z) :=
  letI := frobenius hZ
  letI := isCommMonObj hZ
  { rightDual := fun M =>
      { rightDual := M
        exact :=
          { coevaluation' := 0
            evaluation' := 0
            coevaluation_evaluation' := hom_eq hZ _ _
            evaluation_coevaluation' := hom_eq hZ _ _ } } }

/-- The trivial twist is a ribbon structure of the modules over the zero algebra. -/
theorem isRibbon : letI := frobenius hZ; letI := isCommMonObj hZ; letI := rightRigid hZ;
    IsRibbon (Iso.refl (𝟭 (LocalMod Z))) :=
  letI := frobenius hZ
  ⟨fun _ _ => hom_eq hZ _ _, fun _ => hom_eq hZ _ _⟩

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The modules over the zero algebra are ribbon equivalent to themselves. -/
theorem isRibbonEquivalent : letI := frobenius hZ; letI := isCommMonObj hZ;
    letI := rightRigid hZ;
    IsRibbonEquivalent k (Iso.refl (𝟭 (LocalMod Z))) (Iso.refl (𝟭 (LocalMod Z))) :=
  letI := frobenius hZ
  letI := isCommMonObj hZ
  letI := rightRigid hZ
  ⟨isRibbon hZ, isRibbon hZ, 𝟭 _, inferInstance,
    IsTensorFunctor.of_isEquivalence (k := k) (𝟭 (LocalMod Z)), inferInstance,
    fun _ => hom_eq hZ _ _⟩

/-- The unit of the category of modules over the zero algebra is zero, so no automorphism of
its identity is modular. -/
theorem not_isModular : letI := frobenius hZ; letI := isCommMonObj hZ; letI := rightRigid hZ;
    ∀ θ : 𝟭 (LocalMod Z) ≅ 𝟭 (LocalMod Z), ¬ IsModular k θ := by
  intro _ h
  let _ := frobenius hZ
  have := isCommMonObj hZ
  have := h.1.1
  have := IsFusion.simple_unit k (LocalMod Z)
  exact id_nonzero (𝟙_ (LocalMod Z)) (hom_eq hZ _ _)

end FurtherTheory.ZeroLocalModules

end
