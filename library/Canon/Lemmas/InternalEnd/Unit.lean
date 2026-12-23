/-
The unit of the algebra of internal endomorphisms of a simple object.
-/
import Canon.Lemmas.InternalEnd.Basic
import Canon.Lemmas.Ostrik.Symmetry
import Canon.Lemmas.TensorCat.FusionSubcategory

/-!
# The unit of an algebra of internal endomorphisms

Let a fusion category `C` over an algebraically closed field `k` act bilinearly on a locally
finite `k`-linear category `M`, and let `A` be an algebra of internal endomorphisms of an object
`X` of `M`.

* `TensorCat.InternalHom.homLinearEquiv`: the representing bijection of an internal Hom, as a
  linear isomorphism.
* `TensorCat.InternalEnd.exists_eq_smul_one`, `TensorCat.InternalEnd.finrank_unit_hom`: for a
  simple object `X`, every morphism from the unit object to `A` is a scalar multiple of the unit
  of `A`, and these morphisms form a space of dimension one.
* `TensorCat.InternalEnd.exists_retraction_one`: for `X` non-zero, the unit of `A` has a
  retraction, so the unit object is a retract of `A`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

universe w v₁ u₁ v₂ u₂

section Linear

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The representing bijection of an internal Hom, for a bilinear action, as a linear
isomorphism from the morphisms `Z ⊙ₗ X ⟶ Y` to the morphisms `Z ⟶ Hom(X, Y)`. -/
def InternalHom.homLinearEquiv {X Y : M} (h : InternalHom C X Y) (Z : C) :
    (Z ⊙ₗ X ⟶ Y) ≃ₗ[k] (Z ⟶ h.obj) where
  toFun := h.homEquiv Z
  map_add' a b := InternalHom.homEquiv_add _
    (fun f g => ActionLinear.add_actionHomLeft (k := k) f g X) a b
  map_smul' r a := InternalHom.homEquiv_smul _
    (fun r _ _ f => ActionLinear.smul_actionHomLeft (k := k) r f X) r a
  invFun := (h.homEquiv Z).symm
  left_inv := (h.homEquiv Z).left_inv
  right_inv := (h.homEquiv Z).right_inv

/-- The linear equivalence `homLinearEquiv` is the function `homEquiv`. -/
@[simp]
theorem InternalHom.homLinearEquiv_apply {X Y : M} (h : InternalHom C X Y) (Z : C)
    (g : Z ⊙ₗ X ⟶ Y) : h.homLinearEquiv k Z g = h.homEquiv Z g :=
  rfl

include k in
/-- The unit of an algebra of internal endomorphisms of a non-zero object is not zero. -/
theorem InternalEnd.one_ne_zero {X : M} (hX : ¬ IsZero X) (A : InternalEnd C X) :
    η[A.obj] ≠ 0 := by
  intro h0
  apply hX
  rw [IsZero.iff_id_eq_zero, ← (λₗ[C] X).inv_hom_id, ← A.one_ev, h0]
  have h : (0 : 𝟙_ C ⟶ A.obj) ⊵ₗ X = 0 := by
    have := ActionLinear.smul_actionHomLeft (k := k) (0 : k) (0 : 𝟙_ C ⟶ A.obj) X
    rwa [zero_smul, zero_smul] at this
  rw [h, zero_comp, comp_zero]

end Linear

section Simple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M]

/-- For a simple object `X`, every morphism from the unit object to an algebra of internal
endomorphisms of `X` is a scalar multiple of the unit of the algebra. -/
theorem InternalEnd.exists_eq_smul_one {X : M} [Simple X] (A : InternalEnd C X)
    (f : 𝟙_ C ⟶ A.obj) : ∃ a : k, f = a • η[A.obj] := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k X inferInstance
    ((λₗ[C] X).inv ≫ (A.homEquiv (𝟙_ C)).symm f)
  refine ⟨a, ?_⟩
  have h1 : (A.homEquiv (𝟙_ C)).symm f = a • (λₗ[C] X).hom := by
    rw [← cancel_epi (λₗ[C] X).inv, ha, Linear.comp_smul, Iso.inv_hom_id]
  have h2 : f = A.toInternalHom.homLinearEquiv k (𝟙_ C) (a • (λₗ[C] X).hom) := by
    rw [← h1]
    exact ((A.homEquiv (𝟙_ C)).apply_symm_apply f).symm
  rw [h2, map_smul]
  congr 1
  exact A.mul_one_eq.2.symm

/-- For a simple object `X`, the morphisms from the unit object to an algebra of internal
endomorphisms of `X` form a space of dimension one. -/
theorem InternalEnd.finrank_unit_hom {X : M} [Simple X] (A : InternalEnd C X) :
    Module.finrank k (𝟙_ C ⟶ A.obj) = 1 := by
  have hX : ¬ IsZero X := Simple.not_isZero X
  exact finrank_eq_one η[A.obj] (A.one_ne_zero k hX)
    fun f => (A.exists_eq_smul_one k f).imp fun _ h => h.symm

end Simple

section Fusion

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- The unit of an algebra of internal endomorphisms of a non-zero object has a retraction:
the unit object is a retract of the algebra. -/
theorem InternalEnd.exists_retraction_one {X : M} (hX : ¬ IsZero X) (A : InternalEnd C X) :
    ∃ r : A.obj ⟶ 𝟙_ C, η[A.obj] ≫ r = 𝟙 (𝟙_ C) := by
  refine exists_retraction_unit_of_isFusion k A.obj fun hA => ?_
  exact A.one_ne_zero k hX (hA.eq_of_tgt _ _)

end Fusion

end TensorCat
