import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Bases of the maps from the images under a functor

Let `L` be an additive functor. Finitely many maps `L (M i) ⟶ N` are a basis, if every map from an
image `L X` to `N` is uniquely the sum of the composites with the images of maps `X ⟶ M i`. These
maps are the coefficients.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsImageBasis`: the maps are a basis.
* `FurtherNotions.WebsterWilliamson.IsImageBasis.coefficient`: the coefficients of a map.

## Main results

* `FurtherNotions.WebsterWilliamson.isImageBasis_iff_isIso`: for a functor with a right adjoint, the
  maps are a basis if and only if their adjuncts make the target a direct sum.
* `FurtherNotions.WebsterWilliamson.IsImageBasis.coefficients_comp`: the products of coefficients do not
  depend on the order of two bases.
-/

open CategoryTheory Limits

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]

/-- Every map from an image under `L` is uniquely a sum of composites with the maps `ξ i`. -/
def IsImageBasis (L : C ⥤ D) {ι : Type*} [Fintype ι] {M : ι → C} {N : D}
    (ξ : ∀ i, L.obj (M i) ⟶ N) : Prop :=
  ∀ (X : C) (z : L.obj X ⟶ N), ∃! y : ∀ i, X ⟶ M i, ∑ i, L.map (y i) ≫ ξ i = z

namespace IsImageBasis

variable {L : C ⥤ D} {ι : Type*} [Fintype ι] {M : ι → C} {N : D} {ξ : ∀ i, L.obj (M i) ⟶ N}
  (h : IsImageBasis L ξ) {X Y : C}

/-- The coefficients of a map in a basis. -/
def coefficient (z : L.obj X ⟶ N) : ∀ i, X ⟶ M i :=
  (h X z).choose

/-- A map is the sum of the products of its coefficients with the basis. -/
theorem sum_coefficient (z : L.obj X ⟶ N) : ∑ i, L.map (h.coefficient z i) ≫ ξ i = z :=
  (h X z).choose_spec.1

variable {h} in
/-- The coefficients are unique. -/
theorem coefficient_eq {y : ∀ i, X ⟶ M i} {z : L.obj X ⟶ N} (hy : ∑ i, L.map (y i) ≫ ξ i = z) :
    h.coefficient z = y :=
  ((h X z).choose_spec.2 y hy).symm

/-- The coefficients are natural. -/
theorem coefficient_comp (f : Y ⟶ X) (z : L.obj X ⟶ N) (i : ι) :
    h.coefficient (L.map f ≫ z) i = f ≫ h.coefficient z i :=
  congrFun (h.coefficient_eq (y := fun i ↦ f ≫ h.coefficient z i) (by
    simp_rw [L.map_comp, Category.assoc]
    rw [← Preadditive.comp_sum, h.sum_coefficient])) i

include h in
/-- A family of maps that are isomorphic to a basis is a basis. -/
theorem of_iso {M' : ι → C} {N' : D} (e : ∀ i, M' i ≅ M i) (e' : N ≅ N')
    {ξ' : ∀ i, L.obj (M' i) ⟶ N'} (hξ : ∀ i, ξ' i = L.map (e i).hom ≫ ξ i ≫ e'.hom) :
    IsImageBasis L ξ' := by
  intro X z
  have h₁ (y : ∀ i, X ⟶ M' i) : ∑ i, L.map (y i) ≫ ξ' i =
      (∑ i, L.map (y i ≫ (e i).hom) ≫ ξ i) ≫ e'.hom := by
    simp [Preadditive.sum_comp, hξ]
  obtain ⟨y, hy, hu⟩ := h X (z ≫ e'.inv)
  refine ⟨fun i ↦ y i ≫ (e i).inv, ?_, fun y' hy' ↦ funext fun i ↦ ?_⟩
  · simp only [h₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (· ≫ e'.hom) hy).trans (by simp)
  · rw [← hu (fun i ↦ y' i ≫ (e i).hom) ((Iso.eq_comp_inv e').2 ((h₁ y').symm.trans hy'))]
    simp

end IsImageBasis

/-- The products of two bases are a basis. -/
theorem IsImageBasis.eq_of_sum_eq {C : Type*} [Category* C] [Preadditive C] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {N Y : C} {M : ι → C} {X : ι → κ → C} {ξ : ∀ i, M i ⟶ N}
    {ζ : ∀ i j, X i j ⟶ M i} (hξ : IsImageBasis (𝟭 C) ξ) (hζ : ∀ i, IsImageBasis (𝟭 C) (ζ i))
    {p q : ∀ i j, Y ⟶ X i j}
    (h : ∑ i, ∑ j, p i j ≫ ζ i j ≫ ξ i = ∑ i, ∑ j, q i j ≫ ζ i j ≫ ξ i) : p = q := by
  have h₁ (p : ∀ i j, Y ⟶ X i j) : ∑ i, ∑ j, p i j ≫ ζ i j ≫ ξ i =
      ∑ i, (∑ j, p i j ≫ ζ i j) ≫ ξ i := by
    simp [Preadditive.sum_comp]
  rw [h₁, h₁] at h
  have h₂ := (hξ Y _).unique h rfl
  exact funext fun i ↦ (hζ i Y _).unique (congrFun h₂ i) rfl

section Squares

variable {C : Type*} [Category* C] [Preadditive C] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {Q N T : C} {Q' N' : ι → C} {X : ι → κ → C} {l : Q ⟶ N} {ξ : ∀ i, Q' i ⟶ N} {a : ∀ i, Q ⟶ Q' i}
  (ha : ∑ i, a i ≫ ξ i = l) {l' : ∀ i, Q' i ⟶ N' i} {ζ : ∀ i j, X i j ⟶ N' i}
  {a' : ∀ i j, Q' i ⟶ X i j} (ha' : ∀ i, ∑ j, a' i j ≫ ζ i j = l' i) {p : N ⟶ T}
  {p' : ∀ i, N' i ⟶ T} (h : ∀ i, ξ i ≫ p = l' i ≫ p' i)

include ha ha' h

/-- The products of the coefficients of two maps. -/
theorem sum_coefficients_comp : ∑ i, ∑ j, (a i ≫ a' i j) ≫ ζ i j ≫ p' i = l ≫ p := by
  rw [← ha, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Category.assoc, h, ← ha', Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Category.assoc]

/-- If a map has products of coefficients with respect to the products of two bases in two ways,
then these agree. -/
theorem IsImageBasis.coefficients_comp (hp' : IsImageBasis (𝟭 C) p')
    (hζ : ∀ i, IsImageBasis (𝟭 C) (ζ i)) {N₁ : C} {Q₁ N₁' : κ → C} {l₁ : Q ⟶ N₁}
    {ξ₁ : ∀ j, Q₁ j ⟶ N₁} {a₁ : ∀ j, Q ⟶ Q₁ j} (ha₁ : ∑ j, a₁ j ≫ ξ₁ j = l₁)
    {l₁' : ∀ j, Q₁ j ⟶ N₁' j} {ζ₁ : ∀ j i, X i j ⟶ N₁' j} {a₁' : ∀ j i, Q₁ j ⟶ X i j}
    (ha₁' : ∀ j, ∑ i, a₁' j i ≫ ζ₁ j i = l₁' j) {p₁ : N₁ ⟶ T} {p₁' : ∀ j, N₁' j ⟶ T}
    (h₁ : ∀ j, ξ₁ j ≫ p₁ = l₁' j ≫ p₁' j) (hl : l ≫ p = l₁ ≫ p₁)
    (hζ' : ∀ i j, ζ i j ≫ p' i = ζ₁ j i ≫ p₁' j) (i : ι) (j : κ) :
    a i ≫ a' i j = a₁ j ≫ a₁' j i := by
  refine congrFun (congrFun (hp'.eq_of_sum_eq hζ (p := fun i j ↦ a i ≫ a' i j)
    (q := fun i j ↦ a₁ j ≫ a₁' j i) ?_) i) j
  rw [sum_coefficients_comp ha ha' h, hl, ← sum_coefficients_comp ha₁ ha₁' h₁, Finset.sum_comm]
  simp only [hζ']

end Squares

section Adjunction

variable [Preadditive C] {L : C ⥤ D} [L.Additive] {R : D ⥤ C} (adj : L ⊣ R) {ι : Type} [Fintype ι]
  {M : ι → C} [HasBiproduct M] {N : D} (ξ : ∀ i, L.obj (M i) ⟶ N)

/-- The sum of the adjuncts of finitely many maps. -/
def sumAdjunct : ⨁ M ⟶ R.obj N :=
  biproduct.desc fun i ↦ adj.homEquiv _ _ (ξ i)

/-- The adjunct of a composite with the sum of the adjuncts. -/
theorem homEquiv_symm_lift_sumAdjunct {X : C} (y : ∀ i, X ⟶ M i) :
    (adj.homEquiv _ _).symm (biproduct.lift y ≫ sumAdjunct adj ξ) = ∑ i, L.map (y i) ≫ ξ i := by
  have h (i : ι) : L.map (adj.homEquiv _ _ (ξ i)) ≫ adj.counit.app N = ξ i :=
    (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
  rw [sumAdjunct, biproduct.lift_desc, adj.homEquiv_counit, L.map_sum, Preadditive.sum_comp]
  simp_rw [L.map_comp, Category.assoc, h]

/-- The maps from the image of an object have unique coefficients, if and only if every map to the
direct image of the target factors uniquely through the direct sum. -/
theorem existsUnique_iff_bijective (X : C) :
    (∀ z : L.obj X ⟶ N, ∃! y : ∀ i, X ⟶ M i, ∑ i, L.map (y i) ≫ ξ i = z) ↔
      Function.Bijective fun f : X ⟶ ⨁ M ↦ f ≫ sumAdjunct adj ξ := by
  let e : (∀ i, X ⟶ M i) ≃ (X ⟶ ⨁ M) :=
    { toFun y := biproduct.lift y
      invFun f i := f ≫ biproduct.π M i
      left_inv y := funext fun i ↦ biproduct.lift_π ..
      right_inv f := biproduct.hom_ext _ _ fun i ↦ biproduct.lift_π .. }
  have h : (fun y : ∀ i, X ⟶ M i ↦ ∑ i, L.map (y i) ≫ ξ i) =
      (adj.homEquiv _ _).symm ∘ (fun f ↦ f ≫ sumAdjunct adj ξ) ∘ e :=
    funext fun y ↦ (homEquiv_symm_lift_sumAdjunct adj ξ y).symm
  rw [← Function.bijective_iff_existsUnique, h, (Equiv.bijective _).of_comp_iff',
    Function.Bijective.of_comp_iff _ e.bijective]

/-- The maps are a basis, if their adjuncts make the target a direct sum. -/
theorem isImageBasis_iff_isIso : IsImageBasis L ξ ↔ IsIso (sumAdjunct adj ξ) :=
  (forall_congr' fun X ↦ existsUnique_iff_bijective adj ξ X).trans
    (isIso_iff_yoneda_map_bijective _).symm

end Adjunction

end FurtherNotions.WebsterWilliamson
