/-
The interchange law of the multiplication on the endomorphisms of the unit, and values of squares.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointPairing
import Canon.Lemmas.HigherFusion.GappedBoundary.MonoidalSquare

/-!
# Squares on the right unitor and the interchange of endomorphisms of the unit

A square `x ≫ r ⟶ r ≫ f` on the right unitor `r` of the unit `I` is determined by its value
`r⁻¹ ≫ x ≫ r ⟶ f`; the values of pasted squares are read off by
`HigherFusion.Conjugation.contract_squares`. Through the units of the multiplication of `End I`
the composition constraint of the tensor product is the interchange of the middle factors by
`endSwap`.

## Main definitions and results

* `HigherFusion.Reduction.squareValue`: the value, injective by `squareValue_injective`.
* `HigherFusion.Reduction.mulUnits`: the units of the multiplication, with their laws.
* `HigherFusion.Reduction.δ_mulFunctor_comparison`: the interchange law.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion.UnitBraiding
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M]

section Value

variable {a b : M} (e : Bicategory.Equivalence a b)

/-- The value of a square on the inverse of an equivalence. -/
def squareValue {x : b ⟶ b} {f : a ⟶ a} (σ : x ≫ e.inv ⟶ e.inv ≫ f) :
    e.hom ≫ x ≫ e.inv ⟶ f :=
  e.hom ◁ σ ≫ (α_ _ _ _).inv ≫ e.unit.inv ▷ f ≫ (λ_ f).hom

/-- A square is determined by its value. -/
theorem squareValue_injective {x : b ⟶ b} {f : a ⟶ a} {σ τ : x ≫ e.inv ⟶ e.inv ≫ f}
    (h : squareValue e σ = squareValue e τ) : σ = τ :=
  (precompEquivalenceOfIso e.unit e.counit a).functor.map_injective
    ((cancel_mono ((α_ _ _ _).inv ≫ e.unit.inv ▷ f ≫ (λ_ f).hom)).1 h)

theorem squareValue_comp_left {x y : b ⟶ b} {f : a ⟶ a} (ξ : x ⟶ y)
    (σ : y ≫ e.inv ⟶ e.inv ≫ f) :
    squareValue e (ξ ▷ e.inv ≫ σ) = e.hom ◁ ξ ▷ e.inv ≫ squareValue e σ := by
  simp [squareValue]

theorem squareValue_comp_right {x : b ⟶ b} {f g : a ⟶ a} (σ : x ≫ e.inv ⟶ e.inv ≫ f)
    (η : f ⟶ g) : squareValue e (σ ≫ e.inv ◁ η) = squareValue e σ ≫ η := by
  simp only [squareValue, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- The value of the square of an identity. -/
theorem squareValue_unitors :
    squareValue e ((λ_ e.inv).hom ≫ (ρ_ e.inv).inv) = e.hom ◁ (λ_ e.inv).hom ≫ e.unit.inv := by
  simp only [squareValue]
  bicategory

end Value

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {S : TensorAssociator M} (U : TensorUnit S) (θ : U.lApp U.unit ≅ U.rApp U.unit)

/-- The units of the multiplication on the endomorphisms of the unit. -/
def mulUnits : Multiplication.Units (mulFunctor U) :=
  have he : ∀ q : (𝟙_ (EndMonoidal U.unit), 𝟙_ (EndMonoidal U.unit)) ⊗
        (𝟙_ (EndMonoidal U.unit), 𝟙_ (EndMonoidal U.unit)) ⟶
        (𝟙_ (EndMonoidal U.unit), 𝟙_ (EndMonoidal U.unit)),
      q = (MonoidalCategoryStruct.leftUnitor
          (𝟙_ (EndMonoidal U.unit × EndMonoidal U.unit))).hom →
        (ε (mulFunctor U) ⊗ₘ ε (mulFunctor U)) ≫ μ (mulFunctor U) _ _ ≫ (mulFunctor U).map q =
          (MonoidalCategoryStruct.leftUnitor (𝟙_ (EndMonoidal U.unit))).hom ≫
            ε (mulFunctor U) := fun q hq => by
    rw [hq, MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.leftUnitor_naturality]
    exact congrArg (_ ≫ ·) (Functor.LaxMonoidal.left_unitality (mulFunctor U) _).symm
  { left := mulLeftIso U
    right := mulRightIso U θ
    left_natural := mulLeftIso_naturality U
    right_natural := mulRightIso_naturality U θ
    left_tensor := mulLeftIso_comp U
    right_tensor := mulRightIso_comp U θ
    left_unit := unit_eq_of_tensor
      (CategoryTheory.Prod.sectL (EndMonoidal U.unit) (𝟙_ (EndMonoidal U.unit)) ⋙ mulFunctor U)
      _ (Functor.Monoidal.εIso (mulFunctor U)) (mulLeftIso U)
      (mulLeftIso_naturality U (MonoidalCategoryStruct.leftUnitor (𝟙_ (EndMonoidal U.unit))).hom)
      ((Category.assoc _ _ _).trans (mulLeftIso_comp U _ _))
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((mulFunctor U).map_comp _ _).symm))).trans
        (he _ (Prod.ext (Category.id_comp _) (Category.comp_id _))))
    right_unit := unit_eq_of_tensor
      (CategoryTheory.Prod.sectR (𝟙_ (EndMonoidal U.unit)) (EndMonoidal U.unit) ⋙ mulFunctor U)
      _ (Functor.Monoidal.εIso (mulFunctor U)) (mulRightIso U θ)
      (mulRightIso_naturality U θ
        (MonoidalCategoryStruct.leftUnitor (𝟙_ (EndMonoidal U.unit))).hom)
      ((Category.assoc _ _ _).trans (mulRightIso_comp U θ _ _))
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((mulFunctor U).map_comp _ _).symm))).trans
        (he _ (Prod.ext (Category.comp_id _) (Category.id_comp _)))) }

/-- The commutation of the units is `endSwap`. -/
theorem mulUnits_commutation (c d : EndMonoidal U.unit) :
    (mulUnits U θ).commutation c d = U.endSwap θ c d := by
  ext
  simp only [Multiplication.Units.commutation, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_inv, MonoidalCategory.tensorIso_hom]
  exact (Multiplication.braiding_hom_eq (mulFunctor U) (mulLeftIso U) (mulRightIso U θ)
    (fun f g => U.endSwap θ f g) (mulUnit_endSwap U θ) c d).symm

/-- The comparison of the units inverts `leftFirstIso`. -/
theorem comparison_leftFirstIso (c d : EndMonoidal U.unit) :
    ((mulUnits U θ).comparison c d).inv = (leftFirstIso U θ c d).hom := by
  have h := mul_endTensorLeftFirst U θ c d
  refine (cancel_epi ((mulUnits U θ).comparison c d).hom).1 ((Iso.hom_inv_id _).trans ?_)
  refine Eq.symm ?_
  simp only [Multiplication.Units.comparison, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_inv, Functor.Monoidal.μIso_hom, Functor.mapIso_hom]
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans ?_)
  exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ _ (Iso.inv_hom_id _) (Iso.inv_hom_id _)).trans
      (MonoidalCategory.id_tensorHom_id _ _))

/-- The comparison is natural, read towards the tensor product. -/
theorem comparison_inv_naturality {a a' b b' : EndMonoidal U.unit} (f : a ⟶ a') (g : b ⟶ b') :
    (mulFunctor U).map (f ×ₘ g) ≫ ((mulUnits U θ).comparison a' b').inv =
      ((mulUnits U θ).comparison a b).inv ≫ (f ⊗ₘ g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact ((mulUnits U θ).comparison_naturality f g).symm

/-- The comparison at the units. -/
theorem comparison_inv_unit :
    ((mulUnits U θ).comparison (𝟙_ (EndMonoidal U.unit)) (𝟙_ (EndMonoidal U.unit))).inv ≫
        (MonoidalCategoryStruct.leftUnitor (𝟙_ (EndMonoidal U.unit))).hom =
      η (mulFunctor U) := by
  have hR : ((mulUnits U θ).right (𝟙_ (EndMonoidal U.unit))).hom = η (mulFunctor U) :=
    (cancel_epi (ε (mulFunctor U))).1
      ((mulUnits U θ).right_unit.trans (Functor.Monoidal.ε_η _).symm)
  rw [← (mulUnits U θ).comparison_right, Iso.inv_hom_id_assoc, hR]

/-- **The interchange law**: through the units the constraint of the multiplication exchanges the
middle factors by `endSwap`. -/
theorem δ_mulFunctor_comparison (a b c d : EndMonoidal U.unit) :
    letI := endSwapBraided U θ
    δ (mulFunctor U) (a, b) (c, d) ≫
        (((mulUnits U θ).comparison a b).inv ⊗ₘ ((mulUnits U θ).comparison c d).inv) =
      ((mulUnits U θ).comparison (a ⊗ c) (b ⊗ d)).inv ≫ tensorμ a c b d := by
  let V := mulUnits U θ
  have hβ : ∀ f g : EndMonoidal U.unit,
      (@BraidedCategory.braiding _ _ _ (endSwapBraided U θ) f g).inv =
        (V.commutation f g).inv :=
    fun f g => congrArg Iso.inv (mulUnits_commutation U θ f g).symm
  have hrev : @tensorμ _ _ _ V.braided a b c d = @tensorδ _ _ _ (endSwapBraided U θ) a c b d := by
    simp only [tensorμ, tensorδ, hβ]
    rfl
  have h := V.interchange a b c d
  simp only [hrev] at h
  let := endSwapBraided U θ
  have h' : tensorμ a c b d ≫ ((V.comparison a b).hom ⊗ₘ (V.comparison c d).hom) ≫
      μ (mulFunctor U) (a, b) (c, d) = (V.comparison (a ⊗ c) (b ⊗ d)).hom := by
    rw [h, tensorμ_tensorδ_assoc]
  rw [Iso.eq_inv_comp, ← h']
  simp only [V, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id,
    Category.comp_id]

end HigherFusion.Reduction

end
