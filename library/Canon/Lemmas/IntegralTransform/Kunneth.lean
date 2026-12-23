import Canon.Lemmas.IntegralTransform.KunnethProjection
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Global sections of exterior products

Let `P₁ : D₁ ⥤ D` and `P₂ : D₂ ⥤ D` be the pullbacks to a product, `t₁` and `t₂` the pullbacks
from the base, all strong monoidal, and let the composites to the product agree. If base change
holds and `B` is dualisable, the canonical map from the tensor product of the global sections of
`A` and `B` to the global sections of their exterior product is invertible as soon as the
projection formula holds for the global sections of `A`. With exact pairings this computes the
morphisms between exterior products of dualisable objects.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace IntegralTransform

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]
  {D₁ : Type u₁} [Category.{v₁} D₁]
  {D₂ : Type u₂} [Category.{v₂} D₂] [MonoidalCategory D₂]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
  {t₁ : K ⥤ D₁} {Γ₁ : D₁ ⥤ K} {t₂ : K ⥤ D₂} {Γ₂ : D₂ ⥤ K} [t₂.Monoidal]
  {P₁ : D₁ ⥤ D} {P₂ : D₂ ⥤ D} {Q : D ⥤ D₂} [P₂.Monoidal]
  (adj₁ : t₁ ⊣ Γ₁) (adj₂ : t₂ ⊣ Γ₂) (adjQ : P₂ ⊣ Q) (e : t₁ ⋙ P₁ ≅ t₂ ⋙ P₂)

/-- The base change map of the square of the product: pulling global sections of the first
factor back to the second, towards the pushforward of the pullback to the product. -/
def productBaseChange (A : D₁) : t₂.obj (Γ₁.obj A) ⟶ Q.obj (P₁.obj A) :=
  adjQ.homEquiv _ _ (e.inv.app _ ≫ P₁.map (adj₁.counit.app A))

/-- The canonical map from the product of global sections to the global sections of the exterior
product: it is adjoint to the tensor product of the two counits. -/
def externalSections (A : D₁) (B : D₂) :
    Γ₁.obj A ⊗ Γ₂.obj B ⟶ Γ₂.obj (Q.obj (P₁.obj A ⊗ P₂.obj B)) :=
  (adj₂.comp adjQ).homEquiv _ _ (δ (t₂ ⋙ P₂) _ _ ≫
    ((e.inv.app _ ≫ P₁.map (adj₁.counit.app A)) ⊗ₘ P₂.map (adj₂.counit.app B)))

/-- The canonical map is the projection formula over the base, base change, and the projection
formula along the second projection. -/
theorem externalSections_eq (A : D₁) (B : D₂) :
    externalSections adj₁ adj₂ adjQ e A B =
      adj₂.projectionMap (Γ₁.obj A) B ≫
        Γ₂.map (productBaseChange adj₁ adjQ e A ▷ B ≫ adjQ.projectionMapRight (P₁.obj A) B) := by
  rw [Adjunction.projectionMap, ← adj₂.homEquiv_naturality_right, comp_projectionMapRight,
    ← adjQ.homEquiv_naturality_left, externalSections, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  congr 2
  simp only [productBaseChange, Functor.OplaxMonoidal.comp_δ, Functor.comp_obj, P₂.map_comp,
    Category.assoc, ← δ_natural_left_assoc, ← δ_natural_right_assoc, ← comp_whiskerRight,
    tensorHom_def']
  exact congrArg (fun h => P₂.map (δ t₂ _ _) ≫ δ P₂ _ _ ≫ _ ◁ _ ≫ h ▷ P₂.obj B)
    (((adjQ.homEquiv _ _).symm_apply_apply _).symm.trans (adjQ.homEquiv_counit _ _ _))

/-- Künneth formula for global sections: if the projection formula over the base holds for the
global sections of `A`, base change holds for `A` and `B` is dualisable, global sections of the
exterior product of `A` and `B` are the tensor product of their global sections. -/
theorem isIso_externalSections (A : D₁) (B' B : D₂) [ExactPairing B' B]
    [IsIso (adj₂.projectionMap (Γ₁.obj A) B)] [IsIso (productBaseChange adj₁ adjQ e A)] :
    IsIso (externalSections adj₁ adj₂ adjQ e A B) := by
  rw [externalSections_eq]
  have := isIso_projectionMapRight adjQ (P₁.obj A) B' B
  infer_instance

variable [MonoidalCategory D₁] [P₁.Monoidal] [BraidedCategory D]

/-- In a braided category, maps out of an exterior product of dualisable objects are maps into
the exterior product of the two internal morphism objects. -/
def homExteriorEquiv (M₁ M₁' N₁ : D₁) (M₂ M₂' N₂ : D₂) [ExactPairing M₁ M₁']
    [ExactPairing M₂ M₂'] (X : D) :
    (X ⊗ (P₁.obj M₁ ⊗ P₂.obj M₂) ⟶ P₁.obj N₁ ⊗ P₂.obj N₂) ≃
      (X ⟶ P₁.obj (N₁ ⊗ M₁') ⊗ P₂.obj (N₂ ⊗ M₂')) :=
  letI := Functor.Monoidal.mapExactPairing P₁ M₁ M₁'
  letI := Functor.Monoidal.mapExactPairing P₂ M₂ M₂'
  (tensorRightHomEquiv X (P₁.obj M₁ ⊗ P₂.obj M₂) (P₂.obj M₂' ⊗ P₁.obj M₁') _).trans
    (whiskerLeftIso _ (β_ (P₂.obj M₂') (P₁.obj M₁')) ≪≫
      ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ ≪≫
      (Functor.Monoidal.μIso P₁ N₁ M₁' ⊗ᵢ Functor.Monoidal.μIso P₂ N₂ M₂')).homToEquiv

/-- The morphism formula of the Künneth theorem: maps from the exterior product of `M₁` and `M₂`,
twisted by an object `V` of the base, to that of `N₁` and `N₂` are the maps from `V` to the
tensor product of the two morphism objects. -/
def homKunnethEquiv (M₁ M₁' N₁ : D₁) (M₂ M₂' N₂ N₂' : D₂) [ExactPairing M₁ M₁']
    [ExactPairing M₂ M₂'] [ExactPairing N₂' N₂]
    [IsIso (adj₂.projectionMap (Γ₁.obj (N₁ ⊗ M₁')) (N₂ ⊗ M₂'))]
    [IsIso (productBaseChange adj₁ adjQ e (N₁ ⊗ M₁'))] (V : K) :
    (V ⟶ Γ₁.obj (N₁ ⊗ M₁') ⊗ Γ₂.obj (N₂ ⊗ M₂')) ≃
      (P₂.obj (t₂.obj V) ⊗ (P₁.obj M₁ ⊗ P₂.obj M₂) ⟶ P₁.obj N₁ ⊗ P₂.obj N₂) :=
  haveI := isIso_externalSections adj₁ adj₂ adjQ e (N₁ ⊗ M₁') (M₂ ⊗ N₂') (N₂ ⊗ M₂')
  (asIso (externalSections adj₁ adj₂ adjQ e (N₁ ⊗ M₁') (N₂ ⊗ M₂'))).homToEquiv.trans <|
    ((adj₂.comp adjQ).homEquiv _ _).symm.trans (homExteriorEquiv M₁ M₁' N₁ M₂ M₂' N₂ _).symm

end IntegralTransform
