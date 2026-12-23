/-
The braided functor to the Drinfeld centre given by an action of a braided category.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The centre from an action

Let `N : Φ × B ⥤ Φ` be a monoidal functor whose restriction to `Φ` is isomorphic to the identity
as a monoidal functor: an action of the monoidal category `B` on `Φ` by monoidal functors, as
the endomorphisms of the identity of an object act on those of a morphism into it. The objects
`(φ, 𝟙)` and `(𝟙, z)` commute in the product, so every `N (𝟙, z)` commutes with every object of
`Φ`: this is a monoidal functor from `B` to the Drinfeld centre of `Φ`.

* `HigherFusion.image_hexagon`: monoidal functors preserve relative half-braidings.
* `HigherFusion.actionCentre`: the functor to the centre.
* `HigherFusion.actionCentreMonoidal`: its monoidal structure.
* `HigherFusion.actionCentreBraided`: when `B` is braided and acting twice is acting by the
  product, compatibly with the interchange of the four middle factors, the functor is braided:
  the braiding that Eckmann and Hilton give to the endomorphisms of an identity goes to the
  braiding of the centre.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

section Image

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] {E : Type u₂} [Category.{v₂} E]
  [MonoidalCategory E] (N : M ⥤ E) [N.Monoidal]

/-- The image of a commutation of two objects. -/
def imageCross {x a : M} (s : x ⊗ a ≅ a ⊗ x) : N.obj x ⊗ N.obj a ≅ N.obj a ⊗ N.obj x :=
  Functor.Monoidal.μIso N x a ≪≫ N.mapIso s ≪≫ (Functor.Monoidal.μIso N a x).symm

theorem imageCross_μ {x a : M} (s : x ⊗ a ≅ a ⊗ x) :
    (imageCross N s).hom ≫ μ N a x = μ N x a ≫ N.map s.hom := by
  simp [imageCross]

/-- Commutations of an object with two others, composed, have as image the composite of the
images. -/
theorem image_hexagon {x a b : M} (sa : x ⊗ a ≅ a ⊗ x) (sb : x ⊗ b ≅ b ⊗ x) :
    N.obj x ◁ μ N a b ≫ μ N x (a ⊗ b) ≫
        N.map ((α_ x a b).inv ≫ sa.hom ▷ b ≫ (α_ a x b).hom ≫ a ◁ sb.hom ≫ (α_ a b x).inv) =
      (α_ _ _ _).inv ≫ (imageCross N sa).hom ▷ N.obj b ≫ (α_ _ _ _).hom ≫
        N.obj a ◁ (imageCross N sb).hom ≫ (α_ _ _ _).inv ≫
          μ N a b ▷ N.obj x ≫ μ N (a ⊗ b) x := by
  simp only [N.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left_assoc]
  rw [← Functor.LaxMonoidal.associativity_inv, ← whiskerLeft_comp_assoc, imageCross_μ,
      whiskerLeft_comp_assoc,
    μ_natural_right_assoc]
  rw [← Functor.LaxMonoidal.associativity_assoc]
  simp only [← comp_whiskerRight_assoc, imageCross_μ]

/-- Commutations of two objects with a third, composed, have as image the composite of the
images. -/
theorem image_hexagon' {x y a : M} (sx : x ⊗ a ≅ a ⊗ x) (sy : y ⊗ a ≅ a ⊗ y) :
    μ N x y ▷ N.obj a ≫ μ N (x ⊗ y) a ≫
        N.map ((α_ x y a).hom ≫ x ◁ sy.hom ≫ (α_ x a y).inv ≫ sx.hom ▷ y ≫ (α_ a x y).hom) =
      (α_ _ _ _).hom ≫ N.obj x ◁ (imageCross N sy).hom ≫ (α_ _ _ _).inv ≫
        (imageCross N sx).hom ▷ N.obj y ≫ (α_ _ _ _).hom ≫
          N.obj a ◁ μ N x y ≫ μ N a (x ⊗ y) := by
  simp only [N.map_comp]
  rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc]
  rw [← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc, imageCross_μ,
      comp_whiskerRight_assoc,
    μ_natural_left_assoc]
  rw [← Functor.LaxMonoidal.associativity_inv_assoc]
  simp only [← whiskerLeft_comp_assoc, imageCross_μ]

end Image

section Action

variable {Φ : Type u₁} [Category.{v₁} Φ] [MonoidalCategory Φ] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (N : Φ × B ⥤ Φ) [N.Monoidal]

/-- The pairs `(𝟙, z)` and `(φ, 𝟙)` commute. -/
def prodCross (z : B) (φ : Φ) :
    ((𝟙_ Φ, z) : Φ × B) ⊗ (φ, 𝟙_ B) ≅ (φ, 𝟙_ B) ⊗ (𝟙_ Φ, z) :=
  Iso.prod (λ_ φ ≪≫ (ρ_ φ).symm) (ρ_ z ≪≫ (λ_ z).symm)

/-- The restriction of the action to `B`. -/
abbrev actionObj (z : B) : Φ :=
  N.obj (𝟙_ Φ, z)

/-- The action at a morphism of `Φ`. -/
abbrev actionMapLeft {φ ψ : Φ} (f : φ ⟶ ψ) : N.obj (φ, 𝟙_ B) ⟶ N.obj (ψ, 𝟙_ B) :=
  N.map (Prod.mkHom f (𝟙 (𝟙_ B)))

variable (i : ∀ φ : Φ, N.obj (φ, 𝟙_ B) ≅ φ)

/-- The commutation of `N (𝟙, z)` with an object. -/
def actionBraiding (z : B) (φ : Φ) : actionObj N z ⊗ φ ≅ φ ⊗ actionObj N z :=
  whiskerLeftIso (actionObj N z) (i φ).symm ≪≫ imageCross N (prodCross z φ) ≪≫
    whiskerRightIso (i φ) (actionObj N z)

variable {N i}
  (hi : ∀ {φ ψ : Φ} (f : φ ⟶ ψ), actionMapLeft N f ≫ (i ψ).hom = (i φ).hom ≫ f)
  (hμ : ∀ φ ψ : Φ, μ N (φ, 𝟙_ B) (ψ, 𝟙_ B) ≫
    N.map (Prod.mkHom (𝟙 (φ ⊗ ψ)) (λ_ (𝟙_ B)).hom) ≫ (i (φ ⊗ ψ)).hom = (i φ).hom ⊗ₘ (i ψ).hom)

theorem actionCross_natural (z : B) {φ ψ : Φ} (f : φ ⟶ ψ) :
    N.obj (𝟙_ Φ, z) ◁ actionMapLeft N f ≫ (imageCross N (prodCross z ψ)).hom =
      (imageCross N (prodCross z φ)).hom ≫ actionMapLeft N f ▷ N.obj (𝟙_ Φ, z) := by
  rw [← cancel_mono (μ N (ψ, 𝟙_ B) (𝟙_ Φ, z))]
  simp only [Category.assoc, imageCross_μ, μ_natural_left]
  rw [μ_natural_right_assoc, ← N.map_comp, reassoc_of% imageCross_μ, ← N.map_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [prodCross, Prod.mkHom]
  · simp [prodCross, Prod.mkHom]

include hi in
theorem actionBraiding_natural (z : B) {φ ψ : Φ} (f : φ ⟶ ψ) :
    actionObj N z ◁ f ≫ (actionBraiding N i z ψ).hom =
      (actionBraiding N i z φ).hom ≫ f ▷ actionObj N z := by
  have h : f ≫ (i ψ).inv = (i φ).inv ≫ actionMapLeft N f := by
    rw [Iso.comp_inv_eq, Category.assoc, hi, Iso.inv_hom_id_assoc]
  simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc]
  change _ ≫ N.obj (𝟙_ Φ, z) ◁ actionMapLeft N f ≫ _ = _
  rw [reassoc_of% (actionCross_natural (N := N) z f)]
  change _ ≫ _ ≫ actionMapLeft N f ▷ actionObj N z ≫ (i ψ).hom ▷ actionObj N z = _
  rw [← comp_whiskerRight, hi, comp_whiskerRight]

include hμ in
theorem actionBraiding_tensor (z : B) (φ ψ : Φ) :
    (actionBraiding N i z (φ ⊗ ψ)).hom = (α_ _ _ _).inv ≫ (actionBraiding N i z φ).hom ▷ ψ ≫
      (α_ _ _ _).hom ≫ φ ◁ (actionBraiding N i z ψ).hom ≫ (α_ _ _ _).inv := by
  let u : N.obj (φ, 𝟙_ B) ⊗ N.obj (ψ, 𝟙_ B) ⟶ N.obj (φ ⊗ ψ, 𝟙_ B) :=
    μ N (φ, 𝟙_ B) (ψ, 𝟙_ B) ≫ N.map (Prod.mkHom (𝟙 (φ ⊗ ψ)) (λ_ (𝟙_ B)).hom)
  have hu : u ≫ (i (φ ⊗ ψ)).hom = (i φ).hom ⊗ₘ (i ψ).hom := by
    simp only [u, Category.assoc, hμ]
  have hu' : (i (φ ⊗ ψ)).inv = ((i φ).inv ⊗ₘ (i ψ).inv) ≫ u := by
    rw [← cancel_mono (i (φ ⊗ ψ)).hom, Category.assoc, hu]
    simp
  -- the hexagon in the product
  have key : (((𝟙_ Φ, z) : Φ × B) ◁ Prod.mkHom (𝟙 (φ ⊗ ψ)) (λ_ (𝟙_ B)).hom) ≫
        (prodCross z (φ ⊗ ψ)).hom =
      ((α_ ((𝟙_ Φ, z) : Φ × B) (φ, 𝟙_ B) (ψ, 𝟙_ B)).inv ≫
        (prodCross z φ).hom ▷ (ψ, 𝟙_ B) ≫ (α_ _ _ _).hom ≫
          ((φ, 𝟙_ B) : Φ × B) ◁ (prodCross z ψ).hom ≫ (α_ _ _ _).inv) ≫
        Prod.mkHom (𝟙 (φ ⊗ ψ)) (λ_ (𝟙_ B)).hom ▷ ((𝟙_ Φ, z) : Φ × B) := by
    refine Prod.ext ?_ ?_
    · simp [prodCross, Prod.mkHom]
    · simp [prodCross, Prod.mkHom]
      monoidal
  have hcross : N.obj (𝟙_ Φ, z) ◁ u ≫ (imageCross N (prodCross z (φ ⊗ ψ))).hom =
      (α_ _ _ _).inv ≫ (imageCross N (prodCross z φ)).hom ▷ N.obj (ψ, 𝟙_ B) ≫ (α_ _ _ _).hom ≫
        N.obj (φ, 𝟙_ B) ◁ (imageCross N (prodCross z ψ)).hom ≫ (α_ _ _ _).inv ≫
          u ▷ N.obj (𝟙_ Φ, z) := by
    rw [← cancel_mono (μ N (φ ⊗ ψ, 𝟙_ B) (𝟙_ Φ, z))]
    simp only [u, Category.assoc, whiskerLeft_comp, comp_whiskerRight, imageCross_μ,
      μ_natural_left]
    rw [μ_natural_right_assoc, ← N.map_comp, key, N.map_comp,
      reassoc_of% (image_hexagon N (prodCross z φ) (prodCross z ψ))]
  simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, hu', whiskerLeft_comp, Category.assoc]
  change actionObj N z ◁ ((i φ).inv ⊗ₘ (i ψ).inv) ≫ N.obj (𝟙_ Φ, z) ◁ u ≫ _ = _
  rw [reassoc_of% hcross]
  change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ u ▷ actionObj N z ≫ (i (φ ⊗ ψ)).hom ▷ actionObj N z = _
  rw [← comp_whiskerRight, hu]
  simp only [comp_whiskerRight, whiskerLeft_comp, tensorHom_def' (i φ).inv,
    tensorHom_def (i φ).hom, actionObj, Category.assoc]
  rw [← associator_naturality_right_assoc φ (N.obj (𝟙_ Φ, z)) (i ψ).inv,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  monoidal

variable (N i)

/-- The image of an object of `B` in the centre. -/
def actionCentreObj (z : B) : TensorCat.DrinfeldCenter Φ :=
  TensorCat.DrinfeldCenter.mk (actionObj N z)
    { β := actionBraiding N i z
      monoidal := actionBraiding_tensor hμ z
      naturality := actionBraiding_natural hi z }

theorem actionBraiding_natural_left {z w : B} (g : z ⟶ w) (φ : Φ) :
    N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) g) ▷ φ ≫ (actionBraiding N i w φ).hom =
      (actionBraiding N i z φ).hom ≫ φ ◁ N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) g) := by
  have hc : N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) g) ▷ N.obj (φ, 𝟙_ B) ≫
      (imageCross N (prodCross w φ)).hom = (imageCross N (prodCross z φ)).hom ≫
        N.obj (φ, 𝟙_ B) ◁ N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) g) := by
    rw [← cancel_mono (μ N (φ, 𝟙_ B) (𝟙_ Φ, w))]
    simp only [Category.assoc, imageCross_μ, μ_natural_right]
    rw [μ_natural_left_assoc, ← N.map_comp, reassoc_of% imageCross_μ, ← N.map_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · simp [prodCross, Prod.mkHom]
    · simp [prodCross, Prod.mkHom]
  simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  change N.map _ ▷ φ ≫ N.obj (𝟙_ Φ, w) ◁ (i φ).inv ≫ _ = _
  rw [← whisker_exchange_assoc, reassoc_of% hc]
  change _ ≫ _ ≫ _ ≫ (i φ).hom ▷ N.obj (𝟙_ Φ, w) = _
  rw [whisker_exchange]

/-- **The functor to the centre given by an action.** -/
def actionCentre : B ⥤ TensorCat.DrinfeldCenter Φ where
  obj z := actionCentreObj N i hi hμ z
  map {z w} g := TensorCat.DrinfeldCenter.homMk
    (X := actionCentreObj N i hi hμ z) (Y := actionCentreObj N i hi hμ w)
    (N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) g)) (actionBraiding_natural_left N i g)
  map_id z := TensorCat.DrinfeldCenter.hom_ext (N.map_id _)
  map_comp g g' := TensorCat.DrinfeldCenter.hom_ext (by
    refine Eq.trans ?_ ((TensorCat.DrinfeldCenter.forget Φ).map_comp _ _).symm
    change N.map _ = N.map _ ≫ N.map _
    rw [← N.map_comp]
    exact congrArg _ (Prod.ext (Category.comp_id _).symm rfl))

/-- The structure morphism of the tensor product. -/
def actionTensorHom (z w : B) : actionObj N z ⊗ actionObj N w ⟶ actionObj N (z ⊗ w) :=
  μ N (𝟙_ Φ, z) (𝟙_ Φ, w) ≫ N.map (Prod.mkHom (λ_ (𝟙_ Φ)).hom (𝟙 (z ⊗ w)))

instance isIso_actionTensorHom (z w : B) : IsIso (actionTensorHom N z w) := by
  have : IsIso (Prod.mkHom (λ_ (𝟙_ Φ)).hom (𝟙 (z ⊗ w))) :=
    (Iso.prod (λ_ (𝟙_ Φ)) (Iso.refl (z ⊗ w))).isIso_hom
  unfold actionTensorHom
  infer_instance

theorem actionUnit_comm (φ : Φ) :
    ε N ▷ φ ≫ (actionBraiding N i (𝟙_ B) φ).hom = (λ_ φ).hom ≫ (ρ_ φ).inv ≫ φ ◁ ε N := by
  have hs : (prodCross (Φ := Φ) (𝟙_ B) φ).hom =
      (λ_ ((φ, 𝟙_ B) : Φ × B)).hom ≫ (ρ_ ((φ, 𝟙_ B) : Φ × B)).inv := by
    refine Prod.ext rfl ?_
    simp [prodCross, unitors_equal, unitors_inv_equal]
  have h : ε N ▷ N.obj (φ, 𝟙_ B) ≫ (imageCross N (prodCross (𝟙_ B) φ)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ N.obj (φ, 𝟙_ B) ◁ ε N := by
    rw [← cancel_mono (μ N (φ, 𝟙_ B) (𝟙_ (Φ × B)))]
    change (_ ≫ (imageCross N (prodCross (𝟙_ B) φ)).hom) ≫ μ N (φ, 𝟙_ B) (𝟙_ Φ, 𝟙_ B) = _
    rw [Category.assoc, imageCross_μ, hs, N.map_comp]
    change ε N ▷ N.obj (φ, 𝟙_ B) ≫ μ N (𝟙_ (Φ × B)) (φ, 𝟙_ B) ≫
      N.map (λ_ ((φ, 𝟙_ B) : Φ × B)).hom ≫ N.map (ρ_ ((φ, 𝟙_ B) : Φ × B)).inv = _
    rw [← Functor.LaxMonoidal.left_unitality_assoc]
    simp
  simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom]
  change ε N ▷ φ ≫ N.obj (𝟙_ (Φ × B)) ◁ (i φ).inv ≫ _ = _
  rw [← whisker_exchange_assoc, reassoc_of% h]
  change _ ≫ _ ≫ _ ≫ _ ≫ (i φ).hom ▷ N.obj (𝟙_ (Φ × B)) = _
  rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

theorem actionTensor_comm (z w : B) (φ : Φ) :
    actionTensorHom N z w ▷ φ ≫ (actionBraiding N i (z ⊗ w) φ).hom =
      ((α_ _ _ _).hom ≫ actionObj N z ◁ (actionBraiding N i w φ).hom ≫ (α_ _ _ _).inv ≫
        (actionBraiding N i z φ).hom ▷ actionObj N w ≫ (α_ _ _ _).hom) ≫
          φ ◁ actionTensorHom N z w := by
  have key : Prod.mkHom (λ_ (𝟙_ Φ)).hom (𝟙 (z ⊗ w)) ▷ ((φ, 𝟙_ B) : Φ × B) ≫
        (prodCross (z ⊗ w) φ).hom =
      ((α_ ((𝟙_ Φ, z) : Φ × B) (𝟙_ Φ, w) (φ, 𝟙_ B)).hom ≫
        ((𝟙_ Φ, z) : Φ × B) ◁ (prodCross w φ).hom ≫ (α_ _ _ _).inv ≫
          (prodCross z φ).hom ▷ (𝟙_ Φ, w) ≫ (α_ _ _ _).hom) ≫
        ((φ, 𝟙_ B) : Φ × B) ◁ Prod.mkHom (λ_ (𝟙_ Φ)).hom (𝟙 (z ⊗ w)) := by
    refine Prod.ext ?_ ?_
    · simp [prodCross, Prod.mkHom]
    · simp [prodCross, Prod.mkHom]
  have hcross : actionTensorHom N z w ▷ N.obj (φ, 𝟙_ B) ≫
        (imageCross N (prodCross (z ⊗ w) φ)).hom =
      (α_ _ _ _).hom ≫ actionObj N z ◁ (imageCross N (prodCross w φ)).hom ≫ (α_ _ _ _).inv ≫
        (imageCross N (prodCross z φ)).hom ▷ actionObj N w ≫ (α_ _ _ _).hom ≫
          N.obj (φ, 𝟙_ B) ◁ actionTensorHom N z w := by
    rw [← cancel_mono (μ N (φ, 𝟙_ B) (𝟙_ Φ, z ⊗ w))]
    simp only [actionTensorHom, Category.assoc, comp_whiskerRight, whiskerLeft_comp,
      imageCross_μ, μ_natural_right]
    rw [μ_natural_left_assoc, ← N.map_comp, key, N.map_comp,
      reassoc_of% (image_hexagon' N (prodCross z φ) (prodCross w φ))]
  simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  change actionTensorHom N z w ▷ φ ≫ _ = _
  rw [← whisker_exchange_assoc, reassoc_of% hcross, whisker_exchange,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (actionObj N z ◁ (i φ).hom),
    ← whiskerLeft_comp, Iso.hom_inv_id]
  monoidal

/-- A morphism of the centre over an isomorphism is an isomorphism. -/
def isoOfForget {X Y : TensorCat.DrinfeldCenter Φ} (f : X ⟶ Y)
    (h : IsIso ((TensorCat.DrinfeldCenter.forget Φ).map f)) : X ≅ Y :=
  haveI := h
  haveI := isIso_of_reflects_iso f (TensorCat.DrinfeldCenter.forget Φ)
  asIso f

open TensorCat.DrinfeldCenter in
/-- The monoidal structure of the functor to the centre. -/
def actionCentreCore : Functor.CoreMonoidal (actionCentre N i hi hμ) where
  εIso := isoOfForget (homMk (X := 𝟙_ (TensorCat.DrinfeldCenter Φ))
    (Y := actionCentreObj N i hi hμ (𝟙_ B)) (ε N) fun φ =>
      (actionUnit_comm N i φ).trans (Category.assoc _ _ _).symm) (inferInstanceAs (IsIso (ε N)))
  μIso z w := isoOfForget (homMk
    (X := actionCentreObj N i hi hμ z ⊗ actionCentreObj N i hi hμ w)
    (Y := actionCentreObj N i hi hμ (z ⊗ w)) (actionTensorHom N z w)
    (actionTensor_comm N i z w)) (isIso_actionTensorHom N z w)
  μIso_hom_natural_left {z z'} f w := hom_ext (by
    change N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) f) ▷ N.obj (𝟙_ Φ, w) ≫ actionTensorHom N z' w =
      actionTensorHom N z w ≫ N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) (f ▷ w))
    simp only [actionTensorHom, Category.assoc]
    rw [μ_natural_left_assoc, ← N.map_comp, ← N.map_comp]
    congr 2
    exact Prod.ext (by simp [Prod.mkHom]) (by simp [Prod.mkHom]))
  μIso_hom_natural_right {w w'} z f := hom_ext (by
    change N.obj (𝟙_ Φ, z) ◁ N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) f) ≫ actionTensorHom N z w' =
      actionTensorHom N z w ≫ N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) (z ◁ f))
    simp only [actionTensorHom, Category.assoc]
    rw [μ_natural_right_assoc, ← N.map_comp, ← N.map_comp]
    congr 2
    exact Prod.ext (by simp [Prod.mkHom]) (by simp [Prod.mkHom]))
  associativity z w v := hom_ext (by
    change actionTensorHom N z w ▷ N.obj (𝟙_ Φ, v) ≫ actionTensorHom N (z ⊗ w) v ≫
        N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) (α_ z w v).hom) =
      (α_ _ _ _).hom ≫ N.obj (𝟙_ Φ, z) ◁ actionTensorHom N w v ≫ actionTensorHom N z (w ⊗ v)
    simp only [actionTensorHom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
    rw [μ_natural_left_assoc, μ_natural_right_assoc,
      ← Functor.LaxMonoidal.associativity_assoc]
    simp only [← N.map_comp]
    congr 2
    refine congrArg N.map (Prod.ext ?_ ?_)
    · simp [Prod.mkHom]
      monoidal
    · simp [Prod.mkHom])
  left_unitality z := hom_ext (by
    change (λ_ (N.obj (𝟙_ Φ, z))).hom = ε N ▷ N.obj (𝟙_ Φ, z) ≫ actionTensorHom N (𝟙_ B) z ≫
      N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) (λ_ z).hom)
    rw [Functor.LaxMonoidal.left_unitality N]
    simp only [actionTensorHom, Category.assoc, ← N.map_comp]
    congr 3
    exact Prod.ext (by simp [Prod.mkHom]) (by simp [Prod.mkHom]))
  right_unitality z := hom_ext (by
    change (ρ_ (N.obj (𝟙_ Φ, z))).hom = N.obj (𝟙_ Φ, z) ◁ ε N ≫ actionTensorHom N z (𝟙_ B) ≫
      N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) (ρ_ z).hom)
    rw [Functor.LaxMonoidal.right_unitality N]
    simp only [actionTensorHom, Category.assoc, ← N.map_comp]
    congr 3
    exact Prod.ext (by simp [Prod.mkHom, unitors_equal]) (by simp [Prod.mkHom]))

/-- The monoidal structure of the functor to the centre. -/
@[instance_reducible]
def actionCentreMonoidal : (actionCentre N i hi hμ).Monoidal :=
  (actionCentreCore N i hi hμ).toMonoidal

end Action

section Braided

variable {Φ : Type u₁} [Category.{v₁} Φ] [MonoidalCategory Φ] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] [BraidedCategory B] {N : Φ × B ⥤ Φ} [N.Monoidal]
  {i : ∀ φ : Φ, N.obj (φ, 𝟙_ B) ≅ φ}

/-- The action at a morphism of `B`. -/
abbrev actionMap (N : Φ × B ⥤ Φ) {z w : B} (g : z ⟶ w) : actionObj N z ⟶ actionObj N w :=
  N.map (Prod.mkHom (𝟙 (𝟙_ Φ)) g)

theorem tensorμ_unit_outer (z w : B) : ((λ_ z).inv ⊗ₘ (ρ_ w).inv) ≫
    tensorμ (𝟙_ B) z w (𝟙_ B) ≫ ((λ_ w).hom ⊗ₘ (ρ_ z).hom) = (β_ z w).hom := by
  simp [tensorμ, tensorHom_def]
  monoidal

theorem tensorμ_unit_inner (z w : B) : ((ρ_ w).inv ⊗ₘ (λ_ z).inv) ≫
    tensorμ w (𝟙_ B) (𝟙_ B) z ≫ ((ρ_ w).hom ⊗ₘ (λ_ z).hom) = 𝟙 (w ⊗ z) := by
  have h : (β_ (𝟙_ B) (𝟙_ B)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simp only [tensorμ, tensorHom_def, h]
  monoidal

variable (a : ∀ w z : B, N.obj (actionObj N w, z) ≅ actionObj N (w ⊗ z))
  (ha : ∀ {w w' z z' : B} (f : w ⟶ w') (g : z ⟶ z'),
    N.map (Prod.mkHom (actionMap N f) g) ≫ (a w' z').hom =
      (a w z).hom ≫ actionMap N (f ⊗ₘ g))
  (haμ : ∀ w w' z z' : B,
    μ N (actionObj N w, z) (actionObj N w', z') ≫
        N.map (Prod.mkHom (actionTensorHom N w w') (𝟙 (z ⊗ z'))) ≫ (a (w ⊗ w') (z ⊗ z')).hom =
      ((a w z).hom ⊗ₘ (a w' z').hom) ≫ actionTensorHom N (w ⊗ z) (w' ⊗ z') ≫
        actionMap N (tensorμ w z w' z'))

variable (N) in
/-- The automorphism that acting first by the unit gives. -/
def unitTwist (z : B) : actionObj N z ⟶ actionObj N z :=
  N.map (X := (𝟙_ Φ, z)) (Y := (actionObj N (𝟙_ B), z)) (Prod.mkHom (ε N) (𝟙 z)) ≫
    (a (𝟙_ B) z).hom ≫ actionMap N (λ_ z).hom

variable (i) in
/-- The automorphism that acting last by the unit gives. -/
def unitTwistAfter (w : B) : actionObj N w ⟶ actionObj N w :=
  (i (actionObj N w)).inv ≫ (a w (𝟙_ B)).hom ≫ actionMap N (ρ_ w).hom

omit [BraidedCategory B] in
instance isIso_unitTwist (z : B) : IsIso (unitTwist N a z) := by
  have : IsIso (Prod.mkHom (ε N) (𝟙 z) : ((𝟙_ Φ, z) : Φ × B) ⟶ (actionObj N (𝟙_ B), z)) :=
    (Iso.prod (Functor.Monoidal.εIso N) (Iso.refl z)).isIso_hom
  have : IsIso (Prod.mkHom (𝟙 (𝟙_ Φ)) (λ_ z).hom) :=
    (Iso.prod (Iso.refl (𝟙_ Φ)) (λ_ z)).isIso_hom
  unfold unitTwist actionMap
  infer_instance

omit [BraidedCategory B] in
instance isIso_unitTwistAfter (w : B) : IsIso (unitTwistAfter i a w) := by
  have : IsIso (Prod.mkHom (𝟙 (𝟙_ Φ)) (ρ_ w).hom) :=
    (Iso.prod (Iso.refl (𝟙_ Φ)) (ρ_ w)).isIso_hom
  unfold unitTwistAfter actionMap
  infer_instance

omit [MonoidalCategory B] [BraidedCategory B] [N.Monoidal] in
theorem actionMap_comp {z w v : B} (f : z ⟶ w) (g : w ⟶ v) :
    actionMap N f ≫ actionMap N g = actionMap N (f ≫ g) := by
  rw [actionMap, actionMap, actionMap, ← N.map_comp]
  exact congrArg N.map (Prod.ext (Category.comp_id _) rfl)

omit [BraidedCategory B] in
theorem actionTensorHom_natural {z z' w w' : B} (f : z ⟶ z') (g : w ⟶ w') :
    (actionMap N f ⊗ₘ actionMap N g) ≫ actionTensorHom N z' w' =
      actionTensorHom N z w ≫ actionMap N (f ⊗ₘ g) := by
  rw [actionTensorHom, actionTensorHom, μ_natural_assoc, Category.assoc, actionMap, ← N.map_comp,
    ← N.map_comp]
  congr 2
  exact Prod.ext (by simp [Prod.mkHom]) (by simp [Prod.mkHom])

omit [BraidedCategory B] in
theorem unit_actionTensorHom_left (w : B) :
    ε N ▷ actionObj N w ≫ actionTensorHom N (𝟙_ B) w =
      (λ_ _).hom ≫ actionMap N (λ_ w).inv := by
  rw [Functor.LaxMonoidal.left_unitality N, actionTensorHom, actionMap]
  simp only [Category.assoc, ← N.map_comp]
  congr 2
  exact congrArg N.map (Prod.ext (by simp [Prod.mkHom]) (by simp [Prod.mkHom]))

omit [BraidedCategory B] in
theorem unit_actionTensorHom_right (w : B) :
    actionObj N w ◁ ε N ≫ actionTensorHom N w (𝟙_ B) =
      (ρ_ _).hom ≫ actionMap N (ρ_ w).inv := by
  rw [Functor.LaxMonoidal.right_unitality N, actionTensorHom, actionMap]
  simp only [Category.assoc, ← N.map_comp]
  congr 2
  exact congrArg N.map (Prod.ext (by simp [Prod.mkHom, unitors_equal]) (by simp [Prod.mkHom]))

include ha haμ in
theorem cross_comparison_outer (z w : B) :
    μ N (𝟙_ Φ, z) (actionObj N w, 𝟙_ B) ≫
        N.map (Prod.mkHom (λ_ (actionObj N w)).hom (ρ_ z).hom) ≫ (a w z).hom =
      actionObj N z ◁ (i (actionObj N w)).hom ≫ (unitTwist N a z ⊗ₘ unitTwistAfter i a w) ≫
        actionTensorHom N z w ≫ actionMap N (β_ z w).hom := by
  have h := congrArg (fun f => (N.map (X := (𝟙_ Φ, z)) (Y := (actionObj N (𝟙_ B), z))
    (Prod.mkHom (ε N) (𝟙 z)) ▷ N.obj (actionObj N w, 𝟙_ B)) ≫ f ≫
      actionMap N ((λ_ w).hom ⊗ₘ (ρ_ z).hom)) (haμ (𝟙_ B) w z (𝟙_ B))
  simp only [Category.assoc] at h
  have hl : (N.map (X := (𝟙_ Φ, z)) (Y := (actionObj N (𝟙_ B), z))
      (Prod.mkHom (ε N) (𝟙 z)) ▷ N.obj (actionObj N w, 𝟙_ B)) ≫
        ((a (𝟙_ B) z).hom ⊗ₘ (a w (𝟙_ B)).hom) =
      actionObj N z ◁ (i (actionObj N w)).hom ≫ (unitTwist N a z ⊗ₘ unitTwistAfter i a w) ≫
        (actionMap N (λ_ z).inv ⊗ₘ actionMap N (ρ_ w).inv) := by
    have hz : unitTwist N a z ≫ actionMap N (λ_ z).inv =
        N.map (X := (𝟙_ Φ, z)) (Y := (actionObj N (𝟙_ B), z))
          (Prod.mkHom (ε N) (𝟙 z)) ≫ (a (𝟙_ B) z).hom := by
      rw [unitTwist, Category.assoc, Category.assoc, actionMap_comp, Iso.hom_inv_id]
      change _ ≫ _ ≫ N.map (𝟙 _) = _
      rw [N.map_id, Category.comp_id]
    have hw : (i (actionObj N w)).hom ≫ unitTwistAfter i a w ≫ actionMap N (ρ_ w).inv =
        (a w (𝟙_ B)).hom := by
      rw [unitTwistAfter, Category.assoc, Category.assoc, actionMap_comp, Iso.hom_inv_id,
        Iso.hom_inv_id_assoc]
      change _ ≫ N.map (𝟙 _) = _
      rw [N.map_id, Category.comp_id]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hz, hw]
  rw [reassoc_of% hl, μ_natural_left_assoc, reassoc_of% (actionTensorHom_natural (N := N))] at h
  rw [actionMap_comp, actionMap_comp, tensorμ_unit_outer] at h
  rw [← h, ← ha, ← N.map_comp_assoc, ← N.map_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · change (λ_ (actionObj N w)).hom = (ε N ▷ actionObj N w ≫ actionTensorHom N (𝟙_ B) w) ≫
      actionMap N (λ_ w).hom
    rw [Category.assoc, reassoc_of% (unit_actionTensorHom_left (N := N)), actionMap_comp,
        Iso.inv_hom_id]
    change _ = _ ≫ N.map (𝟙 _)
    rw [N.map_id, Category.comp_id]
  · simp [Prod.mkHom]

include ha haμ in
theorem cross_comparison_inner (z w : B) :
    μ N (actionObj N w, 𝟙_ B) (𝟙_ Φ, z) ≫
        N.map (Prod.mkHom (ρ_ (actionObj N w)).hom (λ_ z).hom) ≫ (a w z).hom =
      (i (actionObj N w)).hom ▷ actionObj N z ≫ (unitTwistAfter i a w ⊗ₘ unitTwist N a z) ≫
        actionTensorHom N w z := by
  have h := congrArg (fun f => (N.obj (actionObj N w, 𝟙_ B) ◁ N.map (X := (𝟙_ Φ, z))
    (Y := (actionObj N (𝟙_ B), z)) (Prod.mkHom (ε N) (𝟙 z))) ≫ f ≫
      actionMap N ((ρ_ w).hom ⊗ₘ (λ_ z).hom)) (haμ w (𝟙_ B) (𝟙_ B) z)
  simp only [Category.assoc] at h
  have hl : (N.obj (actionObj N w, 𝟙_ B) ◁ N.map (X := (𝟙_ Φ, z))
      (Y := (actionObj N (𝟙_ B), z)) (Prod.mkHom (ε N) (𝟙 z))) ≫
        ((a w (𝟙_ B)).hom ⊗ₘ (a (𝟙_ B) z).hom) =
      (i (actionObj N w)).hom ▷ actionObj N z ≫ (unitTwistAfter i a w ⊗ₘ unitTwist N a z) ≫
        (actionMap N (ρ_ w).inv ⊗ₘ actionMap N (λ_ z).inv) := by
    have hz : unitTwist N a z ≫ actionMap N (λ_ z).inv =
        N.map (X := (𝟙_ Φ, z)) (Y := (actionObj N (𝟙_ B), z))
          (Prod.mkHom (ε N) (𝟙 z)) ≫ (a (𝟙_ B) z).hom := by
      rw [unitTwist, Category.assoc, Category.assoc, actionMap_comp, Iso.hom_inv_id]
      change _ ≫ _ ≫ N.map (𝟙 _) = _
      rw [N.map_id, Category.comp_id]
    have hw : (i (actionObj N w)).hom ≫ unitTwistAfter i a w ≫ actionMap N (ρ_ w).inv =
        (a w (𝟙_ B)).hom := by
      rw [unitTwistAfter, Category.assoc, Category.assoc, actionMap_comp, Iso.hom_inv_id,
        Iso.hom_inv_id_assoc]
      change _ ≫ N.map (𝟙 _) = _
      rw [N.map_id, Category.comp_id]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hz, hw]
  rw [reassoc_of% hl, μ_natural_right_assoc, reassoc_of% (actionTensorHom_natural (N := N))] at h
  rw [actionMap_comp, actionMap_comp, tensorμ_unit_inner] at h
  have hid : actionMap N (𝟙 (w ⊗ z)) = 𝟙 _ := N.map_id _
  rw [hid, Category.comp_id] at h
  rw [← h, ← ha, ← N.map_comp_assoc, ← N.map_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · change (ρ_ (actionObj N w)).hom = (actionObj N w ◁ ε N ≫ actionTensorHom N w (𝟙_ B)) ≫
      actionMap N (ρ_ w).hom
    rw [Category.assoc, reassoc_of% (unit_actionTensorHom_right (N := N)), actionMap_comp,
        Iso.inv_hom_id]
    change _ = _ ≫ N.map (𝟙 _)
    rw [N.map_id, Category.comp_id]
  · simp [Prod.mkHom]

variable (hi : ∀ {φ ψ : Φ} (f : φ ⟶ ψ), actionMapLeft N f ≫ (i ψ).hom = (i φ).hom ≫ f)
  (hθ : ∀ (z : B) (φ : Φ), unitTwist N a z ▷ φ ≫ (actionBraiding N i z φ).hom =
    (actionBraiding N i z φ).hom ≫ φ ◁ unitTwist N a z)

include ha haμ hi hθ in
/-- The braiding of `B` goes to the half-braiding. -/
theorem actionTensorHom_braiding (z w : B) :
    actionTensorHom N z w ≫ actionMap N (β_ z w).hom =
      (actionBraiding N i z (actionObj N w)).hom ≫ actionTensorHom N w z := by
  have h : (unitTwist N a z ⊗ₘ unitTwistAfter i a w) ≫ actionTensorHom N z w ≫
      actionMap N (β_ z w).hom = (actionBraiding N i z (actionObj N w)).hom ≫
        (unitTwistAfter i a w ⊗ₘ unitTwist N a z) ≫ actionTensorHom N w z := by
    rw [← cancel_epi (actionObj N z ◁ (i (actionObj N w)).hom),
      ← cross_comparison_outer a ha haμ z w]
    simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
      MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← cross_comparison_inner a ha haμ z w, reassoc_of% imageCross_μ,
      ← N.map_comp_assoc]
    congr 3
    refine Prod.ext ?_ ?_
    · change (λ_ _).hom = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (ρ_ _).hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (ρ_ z).hom = ((ρ_ z).hom ≫ (λ_ z).inv) ≫ (λ_ z).hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs : (actionBraiding N i z (actionObj N w)).hom ≫
      (unitTwistAfter i a w ⊗ₘ unitTwist N a z) =
      (unitTwist N a z ⊗ₘ unitTwistAfter i a w) ≫ (actionBraiding N i z (actionObj N w)).hom := by
    rw [tensorHom_def, ← reassoc_of% (actionBraiding_natural hi z (unitTwistAfter i a w)), ← hθ,
      tensorHom_def'_assoc]
  rwa [reassoc_of% hs, cancel_epi] at h

variable (hμ : ∀ φ ψ : Φ, μ N (φ, 𝟙_ B) (ψ, 𝟙_ B) ≫
    N.map (Prod.mkHom (𝟙 (φ ⊗ ψ)) (λ_ (𝟙_ B)).hom) ≫ (i (φ ⊗ ψ)).hom = (i φ).hom ⊗ₘ (i ψ).hom)

attribute [local instance] actionCentreMonoidal

/-- **The functor to the centre is braided.** -/
@[instance_reducible]
def actionCentreBraided : (actionCentre N i hi hμ).Braided where
  braided z w := TensorCat.DrinfeldCenter.hom_ext
    (actionTensorHom_braiding a ha haμ hi hθ z w)

end Braided

section Twist

variable {Φ : Type u₁} [Category.{v₁} Φ] [MonoidalCategory Φ] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {N : Φ × B ⥤ Φ} [N.Monoidal] {i : ∀ φ : Φ, N.obj (φ, 𝟙_ B) ≅ φ}

/-- Automorphisms of the action that respect its tensor structure commute with the half-braidings.
-/
theorem actionBraiding_twist
    (hi : ∀ {φ ψ : Φ} (f : φ ⟶ ψ), actionMapLeft N f ≫ (i ψ).hom = (i φ).hom ≫ f)
    (Θ : N ≅ N) (hΘ : ∀ p q : Φ × B,
      μ N p q ≫ Θ.hom.app (p ⊗ q) = (Θ.hom.app p ⊗ₘ Θ.hom.app q) ≫ μ N p q)
    (z : B) (φ : Φ) :
    Θ.hom.app (𝟙_ Φ, z) ▷ φ ≫ (actionBraiding N i z φ).hom =
      (actionBraiding N i z φ).hom ≫ φ ◁ Θ.hom.app (𝟙_ Φ, z) := by
  let κ : φ ≅ φ := (i φ).symm ≪≫ Θ.app (φ, 𝟙_ B) ≪≫ i φ
  have hc : (Θ.hom.app (𝟙_ Φ, z) ⊗ₘ Θ.hom.app (φ, 𝟙_ B)) ≫ (imageCross N (prodCross z φ)).hom =
      (imageCross N (prodCross z φ)).hom ≫
        (Θ.hom.app (φ, 𝟙_ B) ⊗ₘ Θ.hom.app (𝟙_ Φ, z)) := by
    rw [← cancel_mono (μ N (φ, 𝟙_ B) (𝟙_ Φ, z)), Category.assoc, Category.assoc, imageCross_μ,
      ← reassoc_of% hΘ, ← hΘ, reassoc_of% imageCross_μ,
      Θ.hom.naturality]
  have h : (Θ.hom.app (𝟙_ Φ, z) ⊗ₘ κ.hom) ≫ (actionBraiding N i z φ).hom =
      (actionBraiding N i z φ).hom ≫ (κ.hom ⊗ₘ Θ.hom.app (𝟙_ Φ, z)) := by
    simp only [actionBraiding, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom,
      MonoidalCategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc, κ, Iso.app_hom]
    rw [← id_tensorHom (actionObj N z), ← tensorHom_id]
    simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc,
      Category.comp_id, Category.id_comp, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
    have e₁ : Θ.hom.app (𝟙_ Φ, z) ⊗ₘ (i φ).inv ≫ Θ.hom.app (φ, 𝟙_ B) =
        (𝟙 _ ⊗ₘ (i φ).inv) ≫ (Θ.hom.app (𝟙_ Φ, z) ⊗ₘ Θ.hom.app (φ, 𝟙_ B)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have e₂ : (Θ.hom.app (φ, 𝟙_ B) ≫ (i φ).hom) ⊗ₘ Θ.hom.app (𝟙_ Φ, z) =
        (Θ.hom.app (φ, 𝟙_ B) ⊗ₘ Θ.hom.app (𝟙_ Φ, z)) ≫ ((i φ).hom ⊗ₘ 𝟙 _) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    rw [e₁, e₂, Category.assoc, reassoc_of% hc]
  rw [← cancel_epi (actionObj N z ◁ κ.hom), reassoc_of% (actionBraiding_natural hi z κ.hom),
    ← tensorHom_def'_assoc, h, tensorHom_def]

end Twist

end HigherFusion
