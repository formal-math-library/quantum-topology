/-
The braided functor to the Drinfeld centre given by an associative action.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAction

/-!
# The centre from an associative action

Let `N : Φ × B ⥤ Φ` be a monoidal functor with a monoidal isomorphism `N (φ, 𝟙) ≅ φ` and an
isomorphism `N (N (φ, w), z) ≅ N (φ, w ⊗ z)` that is monoidal through the interchange of the
middle factors. Its value at `φ = 𝟙` is the comparison that `HigherFusion.actionCentreBraided`
asks for, and the automorphism that acting first by the unit gives is then central, so `N` gives
a braided functor from `B` to the Drinfeld centre of `Φ`.

* `HigherFusion.ActionAssociator`: such an isomorphism.
* `HigherFusion.ActionAssociator.centre`, `ActionAssociator.centreMonoidal`,
  `ActionAssociator.centreBraided`: the braided functor.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {Φ : Type u₁} [Category.{v₁} Φ] [MonoidalCategory Φ] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] [BraidedCategory B]

/-- The data and laws of a unital and associative action of `B` on `Φ` by monoidal functors. -/
structure ActionAssociator (N : Φ × B ⥤ Φ) [N.Monoidal] where
  /-- Acting by the unit is the identity. -/
  unitor : ∀ φ : Φ, N.obj (φ, 𝟙_ B) ≅ φ
  unitor_natural : ∀ {φ ψ : Φ} (f : φ ⟶ ψ),
    actionMapLeft N f ≫ (unitor ψ).hom = (unitor φ).hom ≫ f
  unitor_tensor : ∀ φ ψ : Φ, μ N (φ, 𝟙_ B) (ψ, 𝟙_ B) ≫
    N.map (Prod.mkHom (𝟙 (φ ⊗ ψ)) (λ_ (𝟙_ B)).hom) ≫ (unitor (φ ⊗ ψ)).hom =
      (unitor φ).hom ⊗ₘ (unitor ψ).hom
  unitor_unit : ε N ≫ (unitor (𝟙_ Φ)).hom = 𝟙 _
  /-- Acting twice is acting by the product. -/
  assoc : ∀ (φ : Φ) (w z : B), N.obj (N.obj (φ, w), z) ≅ N.obj (φ, w ⊗ z)
  assoc_natural : ∀ {φ φ' : Φ} {w w' z z' : B} (f : φ ⟶ φ') (g : w ⟶ w') (h : z ⟶ z'),
    N.map (Prod.mkHom (N.map (Prod.mkHom f g)) h) ≫ (assoc φ' w' z').hom =
      (assoc φ w z).hom ≫ N.map (Prod.mkHom f (g ⊗ₘ h))
  assoc_tensor : ∀ (φ φ' : Φ) (w w' z z' : B),
    μ N (N.obj (φ, w), z) (N.obj (φ', w'), z') ≫
        N.map (Prod.mkHom (μ N (φ, w) (φ', w')) (𝟙 (z ⊗ z'))) ≫
          (assoc (φ ⊗ φ') (w ⊗ w') (z ⊗ z')).hom =
      ((assoc φ w z).hom ⊗ₘ (assoc φ' w' z').hom) ≫ μ N (φ, w ⊗ z) (φ', w' ⊗ z') ≫
        N.map (Prod.mkHom (𝟙 (φ ⊗ φ')) (tensorμ w z w' z'))

namespace ActionAssociator

variable {N : Φ × B ⥤ Φ} [N.Monoidal] (A : ActionAssociator N)

omit [MonoidalCategory Φ] [MonoidalCategory B] [BraidedCategory B] [N.Monoidal] in
/-- Two images of pairs, composed. -/
theorem map_mkHom_comp {φ φ' φ'' : Φ} {z z' z'' : B} (f : φ ⟶ φ') (f' : φ' ⟶ φ'') (g : z ⟶ z')
    (g' : z' ⟶ z'') :
    N.map (Prod.mkHom f g) ≫ N.map (Prod.mkHom f' g') =
      N.map (Prod.mkHom (f ≫ f') (g ≫ g')) :=
  (N.map_comp _ _).symm

/-- The comparison of acting twice, starting from the unit. -/
def unitAssoc (w z : B) : N.obj (actionObj N w, z) ≅ actionObj N (w ⊗ z) :=
  A.assoc (𝟙_ Φ) w z

theorem unitAssoc_natural {w w' z z' : B} (f : w ⟶ w') (g : z ⟶ z') :
    N.map (Prod.mkHom (actionMap N f) g) ≫ (A.unitAssoc w' z').hom =
      (A.unitAssoc w z).hom ≫ actionMap N (f ⊗ₘ g) :=
  A.assoc_natural _ _ _

theorem unitAssoc_tensor (w w' z z' : B) :
    μ N (actionObj N w, z) (actionObj N w', z') ≫
        N.map (Prod.mkHom (actionTensorHom N w w') (𝟙 (z ⊗ z'))) ≫
          (A.unitAssoc (w ⊗ w') (z ⊗ z')).hom =
      ((A.unitAssoc w z).hom ⊗ₘ (A.unitAssoc w' z').hom) ≫
        actionTensorHom N (w ⊗ z) (w' ⊗ z') ≫ actionMap N (tensorμ w z w' z') := by
  simp only [unitAssoc, actionTensorHom, Category.assoc]
  rw [← Category.id_comp (𝟙 (z ⊗ z')), ← map_mkHom_comp, Category.assoc, A.assoc_natural,
    reassoc_of% (A.assoc_tensor (𝟙_ Φ) (𝟙_ Φ) w w' z z'), map_mkHom_comp, map_mkHom_comp]
  simp

/-- The middle units of four factors cancel. -/
theorem tensorμ_unit_first (z z' : B) :
    tensorμ (𝟙_ B) z (𝟙_ B) z' ≫ ((λ_ (𝟙_ B)).hom ⊗ₘ 𝟙 (z ⊗ z')) ≫ (λ_ (z ⊗ z')).hom =
      (λ_ z).hom ⊗ₘ (λ_ z').hom := by
  simp [tensorμ, tensorHom_def, braiding_tensorUnit_right]

/-- The automorphism of the action that acting first by the unit gives, at an object. -/
def twistApp (φ : Φ) (z : B) : N.obj (φ, z) ≅ N.obj (φ, z) :=
  N.mapIso (Iso.prod (A.unitor φ).symm (Iso.refl z)) ≪≫ A.assoc φ (𝟙_ B) z ≪≫
    N.mapIso (Iso.prod (Iso.refl φ) (λ_ z))

theorem twistApp_hom (φ : Φ) (z : B) :
    (A.twistApp φ z).hom = N.map (Prod.mkHom (A.unitor φ).inv (𝟙 z)) ≫
      (A.assoc φ (𝟙_ B) z).hom ≫ N.map (Prod.mkHom (𝟙 φ) (λ_ z).hom) :=
  rfl

/-- The automorphism of the action that acting first by the unit gives. -/
def twist : N ≅ N :=
  NatIso.ofComponents (fun p => A.twistApp p.1 p.2) fun {p q} f => by
    rw [twistApp_hom, twistApp_hom]
    change N.map (Prod.mkHom f.1 f.2) ≫ _ = _ ≫ N.map (Prod.mkHom f.1 f.2)
    have h : f.1 ≫ (A.unitor q.1).inv = (A.unitor p.1).inv ≫ actionMapLeft N f.1 := by
      rw [Iso.comp_inv_eq, Category.assoc, A.unitor_natural, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, map_mkHom_comp, h, Category.comp_id, ← Category.id_comp f.2,
      ← map_mkHom_comp, Category.assoc, reassoc_of% (A.assoc_natural f.1 (𝟙 (𝟙_ B)) f.2)]
    simp only [Category.assoc, map_mkHom_comp, Category.id_comp, Category.comp_id]
    simp

theorem twist_tensor (p q : Φ × B) :
    μ N p q ≫ A.twist.hom.app (p ⊗ q) =
      (A.twist.hom.app p ⊗ₘ A.twist.hom.app q) ≫ μ N p q := by
  obtain ⟨φ, z⟩ := p
  obtain ⟨φ', z'⟩ := q
  change μ N (φ, z) (φ', z') ≫ (A.twistApp (φ ⊗ φ') (z ⊗ z')).hom =
    ((A.twistApp φ z).hom ⊗ₘ (A.twistApp φ' z').hom) ≫ μ N (φ, z) (φ', z')
  have hu : (A.unitor (φ ⊗ φ')).inv = ((A.unitor φ).inv ⊗ₘ (A.unitor φ').inv) ≫
      μ N (φ, 𝟙_ B) (φ', 𝟙_ B) ≫ N.map (Prod.mkHom (𝟙 (φ ⊗ φ')) (λ_ (𝟙_ B)).hom) := by
    rw [← cancel_mono (A.unitor (φ ⊗ φ')).hom, Category.assoc, Category.assoc, A.unitor_tensor]
    simp
  have hsplit : N.map (Prod.mkHom (A.unitor (φ ⊗ φ')).inv (𝟙 (z ⊗ z'))) =
      N.map ((Prod.mkHom (A.unitor φ).inv (𝟙 z) : ((φ, z) : Φ × B) ⟶ _) ⊗ₘ
          (Prod.mkHom (A.unitor φ').inv (𝟙 z') : ((φ', z') : Φ × B) ⟶ _)) ≫
        N.map (Prod.mkHom (μ N (φ, 𝟙_ B) (φ', 𝟙_ B)) (𝟙 (z ⊗ z'))) ≫
          N.map (Prod.mkHom (N.map (Prod.mkHom (𝟙 (φ ⊗ φ')) (λ_ (𝟙_ B)).hom))
            (𝟙 (z ⊗ z'))) := by
    rw [← N.map_comp, ← N.map_comp]
    refine congrArg N.map (Prod.ext hu ?_)
    simp [Prod.mkHom]
  rw [twistApp_hom, twistApp_hom, twistApp_hom, hsplit]
  simp only [Category.assoc]
  rw [← μ_natural_assoc, reassoc_of% (A.assoc_natural (𝟙 (φ ⊗ φ')) (λ_ (𝟙_ B)).hom
      (𝟙 (z ⊗ z'))), reassoc_of% (A.assoc_tensor φ φ' (𝟙_ B) (𝟙_ B) z z'),
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
  congr 2
  rw [map_mkHom_comp, map_mkHom_comp, μ_natural]
  congr 2
  exact Prod.ext (by simp [Prod.mkHom]) (tensorμ_unit_first z z')

theorem unitTwist_eq (z : B) : unitTwist N A.unitAssoc z = A.twist.hom.app (𝟙_ Φ, z) := by
  have h : (A.unitor (𝟙_ Φ)).inv = ε N := by
    rw [← cancel_mono (A.unitor (𝟙_ Φ)).hom, Iso.inv_hom_id, A.unitor_unit]
  change _ = (A.twistApp (𝟙_ Φ) z).hom
  rw [twistApp_hom, h]
  rfl

theorem unitTwist_central (z : B) (φ : Φ) :
    unitTwist N A.unitAssoc z ▷ φ ≫ (actionBraiding N A.unitor z φ).hom =
      (actionBraiding N A.unitor z φ).hom ≫ φ ◁ unitTwist N A.unitAssoc z := by
  rw [A.unitTwist_eq]
  exact actionBraiding_twist A.unitor_natural A.twist A.twist_tensor z φ

/-- The functor to the centre. -/
def centre : B ⥤ TensorCat.DrinfeldCenter Φ :=
  actionCentre N A.unitor A.unitor_natural A.unitor_tensor

/-- The functor to the centre is monoidal. -/
@[instance_reducible]
def centreMonoidal : A.centre.Monoidal :=
  actionCentreMonoidal N A.unitor A.unitor_natural A.unitor_tensor

attribute [local instance] centreMonoidal

/-- **The functor to the centre is braided.** -/
@[instance_reducible]
def centreBraided : A.centre.Braided :=
  actionCentreBraided A.unitAssoc A.unitAssoc_natural A.unitAssoc_tensor A.unitor_natural
    A.unitTwist_central A.unitor_tensor

end ActionAssociator

end HigherFusion
