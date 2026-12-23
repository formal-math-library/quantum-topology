/-
Legs of tensor products.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Simples
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.PointTensor

/-!
# Legs of tensor products

If the product in the group represents the tensor product of members, the tensor product of two
presented objects is presented over the convolution of their shapes.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.pairHom`: the equivalence `X (g * h) ⟶ X g ⊗ X h`.
* `HigherFusion.IsSimpleGroup.tensorChart`: the chart of a tensor product.
* `HigherFusion.map₂_smul_left`, `HigherFusion.map₂_smul_right`: homogeneity of `⊗` on
  2-morphisms.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

section Linear

variable (hM : MD.IsLinear k) {a b a' b' : D} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
include hM

/-- Tensoring with a zero 2-morphism on the left gives zero. -/
theorem map₂_zero_left (θ : f' ⟶ g') : MD.tensorHom₂ (0 : f ⟶ g) θ = 0 := by
  simpa using hM.map₂_add_smul_left (0 : f ⟶ g) 0 θ 1

/-- Tensoring with a zero 2-morphism on the right gives zero. -/
theorem map₂_zero_right (η : f ⟶ g) : MD.tensorHom₂ η (0 : f' ⟶ g') = 0 := by
  simpa using hM.map₂_add_smul_right η (0 : f' ⟶ g') 0 1

/-- The tensor product of 2-morphisms is homogeneous on the left. -/
theorem map₂_smul_left (c : k) (η : f ⟶ g) (θ : f' ⟶ g') :
    MD.tensorHom₂ (c • η) θ = c • MD.tensorHom₂ η θ := by
  simpa [map₂_zero_left hM] using hM.map₂_add_smul_left 0 η θ c

/-- The tensor product of 2-morphisms is homogeneous on the right. -/
theorem map₂_smul_right (c : k) (η : f ⟶ g) (θ : f' ⟶ g') :
    MD.tensorHom₂ η (c • θ) = c • MD.tensorHom₂ η θ := by
  simpa [map₂_zero_right hM] using hM.map₂_add_smul_right η 0 θ c

/-- The tensor product of 2-morphisms takes finite sums to double sums. -/
theorem map₂_sum_sum {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') (η : ι → (f ⟶ g))
    (θ : ι' → (f' ⟶ g')) :
    MD.tensorHom₂ (∑ i ∈ s, η i) (∑ j ∈ s', θ j) =
      ∑ i ∈ s, ∑ j ∈ s', MD.tensorHom₂ (η i) (θ j) := by
  have h1 : ∀ θ' : f' ⟶ g', MD.tensorHom₂ (∑ i ∈ s, η i) θ' =
      ∑ i ∈ s, MD.tensorHom₂ (η i) θ' := fun θ' =>
    map_sum (AddMonoidHom.mk' (fun η' : f ⟶ g => MD.tensorHom₂ η' θ') fun η' η'' => by
      simpa using hM.map₂_add_smul_left η' η'' θ' 1) η s
  rw [h1]
  exact Finset.sum_congr rfl fun i _ =>
    map_sum (AddMonoidHom.mk' (fun θ' : f' ⟶ g' => MD.tensorHom₂ (η i) θ') fun θ' θ'' => by
      simpa using hM.map₂_add_smul_right (η i) θ' θ'' 1) θ s'

/-- The tensor product with a zero 1-morphism on the left is zero. -/
theorem isZero_tensorHom_left (h : IsZero f) (f' : a' ⟶ b') : IsZero (MD.tensorHom f f') := by
  rw [IsZero.iff_id_eq_zero, ← MD.tensor.map₂_id]
  change MD.tensorHom₂ (𝟙 f) (𝟙 f') = 0
  rw [(IsZero.iff_id_eq_zero f).1 h, map₂_zero_left hM]

/-- The tensor product with a zero 1-morphism on the right is zero. -/
theorem isZero_tensorHom_right (f : a ⟶ b) (h : IsZero f') : IsZero (MD.tensorHom f f') := by
  rw [IsZero.iff_id_eq_zero, ← MD.tensor.map₂_id]
  change MD.tensorHom₂ (𝟙 f) (𝟙 f') = 0
  rw [(IsZero.iff_id_eq_zero f').1 h, map₂_zero_right hM]

end Linear

section Functor

omit [∀ a b : D, Preadditive (a ⟶ b)]

variable {a b c a' b' c' : D}

/-- The tensor product of identity 2-morphisms. -/
theorem tensorHom₂_id (f : a ⟶ b) (f' : a' ⟶ b') :
    MD.tensorHom₂ (𝟙 f) (𝟙 f') = 𝟙 (MD.tensorHom f f') :=
  MD.tensor.map₂_id _

/-- The tensor product of vertical composites. -/
theorem tensorHom₂_comp {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} (η : f ⟶ g) (θ : g ⟶ h)
    (η' : f' ⟶ g') (θ' : g' ⟶ h') :
    MD.tensorHom₂ (η ≫ θ) (η' ≫ θ') = MD.tensorHom₂ η η' ≫ MD.tensorHom₂ θ θ' :=
  MD.tensor.map₂_comp (f := f ×ₘ f') (g := g ×ₘ g') (h := h ×ₘ h') (η ×ₘ η') (θ ×ₘ θ')

/-- The tensor product of whiskered 2-morphisms on the right. -/
theorem tensorHom₂_whiskerRight {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (η' : f' ⟶ g')
    (l : b ⟶ c) (l' : b' ⟶ c') :
    MD.tensorHom₂ (η ▷ l) (η' ▷ l') = (tensorator MD.tensor f l f' l').inv ≫
      MD.tensorHom₂ η η' ▷ MD.tensorHom l l' ≫ (tensorator MD.tensor g l g' l').hom :=
  MD.tensor.map₂_whisker_right (f := f ×ₘ f') (g := g ×ₘ g') (η ×ₘ η') (l ×ₘ l')

/-- The tensor product of whiskered 2-morphisms on the left. -/
theorem tensorHom₂_whiskerLeft (l : a ⟶ b) (l' : a' ⟶ b') {f g : b ⟶ c} {f' g' : b' ⟶ c'}
    (η : f ⟶ g) (η' : f' ⟶ g') :
    MD.tensorHom₂ (l ◁ η) (l' ◁ η') = (tensorator MD.tensor l f l' f').inv ≫
      MD.tensorHom l l' ◁ MD.tensorHom₂ η η' ≫ (tensorator MD.tensor l g l' g').hom :=
  MD.tensor.map₂_whisker_left (l ×ₘ l') (g := f ×ₘ f') (h := g ×ₘ g') (η ×ₘ η')

/-- The 2-morphism of a tensor product of invertible 2-morphisms. -/
theorem tensorHomIso_hom_eq {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g) (e' : f' ≅ g') :
    (MD.tensorHomIso e e').hom = MD.tensorHom₂ e.hom e'.hom :=
  rfl

/-- The tensor product of associators. -/
theorem tensorHom₂_associator {d d' : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (f' : a' ⟶ b')
    (g' : b' ⟶ c') (h' : c' ⟶ d') :
    MD.tensorHom₂ (α_ f g h).hom (α_ f' g' h').hom =
      (tensorator MD.tensor (f ≫ g) h (f' ≫ g') h').inv ≫
      (tensorator MD.tensor f g f' g').inv ▷ MD.tensorHom h h' ≫ (α_ _ _ _).hom ≫
      MD.tensorHom f f' ◁ (tensorator MD.tensor g h g' h').hom ≫
      (tensorator MD.tensor f (g ≫ h) f' (g' ≫ h')).hom :=
  MD.tensor.map₂_associator (f ×ₘ f') (g ×ₘ g') (h ×ₘ h')

end Functor

namespace IsSimpleGroup

variable {G : Type} [Group G] {X : G → D} (hS : IsSimpleGroup k MD X)

/-- The chosen equivalence `X (g * h) ⟶ X g ⊗ X h`. -/
def pairHom (g h : G) : X (g * h) ⟶ MD.tensorObj (X g) (X h) :=
  (hS.mul g h).choose

/-- The inverse of `pairHom`. -/
def pairInv (g h : G) : MD.tensorObj (X g) (X h) ⟶ X (g * h) :=
  (hS.mul g h).choose_spec.choose

/-- The unit of the chosen equivalence. -/
def pairUnit (g h : G) : 𝟙 (X (g * h)) ≅ hS.pairHom g h ≫ hS.pairInv g h :=
  (hS.mul g h).choose_spec.choose_spec.1.some

/-- The counit of the chosen equivalence. -/
def pairCounit (g h : G) :
    hS.pairInv g h ≫ hS.pairHom g h ≅ 𝟙 (MD.tensorObj (X g) (X h)) :=
  (hS.mul g h).choose_spec.choose_spec.2.some

variable [LocallyLinear k D] (hM : MD.IsLinear k) {A B : GradedTwoVect k G} {a b : D}

/-- The legs of a tensor product. -/
def tensorLegs (LA : Legs X A a) (LB : Legs X B b) :
    Legs X (tensorObj A B) (MD.tensorObj a b) where
  leg p := hS.pairHom _ _ ≫ MD.tensorHom (LA.leg p.1) (LB.leg p.2)
  proj p := MD.tensorHom (LA.proj p.1) (LB.proj p.2) ≫ hS.pairInv _ _
  unit p := ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator MD.tensor _ _ _ _ ≪≫
        MD.tensorHomIso (LA.unit p.1).some (LB.unit p.2).some ≪≫ MD.tensorIdIso _ _) _ ≪≫ λ_ _) ≪≫
    (hS.pairUnit _ _).symm⟩
  orth p q hpq := by
    have h0 : IsZero (MD.tensorHom (LA.leg p.1 ≫ LA.proj q.1) (LB.leg p.2 ≫ LB.proj q.2)) := by
      by_cases h : p.1 = q.1
      · exact isZero_tensorHom_right hM _ (LB.orth _ _ fun h' => hpq (Prod.ext h h'))
      · exact isZero_tensorHom_left hM (LA.orth _ _ h) _
    exact (isZero_comp_right k _ (isZero_comp_left k h0 _)).of_iso (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator MD.tensor _ _ _ _) _))
  total := by
    obtain ⟨P, I, h⟩ := LA.total
    obtain ⟨P', I', h'⟩ := LB.total
    let w : ∀ p : A.ι × B.ι,
        MD.tensorHom (LA.proj p.1 ≫ LA.leg p.1) (LB.proj p.2 ≫ LB.leg p.2) ≅
          (MD.tensorHom (LA.proj p.1) (LB.proj p.2) ≫ hS.pairInv (A.deg p.1) (B.deg p.2)) ≫
            hS.pairHom (A.deg p.1) (B.deg p.2) ≫ MD.tensorHom (LA.leg p.1) (LB.leg p.2) :=
      fun p => (tensorator MD.tensor _ _ _ _).symm ≪≫
        whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (hS.pairCounit _ _).symm _ ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm
    refine ⟨fun p => (MD.tensorIdIso a b).inv ≫ MD.tensorHom₂ (P p.1) (P' p.2) ≫ (w p).hom,
      fun p => (w p).inv ≫ MD.tensorHom₂ (I p.1) (I' p.2) ≫ (MD.tensorIdIso a b).hom, ?_⟩
    have hp : ∀ p : A.ι × B.ι,
        ((MD.tensorIdIso a b).inv ≫ MD.tensorHom₂ (P p.1) (P' p.2) ≫ (w p).hom) ≫
          (w p).inv ≫ MD.tensorHom₂ (I p.1) (I' p.2) ≫ (MD.tensorIdIso a b).hom =
        (MD.tensorIdIso a b).inv ≫ MD.tensorHom₂ (P p.1 ≫ I p.1) (P' p.2 ≫ I' p.2) ≫
          (MD.tensorIdIso a b).hom := fun p => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [← MD.tensor.map₂_comp_assoc]
      rfl
    change ∑ p : A.ι × B.ι, _ = _
    rw [Finset.sum_congr rfl fun p _ => hp p, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      Fintype.sum_prod_type]
    dsimp only
    rw [← map₂_sum_sum hM, h, h']
    rw [show MD.tensorHom₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) = 𝟙 (MD.tensorHom (𝟙 a) (𝟙 b)) from
      MD.tensor.map₂_id _]
    simp

variable [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]

/-- The chart of a tensor product. -/
@[implicit_reducible]
def tensorChart (P Q : Chart k X) : Chart k X :=
  ⟨tensorObj P.shape Q.shape, MD.tensorObj P.obj Q.obj, hS.tensorLegs hM P.legs Q.legs⟩

end IsSimpleGroup

end HigherFusion

end
