/-
Bimodule categories with a free central generator are regular.
-/
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.LineatorLaws
import Canon.TensorCat.BimoduleBalancedAction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Bimodule categories with a central generator

Let `Z` be a bimodule category over `C` on both sides and `n` an object of `Z` with isomorphisms
`c ⊙ₗ n ≅ n ⊙ᵣ c`, natural, multiplicative and unital in `c`. Multiplication of `n` from the
right is then a bimodule functor from the regular bimodule, so `Z` is regular when `n` generates
`Z` freely as a right module category.

* `FusionFieldTheory.nonempty_equivalence_regular_of_generator`: the equivalence.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

/-- The exchange of a product with a generator, at the objects of the regular bimodule. -/
noncomputable def generatorLineator {C : FinTensorCat.{w, v, u} k} {Z : FinBimodCat k C C} (n : Z.carrier)
    (U : ∀ c : C.carrier, n ⊙ᵣ c ≅ c ⊙ₗ n) (c c' : C.carrier) :
    n ⊙ᵣ (c ⊗ c') ≅ c ⊙ₗ (n ⊙ᵣ c') :=
  αᵣ n c c' ≪≫ asIso ((U c).hom ⊵ᵣ c') ≪≫ middleAssocIso c n c'

variable {C : FinTensorCat.{w, v, u} k} {Z : FinBimodCat k C C} {n : Z.carrier}
  {U : ∀ c : C.carrier, n ⊙ᵣ c ≅ c ⊙ₗ n}

/-- The exchange with a product is natural in the factor moved out. -/
theorem generatorLineator_naturality_left
    (hnat : ∀ {c c'} (g : c ⟶ c'), n ⊴ᵣ g ≫ (U c').hom = (U c).hom ≫ g ⊵ₗ n)
    {c c' : C.carrier} (g : c ⟶ c') (x : C.carrier) :
    n ⊴ᵣ (g ▷ x) ≫ (generatorLineator n U c' x).hom =
      (generatorLineator n U c x).hom ≫ g ⊵ₗ (n ⊙ᵣ x) := by
  have h1 : n ⊴ᵣ (g ▷ x) ≫ (αᵣ n c' x).hom = (αᵣ n c x).hom ≫ (n ⊴ᵣ g) ⊵ᵣ x := by simp
  simp only [generatorLineator, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% h1, ← MonoidalRightAction.comp_actionHomLeft_assoc, hnat,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    show (g ⊵ₗ n) ⊵ᵣ x ≫ (middleAssocIso c' n x).hom =
      (middleAssocIso c n x).hom ≫ g ⊵ₗ (n ⊙ᵣ x) by
        simpa using middleAssocIso_hom_naturality g (𝟙 n) (𝟙 x)]

/-- The exchange with a product is natural in the factor kept. -/
theorem generatorLineator_naturality_right (c : C.carrier) {x x' : C.carrier} (g : x ⟶ x') :
    n ⊴ᵣ (c ◁ g) ≫ (generatorLineator n U c x').hom =
      (generatorLineator n U c x).hom ≫ c ⊴ₗ (n ⊴ᵣ g) := by
  have h1 : n ⊴ᵣ (c ◁ g) ≫ (αᵣ n c x').hom = (αᵣ n c x).hom ≫ (n ⊙ᵣ c) ⊴ᵣ g := by simp
  simp only [generatorLineator, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% h1, MonoidalRightAction.action_exchange_assoc,
    show (c ⊙ₗ n) ⊴ᵣ g ≫ (middleAssocIso c n x').hom =
      (middleAssocIso c n x).hom ≫ c ⊴ₗ (n ⊴ᵣ g) by
        simpa using middleAssocIso_hom_naturality (𝟙 c) (𝟙 n) g]

/-- The exchange with a product is compatible with the middle associators. -/
theorem generatorLineator_middle (c x d : C.carrier) :
    n ⊴ᵣ (α_ c x d).hom ≫ (generatorLineator n U c (x ⊗ d)).hom ≫ c ⊴ₗ (αᵣ n x d).hom =
      (αᵣ n (c ⊗ x) d).hom ≫ (generatorLineator n U c x).hom ⊵ᵣ d ≫
        (middleAssocIso c (n ⊙ᵣ x) d).hom := by
  simp only [generatorLineator, Iso.trans_hom, asIso_hom, Category.assoc,
    MonoidalRightAction.comp_actionHomLeft]
  rw [pentagon_right]
  have h1 : (U c).hom ⊵ᵣ (x ⊗ d) ≫ (αᵣ (c ⊙ₗ n) x d).hom =
      (αᵣ (n ⊙ᵣ c) x d).hom ≫ ((U c).hom ⊵ᵣ x) ⊵ᵣ d := by simp
  rw [reassoc_of% h1, ← MonoidalRightAction.actionHom_associator_assoc]

/-- The exchange with a product is associative, by multiplicativity. -/
theorem generatorLineator_associativity
    (hmul : ∀ c c', (U (c ⊗ c')).hom =
      (generatorLineator n U c c').hom ≫ c ⊴ₗ (U c').hom ≫ (αₗ c c' n).inv)
    (c c' x : C.carrier) :
    (generatorLineator n U (c ⊗ c') x).hom ≫ (αₗ c c' (n ⊙ᵣ x)).hom =
      n ⊴ᵣ (α_ c c' x).hom ≫ (generatorLineator n U c (c' ⊗ x)).hom ≫
        c ⊴ₗ (generatorLineator n U c' x).hom := by
  have h := reassoc_of% (generatorLineator_middle (n := n) (U := U) c c' x)
  conv_lhs => simp only [generatorLineator, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [hmul]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← pentagon_left c c' n x]
  have h3 : (c ⊴ₗ (U c').hom) ⊵ᵣ x ≫ (middleAssocIso c (c' ⊙ₗ n) x).hom =
      (middleAssocIso c (n ⊙ᵣ c') x).hom ≫ c ⊴ₗ ((U c').hom ⊵ᵣ x) := by
    simpa using middleAssocIso_hom_naturality (𝟙 c) (U c').hom (𝟙 x)
  rw [MonoidalRightAction.inv_hom_actionHomLeft_assoc, reassoc_of% h3]
  conv_rhs =>
    rw [show (generatorLineator n U c' x).hom =
      (αᵣ n c' x).hom ≫ (U c').hom ⊵ᵣ x ≫ (middleAssocIso c' n x).hom from rfl,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp]
  rw [h]

/-- The exchange with a product is unital. -/
theorem generatorLineator_unitality
    (hone : (U (𝟙_ C.carrier)).hom ≫ (λₗ n).hom = (ρᵣ n).hom) (x : C.carrier) :
    (generatorLineator n U (𝟙_ C.carrier) x).hom ≫ (λₗ (n ⊙ᵣ x)).hom =
      n ⊴ᵣ (λ_ x).hom := by
  simp only [generatorLineator, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [triangle_left, ← MonoidalRightAction.comp_actionHomLeft, hone]
  simp

/-- A bimodule category freely generated on the right by an object that commutes, naturally,
multiplicatively and unitally, with all of `C` is the regular bimodule. -/
theorem nonempty_equivalence_regular_of_generator (n : Z.carrier)
    (U : ∀ c : C.carrier, n ⊙ᵣ c ≅ c ⊙ₗ n)
    (hnat : ∀ {c c'} (g : c ⟶ c'), n ⊴ᵣ g ≫ (U c').hom = (U c).hom ≫ g ⊵ₗ n)
    (hmul : ∀ c c', (U (c ⊗ c')).hom =
      (generatorLineator n U c c').hom ≫ c ⊴ₗ (U c').hom ≫ (αₗ c c' n).inv)
    (hone : (U (𝟙_ C.carrier)).hom ≫ (λₗ n).hom = (ρᵣ n).hom)
    (hfree : ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).IsEquivalence) :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  let Φ : C.carrier ⥤ Z.carrier :=
    (BalancedFunctor.ofRightAction k C.carrier Z.carrier Z.rightAction_bilinear).functor.obj n
  have h := leftLineator_inv_laws Φ (fun c x => generatorLineator n U c x)
    (fun g x => generatorLineator_naturality_left hnat g x)
    (fun c _ _ g => generatorLineator_naturality_right c g)
    (fun c c' x => generatorLineator_associativity hmul c c' x)
    (fun x => generatorLineator_unitality hone x)
  let _ : Φ.LeftLinear C.carrier :=
    { μₗ := fun c x => (generatorLineator n U c x).inv
      δₗ := fun c x => (generatorLineator n U c x).hom
      δₗ_naturality_left := fun g x => generatorLineator_naturality_left hnat g x
      δₗ_naturality_right := fun c _ _ g => generatorLineator_naturality_right c g
      δₗ_associativity := fun c c' x => generatorLineator_associativity hmul c c' x
      δₗ_unitality_inv := h.1
      μₗ_naturality_left := h.2.1
      μₗ_naturality_right := h.2.2.1
      μₗ_associativity := h.2.2.2.1
      μₗ_unitality := h.2.2.2.2
      μₗ_comp_δₗ := fun _ _ => Iso.inv_hom_id _
      δₗ_comp_μₗ := fun _ _ => Iso.hom_inv_id _ }
  let a : regular C ⟶ Z :=
    { toFunctor := Φ
      leftLinear := ‹_›
      rightLinear := BalancedFunctor.ofRightAction.rightLinear k C.carrier Z.carrier
        Z.rightAction_bilinear n
      isRightExactLinear := Z.rightAction_bilinear.2 n
      middle := fun c x d => generatorLineator_middle c x d }
  obtain ⟨a', ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence a hfree
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

end FusionFieldTheory
