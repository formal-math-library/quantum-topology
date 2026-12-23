/-
The homomorphisms from a group to the Brauer–Picard 2-group of vector spaces given by 3-cocycles.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Canon.Lemmas.TensorCat.Picard.LabelClass
import Canon.Published2.TwoGroupHom
import Canon.TensorCat.TC.Vect

/-!
# Homomorphisms over vector spaces

For a group `G` and a 3-cocycle `ω` on `G` with values in the units of a field, all the bimodule
categories are the category of finite-dimensional vector spaces, the products are the tensor
product, and the associator of vector spaces is multiplied by the values of `ω`.

* `Published2.TwoGroupHom.ofCocycle ω hω`: this homomorphism.
* `Published2.TwoGroupHom.vectDim V`: the dimension of a vector space.
-/

noncomputable section

namespace Published2.TwoGroupHom

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat BimodClass groupCohomology
open Module

universe w

variable {k : Type w} [Field k] {G : Type} [Group G]

/-- The homomorphism from `G` over vector spaces whose associativity isomorphisms are those of
vector spaces multiplied by the values of the 3-cocycle `ω`. -/
def ofCocycle (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) :
    TwoGroupHom (labelClass (FinTensorCat.vect k) PUnit.{1}) G where
  obj _ := PUnit.unit
  product _ := FinBimodCat.Composite.leftUnit _
  isComposite_product _ := ⟨rfl, isInduced_leftUnit _⟩
  assoc {g h l _ _ _} _ _ _ _ := (leftUnitAssocIso _).smul (ω g h l)
  pentagon := by
    let V := (FinTensorCat.vect k).carrier
    have hl (r : kˣ) {x y : V} (f : x ⟶ y) (z : V) : ((r : k) • f) ▷ z = (r : k) • (f ▷ z) :=
      (tensorRight z).map_smul _ _
    have hr (r : kˣ) {x y : V} (f : x ⟶ y) (z : V) : z ◁ ((r : k) • f) = (r : k) • (z ◁ f) :=
      (tensorLeft z).map_smul _ _
    rintro g₁ g₂ g₃ g₄ _ _ _ _ _ _ rfl rfl rfl rfl _ rfl _ rfl _ _ (a : V) (b : V) (c : V) (d : V)
    change (((ω (g₁ * g₂) g₃ g₄ : kˣ) : k) • (α_ (a ⊗ b) c d).hom) ≫
        (((ω g₁ g₂ (g₃ * g₄) : kˣ) : k) • (α_ a b (c ⊗ d)).hom) =
      (((ω g₁ g₂ g₃ : kˣ) : k) • (α_ a b c).hom) ▷ d ≫
        (((ω g₁ (g₂ * g₃) g₄ : kˣ) : k) • (α_ a (b ⊗ c) d).hom) ≫
          a ◁ (((ω g₂ g₃ g₄ : kˣ) : k) • (α_ b c d).hom)
    simp only [hl, hr, Linear.comp_smul, Linear.smul_comp, smul_smul, MonoidalCategory.pentagon]
    have h := congrArg Units.val (hω g₁ g₂ g₃ g₄)
    push_cast at h
    congr 1
    linear_combination h
  unit := 𝟙 (FinBimodCat.regular (FinTensorCat.vect k))
  isEquivalence_unit := inferInstanceAs (𝟭 (FinTensorCat.vect k).carrier).IsEquivalence
  unitIso (a : (FinTensorCat.vect k).carrier) (b : (FinTensorCat.vect k).carrier) :=
    Iso.refl (a ⊗ b)
  isInducedIso_unitIso := (FinBimodCat.Composite.leftUnit
    (FinBimodCat.regular (FinTensorCat.vect k))).isInducedIso_refl

section Dimension

variable (k) in
/-- The vector space of dimension `n`. -/
def vectPow (n : ℕ) : (FinTensorCat.vect k).carrier :=
  FGModuleCat.of k (ULift.{w} (Fin n) → k)

/-- The dimension of an object of the category of finite-dimensional vector spaces. -/
def vectDim (V : (FinTensorCat.vect k).carrier) : ℕ :=
  finrank k (show FGModuleCat.{w} k from V)

@[simp]
theorem vectDim_vectPow (n : ℕ) : vectDim (vectPow k n) = n :=
  (finrank_fintype_fun_eq_card k).trans (by simp)

/-- The dimension of a tensor product. -/
theorem vectDim_tensor (V W : (FinTensorCat.vect k).carrier) :
    vectDim (V ⊗ W : (FinTensorCat.vect k).carrier) = vectDim V * vectDim W :=
  finrank_tensorProduct (R := k)

/-- Vector spaces of the same dimension are isomorphic. -/
theorem nonempty_iso_iff_vectDim (V W : (FinTensorCat.vect k).carrier) :
    Nonempty (V ≅ W) ↔ vectDim V = vectDim W :=
  ⟨fun ⟨e⟩ => (FGModuleCat.isoToLinearEquiv e).finrank_eq, fun h => by
    let V' : FGModuleCat.{w} k := V
    let W' : FGModuleCat.{w} k := W
    exact ⟨(LinearEquiv.ofFinrankEq V' W' h).toFGModuleCatIso⟩⟩

/-- The dimension of a direct sum. -/
theorem vectDim_biproduct {J : Type} [Fintype J] (V : J → (FinTensorCat.vect k).carrier)
    [HasBiproduct V] : vectDim (⨁ V) = ∑ j, vectDim (V j) := by
  let W (j : J) : FGModuleCat.{w} k := V j
  have : HasBiproduct W := ‹HasBiproduct V›
  let T := forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)
  have : T.Additive := inferInstance
  have (j : J) : Module.Finite k (T.obj (W j)) := (W j).property
  exact (LinearEquiv.finrank_eq ((T.mapBiproduct W) ≪≫
    ModuleCat.biproductIsoPi fun j => T.obj (W j)).toLinearEquiv).trans (finrank_pi_fintype k)

end Dimension

end Published2.TwoGroupHom

end
