/-
Matching 2-morphisms compare the images of two central homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedComposites
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedTensors
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedWhiskerings
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MonoidalComparison

/-!
# The comparison of matching 2-morphisms

Let two central homomorphisms have matched points. If every 2-morphism between images of one of them
matches exactly one of the other, then matching is a comparison of images. It respects tensor
products and linear combinations.

## Main definitions and results

* `FurtherProofs.EmergentFermions.MatchedPoints.comparison`: the comparison.
* `FurtherProofs.EmergentFermions.MatchedPoints.comparison_isMonoidal`: tensor products.
* `FurtherProofs.EmergentFermions.MatchedPoints.Matches.add_smul`: linear combinations.
-/

universe w₀ w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MZ : MonoidalBicategory Z} {MC : MonoidalBicategory M}
  {MD : MonoidalBicategory D}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br MC} {K' : CentralHomomorphism Br MD}

namespace MatchedPoints

variable (m : MatchedPoints K K')
  (h : ∀ {a b : Z} {f g : a ⟶ b} (φ : K.map f ⟶ K.map g), ∃! φ', m.Matches φ φ')
  (h' : ∀ {a b : Z} {f g : a ⟶ b} (φ' : K'.map f ⟶ K'.map g), ∃! φ, m.Matches φ φ')

/-- The comparison of images that carries each 2-morphism to the one that matches it. -/
def comparison : ImageComparison K.toPseudofunctor K'.toPseudofunctor where
  equiv _ _ :=
    { toFun := fun φ => (h φ).choose
      invFun := fun φ' => (h' φ').choose
      left_inv := fun φ => (h' _).unique (h' _).choose_spec.1 (h φ).choose_spec.1
      right_inv := fun φ' => (h _).unique (h _).choose_spec.1 (h' φ').choose_spec.1 }
  map₂ η := (h _).unique (h _).choose_spec.1 (.map₂ η)
  comp φ ψ := (h _).unique (h _).choose_spec.1 ((h φ).choose_spec.1.comp (h ψ).choose_spec.1)
  whiskerLeft x _ _ φ := (h _).unique (h _).choose_spec.1 ((h φ).choose_spec.1.whiskerLeft x)
  whiskerRight φ x := (h _).unique (h _).choose_spec.1 ((h φ).choose_spec.1.whiskerRight x)

theorem matches_comparison {a b : Z} {f g : a ⟶ b} (φ : K.map f ⟶ K.map g) :
    m.Matches φ ((m.comparison h h').equiv f g φ) := (h φ).choose_spec.1

theorem comparison_apply_eq {a b : Z} {f g : a ⟶ b} {φ : K.map f ⟶ K.map g}
    {φ' : K'.map f ⟶ K'.map g} (hφ : m.Matches φ φ') :
    (m.comparison h h').equiv f g φ = φ' := (h φ).unique (h φ).choose_spec.1 hφ

/-- Matching respects tensor products. -/
theorem comparison_isMonoidal : ImageComparison.IsMonoidal (H := K.toMonoidalHomomorphism)
    (K := K'.toMonoidalHomomorphism) (m.comparison h h') := by
  intro a b a' b' f g f' g' φ ψ ζ hζ
  obtain ⟨ζ', hζ'⟩ := exists_transported ((m.comparison h h').equiv f g φ)
    ((m.comparison h h').equiv f' g' ψ)
  rw [m.comparison_apply_eq h h'
    ((m.matches_comparison h h' φ).tensor (m.matches_comparison h h' ψ) hζ hζ')]
  exact hζ'

end MatchedPoints

section Linear

variable {k : Type w₀} [Field k] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- Commuting 2-morphisms of legs form a linear subspace. -/
theorem LegsComm.add_smul [LocallyLinear k M] {a b a' b' : M} {x : a ⟶ b} {x' : a' ⟶ b'}
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {r r' : u ⟶ u₂}
    {t t' : v ⟶ v₂} (h : LegsComm n m r t) (h' : LegsComm n m r' t') (c : k) :
    LegsComm n m (r + c • r') (t + c • t') := by
  unfold LegsComm at *
  rw [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
    Preadditive.add_comp, Linear.smul_comp, h, h', LocallyLinear.whiskerLeft_add (k := k),
    LocallyLinear.whiskerLeft_smul, Preadditive.comp_add, Linear.comp_smul]

/-- Presentations of linear combinations. -/
theorem Presents.add_smul (hC : MC.IsLinear k) (hK : K.toPseudofunctor.IsLinear k)
    {T : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {r : K.map T ⟶ K.map (𝟙 MZ.tensorUnit.unit)}
    {a b : Z} {f g : a ⟶ b} {θ θ' : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g}
    {φ φ' : K.map f ⟶ K.map g} (h : Presents K r θ φ) (h' : Presents K r θ' φ') (c : k) :
    Presents K r (θ + c • θ') (φ + c • φ') := by
  have := hC.toLocallyLinear
  obtain ⟨ζ, hζ, h⟩ := h
  obtain ⟨ζ', hζ', h'⟩ := h'
  obtain rfl := hζ'.unique hζ
  have := hK.additive (MZ.tensorObj MZ.tensorUnit.unit a) (MZ.tensorObj MZ.tensorUnit.unit b)
  have := hK.linear (MZ.tensorObj MZ.tensorUnit.unit a) (MZ.tensorObj MZ.tensorUnit.unit b)
  refine ⟨_, hζ', (congrArg₂ (LegsComm _ _) (hC.map₂_add_smul_right (𝟙 (K.map (𝟙 _))) φ φ' c)
    ?_).mpr (LegsComm.add_smul h h' c)⟩
  have e : K.map₂ (θ + c • θ') = K.map₂ θ + c • K.map₂ θ' :=
    ((K.mapFunctor _ _).map_add).trans (congrArg _ ((K.mapFunctor _ _).map_smul _ _))
  rw [e, Preadditive.add_comp, Linear.smul_comp]
  rfl

variable [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- Linear combinations of matching 2-morphisms match. -/
theorem MatchedPoints.Matches.add_smul (hC : MC.IsLinear k) (hK : K.toPseudofunctor.IsLinear k)
    (hD : MD.IsLinear k) (hK' : K'.toPseudofunctor.IsLinear k) {m : MatchedPoints K K'}
    {a b : Z} {f g : a ⟶ b} {φ ψ : K.map f ⟶ K.map g} {φ' ψ' : K'.map f ⟶ K'.map g}
    (h : m.Matches φ φ') (h' : m.Matches ψ ψ') (c : k) : m.Matches (φ + c • ψ) (φ' + c • ψ') :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.add_smul hC hK h₁' c, h₂.add_smul hD hK' h₂' c⟩

end Linear

end FurtherProofs.EmergentFermions

end
