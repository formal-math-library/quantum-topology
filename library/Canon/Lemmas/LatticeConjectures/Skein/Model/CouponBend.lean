/-
Coupons without inputs from splittings and fusions of three labels.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Slide
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Coupons without inputs

A vertex of a state is drawn by a coupon all whose legs leave its top. The input of a splitting
is bent up on the right by the chosen coevaluation, and the inputs of a fusion are bent up on the
left by the cups of the other side. Turning the legs round cyclically takes the first one to the
last place along the braiding and a twist. All three operations are linear and bijective, so
splittings and weighted fusions give bases of the coupons.

## Main definitions

* `LatticeConjectures.Skein.rotateLegs`: the legs turned round by one place.
* `LatticeConjectures.Skein.leftCup`: the cup of the other side.
* `LatticeConjectures.Skein.Splittings.splitCoupon`,
  `LatticeConjectures.Skein.Splittings.fusionCoupon`: the bases of coupons.

## Main results

* `LatticeConjectures.Skein.Splittings.exists_smul_id`: endomorphisms of a label are scalars.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

omit [RightRigidCategory C] in
/-- Three legs turned round: the first passes behind the others and gets the opposite full
twist. -/
def rotateLegs (X Y Z : C) : X ⊗ (Y ⊗ Z) ≅ Y ⊗ (Z ⊗ X) :=
  (β_ (Y ⊗ Z) X).symm ≪≫ α_ Y Z X ≪≫ whiskerLeftIso Y (whiskerLeftIso Z (θ.app X).symm)

/-- The cup with the dual on the left: the cup, the opposite crossing and the opposite twist. -/
def leftCup (X : C) : 𝟙_ C ⟶ Xᘁ ⊗ X :=
  η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ θ.inv.app X

/-- The input of a morphism bent up on the right. -/
def splitBend {A B X : C} (f : A ⟶ B ⊗ X) : 𝟙_ C ⟶ B ⊗ (X ⊗ Aᘁ) :=
  η_ A Aᘁ ≫ f ▷ Aᘁ ≫ (α_ B X Aᘁ).hom

/-- The inputs of a morphism bent up on the left. -/
def fusionBend {A B X : C} (f : A ⊗ B ⟶ X) : 𝟙_ C ⟶ Bᘁ ⊗ (Aᘁ ⊗ X) :=
  leftCup θ B ≫ Bᘁ ◁ ((λ_ B).inv ≫ leftCup θ A ▷ B ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ f)

omit [BraidedCategory C] in
/-- Bending the input up on the right is bijective. -/
theorem bijective_splitBend (A B X : C) :
    Function.Bijective (splitBend : (A ⟶ B ⊗ X) → (𝟙_ C ⟶ B ⊗ (X ⊗ Aᘁ))) := by
  convert ((Iso.homCongr (λ_ A).symm (Iso.refl (B ⊗ X))).trans
    ((tensorRightHomEquiv (𝟙_ C) A Aᘁ (B ⊗ X)).trans
      (Iso.homCongr (Iso.refl (𝟙_ C)) (α_ B X Aᘁ)))).bijective using 1
  funext f
  simp [splitBend, tensorRightHomEquiv, Iso.homCongr, ← unitors_inv_equal]

/-- Bending one input up on the left is bijective. -/
theorem bijective_leftBend (A Z W : C) : Function.Bijective fun f : A ⊗ Z ⟶ W =>
    (λ_ Z).inv ≫ leftCup θ A ▷ Z ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ f := by
  let p : ExactPairing Aᘁ A := BraidedCategory.exactPairing_swap A Aᘁ
  have hc : @ExactPairing.coevaluation C _ _ Aᘁ A p = η_ A Aᘁ ≫ (β_ Aᘁ A).inv := rfl
  refine Eq.subst (motive := Function.Bijective) ?_
    ((Iso.homCongr (whiskerRightIso (θ.app A) Z) (Iso.refl W)).trans
      (tensorLeftHomEquiv Z Aᘁ A W)).bijective
  funext f
  simp [leftCup, tensorLeftHomEquiv, Iso.homCongr, hc]

/-- Bending both inputs up on the left is bijective. -/
theorem bijective_fusionBend (A B X : C) :
    Function.Bijective (fusionBend θ : (A ⊗ B ⟶ X) → (𝟙_ C ⟶ Bᘁ ⊗ (Aᘁ ⊗ X))) := by
  have h : Function.Bijective fun g : B ⟶ Aᘁ ⊗ X => leftCup θ B ≫ Bᘁ ◁ g := by
    convert (bijective_leftBend θ B (𝟙_ C) (Aᘁ ⊗ X)).comp
      (Iso.homCongr (ρ_ B).symm (Iso.refl (Aᘁ ⊗ X))).bijective using 1
    funext g
    simp [Iso.homCongr, leftCup, unitors_inv_equal]
  exact h.comp (bijective_leftBend θ A B X)

section Linear

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Bending the input up on the right as a linear equivalence. -/
def splitBendEquiv (A B X : C) : (A ⟶ B ⊗ X) ≃ₗ[ℂ] (𝟙_ C ⟶ B ⊗ (X ⊗ Aᘁ)) :=
  LinearEquiv.ofBijective
    { toFun := splitBend
      map_add' := fun f g => by simp [splitBend]
      map_smul' := fun c f => by simp [splitBend] }
    (bijective_splitBend A B X)

/-- Bending the inputs up on the left as a linear equivalence. -/
def fusionBendEquiv (A B X : C) : (A ⊗ B ⟶ X) ≃ₗ[ℂ] (𝟙_ C ⟶ Bᘁ ⊗ (Aᘁ ⊗ X)) :=
  LinearEquiv.ofBijective
    { toFun := fusionBend θ
      map_add' := fun f g => by simp [fusionBend]
      map_smul' := fun c f => by simp [fusionBend] }
    (bijective_fusionBend θ A B X)

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {θ} {S : M → C}

namespace Splittings

variable (σ : Splittings B θ S)

include σ in
omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An endomorphism of a label is a scalar. -/
theorem exists_smul_id {c : M} (g : S c ⟶ S c) : ∃ l : ℂ, g = l • 𝟙 (S c) := by
  refine ⟨(σ.split c T.one c).repr (g ≫ σ.split c T.one c (T.unitL c)) (T.unitL c), ?_⟩
  have h : g ≫ σ.split c T.one c (T.unitL c) =
      (σ.split c T.one c).repr (g ≫ σ.split c T.one c (T.unitL c)) (T.unitL c) •
        σ.split c T.one c (T.unitL c) := by
    conv_lhs => rw [← (σ.split c T.one c).sum_repr (g ≫ σ.split c T.one c (T.unitL c))]
    exact Fintype.sum_eq_single _ fun x hx => absurd (T.unitL_unique c x) hx
  have h' := congrArg (· ≫ σ.fuse (T.unitL c)) h
  simpa [σ.split_fuse] using h'

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusions are linearly independent. -/
theorem linearIndependent_fuse (a b c : M) :
    LinearIndependent ℂ fun ψ : T.V a b c => σ.fuse ψ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ψ
  have h := congrArg (σ.split a b c ψ ≫ ·) hg
  simp only [Preadditive.comp_sum, Linear.comp_smul, σ.split_fuse, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Limits.comp_zero] at h
  by_contra hne
  refine (σ.split a b c).ne_zero ψ ?_
  rw [← Category.id_comp (σ.split a b c ψ),
    (smul_eq_zero.1 h).resolve_left hne, Limits.zero_comp]

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusions span. -/
theorem span_fuse (a b c : M) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun ψ : T.V a b c => σ.fuse ψ) := by
  rintro f -
  rw [← Category.id_comp f, ← σ.sum_fuse_split a b]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Submodule.sum_mem _ fun c' _ => Submodule.sum_mem _ fun ψ _ => ?_
  by_cases hc : c' = c
  · subst hc
    obtain ⟨l, hl⟩ := σ.exists_smul_id (σ.split a b c' ψ ≫ f)
    rw [hl, Linear.comp_smul, Category.comp_id]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ, rfl⟩)
  · rw [σ.hom_eq_zero hc (σ.split a b c' ψ ≫ f), Limits.comp_zero]
    exact zero_mem _

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Category.{v} C] in
/-- The weight of a fusion vertex is not zero. -/
theorem fusionWeight_ne_zero (T : FusionTheory M) (a b c : M) : fusionWeight T a b c ≠ 0 := by
  simp only [fusionWeight, Modular.fusionVertexWeight, ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.2 (div_pos (mul_pos (T.qdim_pos a) (T.qdim_pos b)) (T.qdim_pos c))).ne'

/-- The coupons of a splitting vertex, with the legs of the two outputs first. -/
def splitCoupon (a b c : M) :
    Module.Basis (T.V a b c) ℂ (𝟙_ C ⟶ S a ⊗ (S b ⊗ (S c)ᘁ)) :=
  (σ.split a b c).map (splitBendEquiv (S c) (S a) (S b))

/-- The coupons of a fusion vertex with its weight, with the legs of the inputs first. -/
def fusionCoupon (a b c : M) :
    Module.Basis (T.V a b c) ℂ (𝟙_ C ⟶ (S b)ᘁ ⊗ ((S a)ᘁ ⊗ S c)) :=
  (((Module.Basis.mk (σ.linearIndependent_fuse a b c) (σ.span_fuse a b c)).map
    (LinearEquiv.smulOfUnit (Units.mk0 _ (fusionWeight_ne_zero T a b c)))).map
      (fusionBendEquiv θ (S a) (S b) (S c)))

/-- The value of a coupon of a splitting vertex. -/
theorem splitCoupon_apply (a b c : M) (ψ : T.V a b c) :
    σ.splitCoupon a b c ψ = splitBend (σ.split a b c ψ) :=
  rfl

/-- The value of a coupon of a fusion vertex. -/
theorem fusionCoupon_apply (a b c : M) (ψ : T.V a b c) :
    σ.fusionCoupon a b c ψ = fusionBend θ (fusionWeight T a b c • σ.fuse ψ) := by
  simp [fusionCoupon, fusionBendEquiv, fusionBend, LinearEquiv.smulOfUnit, Units.smul_def]

end Splittings

end Linear

end LatticeConjectures.Skein
