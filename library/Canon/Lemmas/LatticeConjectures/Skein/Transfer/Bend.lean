import Canon.Lemmas.LatticeConjectures.Skein.Model.CouponBend
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Kernel

/-!
# Bent vertices read in junctions

Bending commutes with morphisms on the legs, a morphism on a bent leg becoming its transpose. So
a bent family at a vertex, read in junctions of the bundles on the three edges, is the combination
of the coupons of the vertex by the kernel of the family.

## Main results

* `LatticeConjectures.Skein.splitBend_comp`, `LatticeConjectures.Skein.fusionBend_comp`:
  naturality of bending.
* `LatticeConjectures.Skein.Splittings.splitBend_kernel`,
  `LatticeConjectures.Skein.Splittings.fusionBend_kernel`: the coefficients of the coupons.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] in
/-- Bending on the right carries morphisms on the legs along, the one on the bent leg
transposed. -/
theorem splitBend_comp {A A' P P' Q Q' : C} (g : A' ⟶ A) (f : A ⟶ P ⊗ Q) (p : P ⟶ P')
    (q : Q ⟶ Q') :
    splitBend (g ≫ f ≫ (p ⊗ₘ q)) = splitBend f ≫ (p ⊗ₘ (q ⊗ₘ gᘁ)) := by
  rw [splitBend, splitBend, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    ← MonoidalCategory.tensorHom_id (p ⊗ₘ q), Category.assoc, Category.assoc, associator_naturality,
    show p ⊗ₘ q ⊗ₘ gᘁ = (P ◁ Q ◁ gᘁ) ≫ (p ⊗ₘ q ⊗ₘ 𝟙 (A'ᘁ)) by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.id_comp, Category.comp_id],
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← coevaluation_comp_rightAdjointMate_assoc g]

/-- The cup of the other side carries a morphism on its right leg to the transpose on its left
leg. -/
theorem leftCup_naturality {A A' : C} (g : A' ⟶ A) :
    leftCup θ A' ≫ A'ᘁ ◁ g = leftCup θ A ≫ gᘁ ▷ A := by
  have hθ : θ.inv.app A' ≫ g = g ≫ θ.inv.app A := (θ.inv.naturality g).symm
  rw [leftCup, leftCup, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hθ, MonoidalCategory.whiskerLeft_comp]
  erw [← BraidedCategory.braiding_inv_naturality_left_assoc, whisker_exchange]
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
    ← reassoc_of% coevaluation_comp_rightAdjointMate g]

/-- Bending on the left carries morphisms on the legs along, those on the bent legs
transposed. -/
theorem fusionBend_comp {A A' P P' X X' : C} (g : A' ⟶ A) (h : P' ⟶ P) (f : A ⊗ P ⟶ X)
    (k : X ⟶ X') :
    fusionBend θ ((g ⊗ₘ h) ≫ f ≫ k) = fusionBend θ f ≫ (hᘁ ⊗ₘ (gᘁ ⊗ₘ k)) := by
  have inner : ∀ {W : C} (φ : A ⊗ P' ⟶ W),
      (λ_ P').inv ≫ leftCup θ A' ▷ P' ≫ (α_ _ _ _).hom ≫ A'ᘁ ◁ (g ▷ P' ≫ φ) =
        ((λ_ P').inv ≫ leftCup θ A ▷ P' ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ φ) ≫ gᘁ ▷ W := fun φ => by
    rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, leftCup_naturality, comp_whiskerRight_assoc,
      associator_naturality_left_assoc, ← whisker_exchange]
    simp only [Category.assoc]
  have outer : ∀ {W : C} (φ : A ⊗ P ⟶ W),
      (λ_ P').inv ≫ leftCup θ A ▷ P' ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ (A ◁ h ≫ φ) =
        h ≫ (λ_ P).inv ≫ leftCup θ A ▷ P ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ φ := fun φ => by
    rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  have hk : h ≫ ((λ_ P).inv ≫ leftCup θ A ▷ P ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ (f ≫ k)) ≫ gᘁ ▷ X' =
      h ≫ ((λ_ P).inv ≫ leftCup θ A ▷ P ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ f) ≫ (gᘁ ⊗ₘ k) := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def']
  rw [fusionBend, fusionBend, tensorHom_def' g h, Category.assoc]
  rw [show A' ◁ h ≫ g ▷ P ≫ f ≫ k = g ▷ P' ≫ A ◁ h ≫ f ≫ k by
    rw [whisker_exchange_assoc], inner, outer, Category.assoc h, hk]
  rw [MonoidalCategory.whiskerLeft_comp (P'ᘁ) h, ← Category.assoc (leftCup θ P'),
    leftCup_naturality, Category.assoc, ← whisker_exchange, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def']

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  {B : T.Braiding} {S : M → C}

namespace Splittings

variable (σ : Splittings B θ S) {Zr Z₁ Z₂ : T.Obj} {a b c a' b' u : M} (ψ : T.V a b c)
  (jr : (Zr ⊗ simpleObj T c).carrier u) (j₁ : (Z₁ ⊗ simpleObj T a).carrier a')
  (j₂ : (Z₂ ⊗ simpleObj T b).carrier b')

/-- A bent family at a splitting vertex read in junctions is the combination of the coupons by
its kernel. -/
theorem splitBend_kernel (ν : SplitFamily Zr Z₁ Z₂) :
    splitBend (realMap S (Zr ◁ splitting ψ ≫ ν.app (simpleObj T a) (simpleObj T b)) ≫
        σ.realSplit (Z₁ ⊗ simpleObj T a) (Z₂ ⊗ simpleObj T b)) ≫
      (realProj S j₁ ⊗ₘ (realProj S j₂ ⊗ₘ (realIncl S jr)ᘁ)) =
      ∑ i : T.V a' b' u, ν.kernel a b c ψ u jr (pairCopy j₁ j₂ i) • σ.splitCoupon a' b' u i := by
  rw [← splitBend_comp]
  simp only [Category.assoc, σ.realMap_kernel_split ν ψ jr j₁ j₂, σ.splitCoupon_apply]
  exact (map_sum (splitBendEquiv (S u) (S a') (S b')) _ _).trans
    (Finset.sum_congr rfl fun i _ => map_smul (splitBendEquiv (S u) (S a') (S b')) _ _)

/-- A bent family at a fusion vertex with its weight, read in junctions, is the combination of
the coupons by its kernel and the ratio of the weights. -/
theorem fusionBend_kernel (ν : FuseFamily Zr Z₁ Z₂) :
    fusionBend θ (fusionWeight T a b c •
        (σ.realFuse (Z₁ ⊗ simpleObj T a) (Z₂ ⊗ simpleObj T b) ≫
          realMap S (ν.app (simpleObj T a) (simpleObj T b) ≫ Zr ◁ adjointHom (splitting ψ)))) ≫
      ((realIncl S j₂)ᘁ ⊗ₘ ((realIncl S j₁)ᘁ ⊗ₘ realProj S jr)) =
      ∑ i : T.V a' b' u, (fusionWeight T a b c / fusionWeight T a' b' u *
        ν.kernel a b c ψ u jr (pairCopy j₁ j₂ i)) • σ.fusionCoupon a' b' u i := by
  rw [← fusionBend_comp]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc,
    σ.realMap_kernel_fuse ν ψ jr j₁ j₂, σ.fusionCoupon_apply, Finset.smul_sum, smul_smul]
  refine (map_sum (fusionBendEquiv θ (S a') (S b') (S u)) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  change _ • fusionBend θ (σ.fuse i) = _ • fusionBend θ (fusionWeight T a' b' u • σ.fuse i)
  rw [show fusionBend θ (fusionWeight T a' b' u • σ.fuse i) =
      fusionWeight T a' b' u • fusionBend θ (σ.fuse i) from
    map_smul (fusionBendEquiv θ (S a') (S b') (S u)) _ _, smul_smul]
  congr 1
  have := fusionWeight_ne_zero T a' b' u
  field_simp

end Splittings

end LatticeConjectures.Skein
