import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.CraneYetter.NetworkNatural
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.OpenVertex
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The network of a 4-simplex under a braided functor

A braided functor carries the composite behind the closed network of a 4-simplex to the composite
of the images of the coupons, up to the regrouping of the three strands.

## Main definitions

* `LatticeConjectures.imageCoupon`: the image of a coupon between pairs of strands.
* `LatticeConjectures.networkComposite`, `LatticeConjectures.networkMirrorComposite`: the
  composites of five coupons whose traces are the two networks.

## Main results

* `LatticeConjectures.network_imageCoupon`, `LatticeConjectures.networkMirror_imageCoupon`.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal
open CraneYetter.fifteenJ (network networkMirror)

namespace LatticeConjectures

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [BraidedCategory C]
  (F : D ⥤ C) [F.Braided]

/-- The image of a coupon between two pairs of strands. -/
def imageCoupon {a b c d : D} (u : a ⊗ b ⟶ c ⊗ d) : F.obj a ⊗ F.obj b ⟶ F.obj c ⊗ F.obj d :=
  μ F a b ≫ F.map u ≫ δ F c d

variable {x₀₃₄ x₀₂₃ x₀₁₂ x₀₁₃ x₁₂₃ x₀₁₄ x₁₃₄ x₁₂₄ x₂₃₄ x₀₂₄ : D}

/-- The composite behind the network of a positive four-simplex. -/
def networkComposite (u₄ : x₀₁₂ ⊗ x₀₂₃ ⟶ x₀₁₃ ⊗ x₁₂₃)
    (u₂ : x₀₁₃ ⊗ x₀₃₄ ⟶ x₀₁₄ ⊗ x₁₃₄) (u₀ : x₁₂₃ ⊗ x₁₃₄ ⟶ x₁₂₄ ⊗ x₂₃₄)
    (g₃ : x₀₁₄ ⊗ x₁₂₄ ⟶ x₀₁₂ ⊗ x₀₂₄) (g₁ : x₀₂₄ ⊗ x₂₃₄ ⟶ x₀₂₃ ⊗ x₀₃₄) :
    x₀₁₂ ⊗ x₀₂₃ ⊗ x₀₃₄ ⟶ x₀₁₂ ⊗ x₀₂₃ ⊗ x₀₃₄ :=
  (α_ x₀₁₂ x₀₂₃ x₀₃₄).inv ≫ u₄ ▷ x₀₃₄ ≫ (α_ x₀₁₃ x₁₂₃ x₀₃₄).hom ≫
    x₀₁₃ ◁ (β_ x₁₂₃ x₀₃₄).hom ≫ (α_ x₀₁₃ x₀₃₄ x₁₂₃).inv ≫ u₂ ▷ x₁₂₃ ≫
    (α_ x₀₁₄ x₁₃₄ x₁₂₃).hom ≫ x₀₁₄ ◁ (β_ x₁₂₃ x₁₃₄).inv ≫ x₀₁₄ ◁ u₀ ≫
    (α_ x₀₁₄ x₁₂₄ x₂₃₄).inv ≫ g₃ ▷ x₂₃₄ ≫ (α_ x₀₁₂ x₀₂₄ x₂₃₄).hom ≫ x₀₁₂ ◁ g₁

/-- The composite behind the network of a negative four-simplex. -/
def networkMirrorComposite (u₁ : x₀₂₃ ⊗ x₀₃₄ ⟶ x₀₂₄ ⊗ x₂₃₄)
    (u₃ : x₀₁₂ ⊗ x₀₂₄ ⟶ x₀₁₄ ⊗ x₁₂₄) (g₀ : x₁₂₄ ⊗ x₂₃₄ ⟶ x₁₂₃ ⊗ x₁₃₄)
    (g₂ : x₀₁₄ ⊗ x₁₃₄ ⟶ x₀₁₃ ⊗ x₀₃₄) (g₄ : x₀₁₃ ⊗ x₁₂₃ ⟶ x₀₁₂ ⊗ x₀₂₃) :
    x₀₁₂ ⊗ x₀₂₃ ⊗ x₀₃₄ ⟶ x₀₁₂ ⊗ x₀₂₃ ⊗ x₀₃₄ :=
  x₀₁₂ ◁ u₁ ≫ (α_ x₀₁₂ x₀₂₄ x₂₃₄).inv ≫ u₃ ▷ x₂₃₄ ≫ (α_ x₀₁₄ x₁₂₄ x₂₃₄).hom ≫
    x₀₁₄ ◁ g₀ ≫ x₀₁₄ ◁ (β_ x₁₂₃ x₁₃₄).hom ≫ (α_ x₀₁₄ x₁₃₄ x₁₂₃).inv ≫
    g₂ ▷ x₁₂₃ ≫ (α_ x₀₁₃ x₀₃₄ x₁₂₃).hom ≫ x₀₁₃ ◁ (β_ x₁₂₃ x₀₃₄).inv ≫
    (α_ x₀₁₃ x₁₂₃ x₀₃₄).inv ≫ g₄ ▷ x₀₃₄ ≫ (α_ x₀₁₂ x₀₂₃ x₀₃₄).hom

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **The network of the images of five coupons is the trace of the image of their composite.** -/
theorem network_imageCoupon (u₄ : x₀₁₂ ⊗ x₀₂₃ ⟶ x₀₁₃ ⊗ x₁₂₃)
    (u₂ : x₀₁₃ ⊗ x₀₃₄ ⟶ x₀₁₄ ⊗ x₁₃₄) (u₀ : x₁₂₃ ⊗ x₁₃₄ ⟶ x₁₂₄ ⊗ x₂₃₄)
    (g₃ : x₀₁₄ ⊗ x₁₂₄ ⟶ x₀₁₂ ⊗ x₀₂₄) (g₁ : x₀₂₄ ⊗ x₂₃₄ ⟶ x₀₂₃ ⊗ x₀₃₄) :
    network θ (imageCoupon F u₄) (imageCoupon F u₂) (imageCoupon F u₀) ((imageCoupon F g₃)ᘁ)
        ((imageCoupon F g₁)ᘁ) =
      ribbonTrace θ (F.map (networkComposite u₄ u₂ u₀ g₃ g₁)) := by
  let e : F.obj (x₀₁₂ ⊗ x₀₂₃ ⊗ x₀₃₄) ≅ F.obj x₀₁₂ ⊗ F.obj x₀₂₃ ⊗ F.obj x₀₃₄ :=
    (Functor.Monoidal.μIso F _ _).symm ≪≫
      whiskerLeftIso _ (Functor.Monoidal.μIso F _ _).symm
  refine Eq.trans ?_ (ribbonTrace_conj θ e _)
  simp only [network, networkComposite, imageCoupon, leftAdjointMate_rightAdjointMate]
  congr 1
  simp only [e, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Functor.map_comp, Functor.map_braiding, Skein.map_braiding_inv,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]

/-- **The mirror network of the images of five coupons is the trace of the image of their
composite.** -/
theorem networkMirror_imageCoupon (hθ : IsRibbon θ) (u₁ : x₀₂₃ ⊗ x₀₃₄ ⟶ x₀₂₄ ⊗ x₂₃₄)
    (u₃ : x₀₁₂ ⊗ x₀₂₄ ⟶ x₀₁₄ ⊗ x₁₂₄) (g₀ : x₁₂₄ ⊗ x₂₃₄ ⟶ x₁₂₃ ⊗ x₁₃₄)
    (g₂ : x₀₁₄ ⊗ x₁₃₄ ⟶ x₀₁₃ ⊗ x₀₃₄) (g₄ : x₀₁₃ ⊗ x₁₂₃ ⟶ x₀₁₂ ⊗ x₀₂₃) :
    networkMirror θ (imageCoupon F u₁) (imageCoupon F u₃) ((imageCoupon F g₀)ᘁ)
        ((imageCoupon F g₂)ᘁ) ((imageCoupon F g₄)ᘁ) =
      ribbonTrace θ (F.map (networkMirrorComposite u₁ u₃ g₀ g₂ g₄)) := by
  let e : F.obj (x₀₁₂ ⊗ x₀₂₃ ⊗ x₀₃₄) ≅ F.obj x₀₁₂ ⊗ F.obj x₀₂₃ ⊗ F.obj x₀₃₄ :=
    (Functor.Monoidal.μIso F _ _).symm ≪≫
      whiskerLeftIso _ (Functor.Monoidal.μIso F _ _).symm
  rw [CraneYetter.networkMirror_eq θ hθ]
  refine Eq.trans ?_ (ribbonTrace_conj θ e _)
  simp only [networkMirrorComposite, imageCoupon, leftAdjointMate_rightAdjointMate]
  congr 1
  simp only [e, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Functor.map_comp, Functor.map_braiding, Skein.map_braiding_inv,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ, Category.comp_id]

end LatticeConjectures
