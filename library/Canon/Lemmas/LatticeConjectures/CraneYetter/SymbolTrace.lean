import Canon.Lemmas.CraneYetter.NetworkLinear
import Canon.Lemmas.LatticeConjectures.CraneYetter.CouponRealisation

/-!
# The symbol of a 4-simplex in the split basis

In the split basis the closed network of a 4-simplex is a quantum trace in the category of the
fusion theory, over the dimensions of the middles of the dual coupons.

## Main results

* `LatticeConjectures.Skein.Splittings.endScalar_network_couponBasis`,
  `LatticeConjectures.Skein.Splittings.endScalar_networkMirror_couponBasis`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory TensorCat
open CraneYetter.IsInvariantValue (dualVector)
open CraneYetter.fifteenJ (network networkMirror)

namespace LatticeConjectures.Skein.Splittings

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A coupon of the theory in the split form. -/
noncomputable abbrev theoryCoupon {a b c d : M} (i : Σ e, T.V a b e × T.V c d e) :
    simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T c ⊗ simpleObj T d :=
  adjointHom (splitting i.2.1) ≫ splitting i.2.2

/-- The reversed coupon of the theory. -/
noncomputable abbrev theoryCouponDual {a b c d : M} (i : Σ e, T.V a b e × T.V c d e) :
    simpleObj T c ⊗ simpleObj T d ⟶ simpleObj T a ⊗ simpleObj T b :=
  theoryCoupon ⟨i.1, i.2.2, i.2.1⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (σ : Splittings B θ S)
  (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
  (hend : ∀ (X : C) [Simple X], Module.finrank ℂ (X ⟶ X) = 1)
  {f₀₁₂ f₀₂₃ f₀₃₄ f₀₁₃ f₁₂₃ f₀₁₄ f₁₃₄ f₁₂₄ f₂₃₄ f₀₂₄ : M}

omit [RightRigidCategory C] in
/-- The vector of the split basis is the conjugate of the realised coupon. -/
theorem couponVector_eq_imageCoupon [HasFiniteBiproducts C] (ν : Vacuum σ) {a b c d : M}
    (i : Σ e, T.V a b e × T.V c d e) :
    letI := B.braidedCategory
    letI := ν.realBraided
    σ.couponVector a b c d i = (realSimpleIso T S a ⊗ᵢ realSimpleIso T S b).inv ≫
      imageCoupon (realFunctor T S) (theoryCoupon i) ≫
        (realSimpleIso T S c ⊗ᵢ realSimpleIso T S d).hom := by
  exact (Iso.eq_inv_comp _).2
    ((Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans (ν.imageCoupon_splitting i).symm))

include hC hS hend

/-- **The symbol of a positive 4-simplex in the split basis is a quantum trace.** -/
theorem endScalar_network_couponBasis
    (i₄ : Σ e, T.V f₀₁₂ f₀₂₃ e × T.V f₀₁₃ f₁₂₃ e) (i₂ : Σ e, T.V f₀₁₃ f₀₃₄ e × T.V f₀₁₄ f₁₃₄ e)
    (i₀ : Σ e, T.V f₁₂₃ f₁₃₄ e × T.V f₁₂₄ f₂₃₄ e) (i₃ : Σ e, T.V f₀₁₂ f₀₂₄ e × T.V f₀₁₄ f₁₂₄ e)
    (i₁ : Σ e, T.V f₀₂₃ f₀₃₄ e × T.V f₀₂₄ f₂₃₄ e) :
    letI := B.braidedCategory
    endScalar ℂ (network θ (σ.couponBasis _ _ _ _ i₄) (σ.couponBasis _ _ _ _ i₂)
        (σ.couponBasis _ _ _ _ i₀) ((dualVector ℂ θ (σ.couponBasis _ _ _ _) i₃)ᘁ)
        ((dualVector ℂ θ (σ.couponBasis _ _ _ _) i₁)ᘁ)) =
      (T.qdim i₃.1 : ℂ)⁻¹ * (T.qdim i₁.1 : ℂ)⁻¹ *
        Modular.qtrace (networkComposite (theoryCoupon i₄) (theoryCoupon i₂) (theoryCoupon i₀)
          (theoryCouponDual i₃) (theoryCouponDual i₁)) := by
  have := hC.1
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) :=
    IsTensor.unit_end (k := ℂ) (C := C)
  have := hasFiniteBiproducts_of_isPremodular hC
  obtain ⟨ν⟩ := σ.exists_vacuum (Coordinates.nonempty_vacuum_iso hS)
  let _ := B.braidedCategory
  let _ := ν.realBraided
  rw [σ.couponBasis_apply, σ.couponBasis_apply, σ.couponBasis_apply, ← couponVector,
    ← couponVector, ← couponVector, σ.dualVector_couponBasis hC hS hend,
    σ.dualVector_couponBasis hC hS hend,
    (CraneYetter.fifteenJ.isLinearMap_network₃ hu θ _ _ _ _).map_smul,
    (CraneYetter.fifteenJ.isLinearMap_network₁ hu θ _ _ _ _).map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  simp only [σ.couponVector_eq_imageCoupon ν]
  exact (congrArg (endScalar ℂ)
    ((CraneYetter.fifteenJ.network_conj θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (network_imageCoupon (realFunctor T S) θ _ _ _ _ _))).trans
        (endScalar_ribbonTrace_realMap hC hS _)

/-- **The symbol of a negative 4-simplex in the split basis is a quantum trace.** -/
theorem endScalar_networkMirror_couponBasis
    (i₁ : Σ e, T.V f₀₂₃ f₀₃₄ e × T.V f₀₂₄ f₂₃₄ e) (i₃ : Σ e, T.V f₀₁₂ f₀₂₄ e × T.V f₀₁₄ f₁₂₄ e)
    (i₀ : Σ e, T.V f₁₂₃ f₁₃₄ e × T.V f₁₂₄ f₂₃₄ e) (i₂ : Σ e, T.V f₀₁₃ f₀₃₄ e × T.V f₀₁₄ f₁₃₄ e)
    (i₄ : Σ e, T.V f₀₁₂ f₀₂₃ e × T.V f₀₁₃ f₁₂₃ e) :
    letI := B.braidedCategory
    endScalar ℂ (networkMirror θ (σ.couponBasis _ _ _ _ i₁) (σ.couponBasis _ _ _ _ i₃)
        ((dualVector ℂ θ (σ.couponBasis _ _ _ _) i₀)ᘁ)
        ((dualVector ℂ θ (σ.couponBasis _ _ _ _) i₂)ᘁ)
        ((dualVector ℂ θ (σ.couponBasis _ _ _ _) i₄)ᘁ)) =
      (T.qdim i₀.1 : ℂ)⁻¹ * (T.qdim i₂.1 : ℂ)⁻¹ * (T.qdim i₄.1 : ℂ)⁻¹ *
        Modular.qtrace (networkMirrorComposite (theoryCoupon i₁) (theoryCoupon i₃)
          (theoryCouponDual i₀) (theoryCouponDual i₂) (theoryCouponDual i₄)) := by
  have := hC.1
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) :=
    IsTensor.unit_end (k := ℂ) (C := C)
  have := hasFiniteBiproducts_of_isPremodular hC
  obtain ⟨ν⟩ := σ.exists_vacuum (Coordinates.nonempty_vacuum_iso hS)
  let _ := B.braidedCategory
  let _ := ν.realBraided
  rw [σ.couponBasis_apply, σ.couponBasis_apply, ← couponVector,
    ← couponVector, σ.dualVector_couponBasis hC hS hend, σ.dualVector_couponBasis hC hS hend,
    σ.dualVector_couponBasis hC hS hend,
    (CraneYetter.fifteenJ.isLinearMap_networkMirror₀ hu hC.2 _ _ _ _).map_smul,
    (CraneYetter.fifteenJ.isLinearMap_networkMirror₂ hu hC.2 _ _ _ _).map_smul,
    (CraneYetter.fifteenJ.isLinearMap_networkMirror₄ hu hC.2 _ _ _ _).map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  simp only [σ.couponVector_eq_imageCoupon ν]
  exact (congrArg (endScalar ℂ)
    ((CraneYetter.fifteenJ.networkMirror_conj θ hC.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (networkMirror_imageCoupon (realFunctor T S) θ hC.2 _ _ _ _ _))).trans
        (endScalar_ribbonTrace_realMap hC hS _)

end LatticeConjectures.Skein.Splittings
