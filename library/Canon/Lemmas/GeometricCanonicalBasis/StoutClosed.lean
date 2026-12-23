import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support
import Canon.Lemmas.GeometricCanonicalBasis.Stout

/-!
# Stout perverse sheaves on a closed subscheme

The direct image of a stout perverse sheaf from a closed subscheme is stout.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{u}} [NoetherianSpace X] {k : Type u} [Field k]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (i : Z ⟶ X) [IsClosedImmersion i]
  {K : AdicComplex ℓ Z}
include f

namespace AdicComplex

/-- The direct image of a perverse sheaf from a closed subscheme is perverse. -/
theorem IsPerverse.pushforward (hK : K.IsPerverse) : ((pushforward ℓ i).obj K).IsPerverse where
  isConstructible := isConstructible_pushforward_of_isClosedImmersion i hK.isConstructible
  supportLE := supportLE_pushforward_of_isClosedImmersion i hK.isConstructible f hK.supportLE
  eq_zero L g hL hL' := ((pullbackPushforwardAdjunction ℓ i).homEquiv _ _).symm.injective <| by
    have h (g : (pullback ℓ i).obj L ⟶ K) : g = 0 :=
      hK.eq_zero _ g (hL.pullback i) (supportLE_pullback_of_isImmersion f i hL')
    exact (h _).trans (h _).symm

/-- The direct image of a stout perverse sheaf from a closed subscheme is stout. -/
theorem IsStout.pushforward (hK : K.IsStout) : ((pushforward ℓ i).obj K).IsStout where
  isPerverse := hK.isPerverse.pushforward f i
  not_isZero h := hK.not_isZero ((Functor.map_isZero (pullback ℓ i) h).of_iso
    ((asIso (pullbackPushforwardAdjunction ℓ i).counit).symm.app K))
  supportLE {L C} g g' g'' hT hL hL' hg := by
    obtain ⟨U, hU, h⟩ := exists_isCompl_of_isClosedImmersion i
    have hC : C.IsConstructible := ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hL
      (isConstructible_pushforward_of_isClosedImmersion i hK.isPerverse.isConstructible)
    refine supportLE_of_isCompl h f hC ?_ ?_
    · refine hK.supportLE _ _ _ (mk_mem_distTriang_of_iso
        ((asIso (pullbackPushforwardAdjunction ℓ i).counit).symm.app K)
        ((pullback ℓ i).map_distinguished _ hT)) (hL.pullback i)
        (supportLE_pullback_of_isImmersion f i hL') fun h' ↦ hg ?_
      refine ((pullbackPushforwardAdjunction ℓ i).homEquiv _ _).symm.injective ?_
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
      exact h'
    · have := (Triangle.isZero₂_iff_isIso₃ _ ((pullback ℓ U.ι).map_distinguished _ hT)).1
        ((isRecollement h).isZero_obj K)
      exact supportLE_of_iso
        (asIso ((pullback ℓ U.ι).mapTriangle.obj (Triangle.mk g g' g'')).mor₃).symm
        (supportLE_shift_iff.2 (supportLE_pullback_of_isImmersion f U.ι hL'))

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
