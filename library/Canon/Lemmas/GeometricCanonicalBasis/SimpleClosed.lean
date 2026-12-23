import Canon.Lemmas.GeometricCanonicalBasis.StoutClosed
import Canon.Lemmas.GeometricCanonicalBasis.StoutOpen

/-!
# Perverse sheaves on closed subschemes

Extensions of perverse sheaves are perverse. A complex on a closed subscheme is perverse, or a
simple perverse sheaf, if and only if its direct image is.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [NoetherianSpace X]
include s

/-- An extension of perverse sheaves is perverse. -/
theorem isPerverse_of_distTriang {A P B : AdicComplex ℓ X} {f : A ⟶ P} {g : P ⟶ B}
    {h : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X))
    (hA : A.IsPerverse) (hB : B.IsPerverse) : P.IsPerverse where
  isConstructible :=
    ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hT hA.isConstructible hB.isConstructible
  supportLE := supportLE_of_distTriang (T := Triangle.mk f g h) s hT hA.supportLE hB.supportLE
  eq_zero L u hL hL' := by
    obtain ⟨v, rfl⟩ : ∃ v : L ⟶ A, u = v ≫ f :=
      Triangle.coyoneda_exact₂ _ hT u (hB.eq_zero L _ hL hL')
    rw [hA.eq_zero L v hL hL', zero_comp]

variable (i : Y ⟶ X) [IsClosedImmersion i] {K : AdicComplex ℓ Y}

/-- A complex on a closed subscheme is perverse if and only if its direct image is. -/
theorem isPerverse_pushforward_iff :
    AdicComplex.IsPerverse ((AdicComplex.pushforward ℓ i).obj K) ↔ K.IsPerverse := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pushforward s i⟩
  let e := (asIso (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit).app K
  refine ⟨isConstructible_complex_of_iso e (h.isConstructible.pullback i),
    supportLE_of_iso e (supportLE_pullback_of_isImmersion s i h.supportLE), fun L f hL hL' ↦
      (AdicComplex.pushforward ℓ i).map_injective ((h.eq_zero _ _
        (isConstructible_pushforward_of_isClosedImmersion i hL)
        (supportLE_pushforward_of_isClosedImmersion i hL s hL')).trans (Functor.map_zero ..).symm)⟩

/-- A complex on a closed subscheme is a simple perverse sheaf if and only if its direct image is
one. -/
theorem isSimplePerverse_pushforward_iff :
    AdicComplex.IsSimplePerverse ((AdicComplex.pushforward ℓ i).obj K) ↔ K.IsSimplePerverse := by
  let e := asIso (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit
  have hz {L : AdicComplex ℓ Y} (h : IsZero ((AdicComplex.pushforward ℓ i).obj L)) : IsZero L :=
    (Functor.map_isZero (AdicComplex.pullback ℓ i) h).of_iso (e.symm.app L)
  refine ⟨fun h ↦ ⟨(isPerverse_pushforward_iff s i).1 h.isPerverse, fun h' ↦
    h.not_isZero (Functor.map_isZero _ h'), fun f g w hT hA hB ↦
      (h.isZero_or_isZero _ _ _ ((AdicComplex.pushforward ℓ i).map_distinguished _ hT)
        (hA.pushforward s i) (hB.pushforward s i)).imp hz hz⟩, fun h ↦
    ⟨h.isPerverse.pushforward s i, fun h' ↦ h.not_isZero (hz h'), fun {A B} f g w hT hA hB ↦ ?_⟩⟩
  obtain ⟨U, hU, hU'⟩ := exists_isCompl_of_isClosedImmersion i
  have hR := isRecollement (ℓ := ℓ) hU'
  have h₁ := hA.pullback_of_isOpenImmersion s U.ι
  have h₂ := hB.pullback_of_isOpenImmersion s U.ι
  have hT' := (AdicComplex.pullback ℓ U.ι).map_distinguished _ hT
  let w' : (AdicComplex.pullback ℓ U.ι).obj B ⟶ ((AdicComplex.pullback ℓ U.ι).obj A)⟦(1 : ℤ)⟧ :=
    ((AdicComplex.pullback ℓ U.ι).mapTriangle.obj (Triangle.mk f g w)).mor₃
  have hw : IsIso w' := (Triangle.isZero₂_iff_isIso₃ _ hT').1 (hR.isZero_obj K)
  have hB' : IsZero ((AdicComplex.pullback ℓ U.ι).obj B) := by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id w', h₂.eq_zero _ (inv w')
      (isConstructible_shift h₁.isConstructible 1) (supportLE_shift_iff.2 h₁.supportLE), comp_zero]
  have hA' : IsZero ((AdicComplex.pullback ℓ U.ι).obj A) :=
    Triangle.isZero₁_of_isZero₂₃ _ hT' (hR.isZero_obj K) hB'
  have hi {C : AdicComplex ℓ X} (hC : C.IsPerverse)
      (hC' : IsZero ((AdicComplex.pullback ℓ U.ι).obj C)) :
      AdicComplex.IsPerverse ((AdicComplex.pullback ℓ i).obj C) :=
    have := hR.isIso_unit_app hC'
    (isPerverse_pushforward_iff s i).1 (isPerverse_of_iso (asIso
      ((AdicComplex.pullbackPushforwardAdjunction ℓ i).unit.app C)) hC)
  exact (h.isZero_or_isZero _ _ _ (mk_mem_distTriang_of_iso (e.symm.app K)
    ((AdicComplex.pullback ℓ i).map_distinguished _ hT)) (hi hA hA') (hi hB hB')).imp
      (hR.isZero_of_isZero · hA') (hR.isZero_of_isZero · hB')

end ComparisonTheorems.GeometricCanonicalBasis
