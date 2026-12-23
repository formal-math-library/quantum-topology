import Canon.Lemmas.GeometricCanonicalBasis.ExtendByZeroExchange
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero

/-!
# Duality and extensions by zero

Let `t : T ⟶ Q` be a morphism such that the direct image along `t` is left adjoint to a shift of the
inverse image on suitable complexes, for example a bundle of projective lines. Then the direct image
commutes with extensions by zero from open subschemes of `Q`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {T T' Q Y : Scheme.{u}}

namespace AdicComplex

variable {k' : T' ⟶ T} {t' : T' ⟶ Y} {t : T ⟶ Q} {k : Y ⟶ Q} [IsOpenImmersion k] [QuasiCompact k]
  [IsOpenImmersion k'] [QuasiCompact k'] (sq : IsPullback k' t' t k)

include sq in
/-- There are no morphisms from an extension by zero to the inverse image of a complex on the closed
complement. -/
theorem eq_zero_of_extendByZero {Z : Scheme.{u}} {i : Z ⟶ Q} [IsClosedImmersion i]
    (h : IsCompl (Set.range i) (Set.range k)) {K : AdicComplex ℓ T'} {M : AdicComplex ℓ Z} {n : ℤ}
    (g : (extendByZero ℓ k').obj K ⟶ ((pullback ℓ t).obj ((pushforward ℓ i).obj M))⟦n⟧) :
    g = 0 := by
  have sq' := IsPullback.of_hasPullback t i
  have h' := isRecollement (ℓ := ℓ) (isCompl_of_isPullback sq'.flip sq.flip h)
  have : IsIso ((pullbackPushforwardAdjunction ℓ (Limits.pullback.fst t i)).unit.app
      ((pullback ℓ t).obj ((pushforward ℓ i).obj M))) := by
    refine h'.isIso_unit_app (((pullback ℓ t').map_isZero ((isRecollement h).isZero_obj M)).of_iso
      ((pullbackSquareIso sq.w).app _))
  exact eq_zero_of_adjunction (pullbackPushforwardAdjunction ℓ (Limits.pullback.fst t i))
    (h'.isZero_obj_leftAdjoint (extendByZeroAdjunction ℓ k') K) n g

/-- Let morphisms from the direct image along `t` of the extension by zero of `K` to complexes of a
triangulated class be determined by morphisms to their inverse images. Then the direct image
commutes with the extension by zero at `K`. -/
theorem isIso_exchange_of_injective {G : ObjectProperty (AdicComplex ℓ Q)} [G.IsTriangulated]
    [G.IsClosedUnderIsomorphisms] {K : AdicComplex ℓ T'}
    (h₁ : G ((pushforward ℓ t).obj ((extendByZero ℓ k').obj K)))
    (h₂ : G ((extendByZero ℓ k).obj ((pushforward ℓ t').obj K))) {n : ℤ}
    (η : (extendByZero ℓ k').obj K ⟶
      ((pullback ℓ t).obj ((pushforward ℓ t).obj ((extendByZero ℓ k').obj K)))⟦n⟧)
    (hη : ∀ N, G N → Function.Injective fun g : (pushforward ℓ t).obj ((extendByZero ℓ k').obj K) ⟶
      N ↦ η ≫ (shiftFunctor _ n).map ((pullback ℓ t).map g)) : IsIso ((exchange sq).app K) := by
  obtain ⟨Z, i, _, h⟩ := exists_isCompl_range k
  refine isIso_exchange_of_isZero sq h ?_
  let E := (pushforward ℓ t).obj ((extendByZero ℓ k').obj K)
  have hE : G ((pushforward ℓ i).obj ((pullback ℓ i).obj E)) := by
    obtain ⟨δ, hδ⟩ := exists_triangle_extendByZero h E
    refine G.ext_of_isTriangulatedClosed₃ _ hδ (G.prop_of_iso ?_ h₂) h₁
    have := isIso_baseChange_of_isOpenImmersion sq ((extendByZero ℓ k').obj K)
    exact (extendByZero ℓ k).mapIso ((pushforward ℓ t').mapIso
      (asIso ((extendByZeroAdjunction ℓ k').unit.app K)) ≪≫ (asIso ((baseChange sq.w).app _)).symm)
  have h₀ : (pullbackPushforwardAdjunction ℓ i).unit.app E = 0 := hη _ hE
    ((eq_zero_of_extendByZero sq h _).trans (eq_zero_of_extendByZero sq h _).symm)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have := (pullbackPushforwardAdjunction ℓ i).left_triangle_components E
  rw [h₀, Functor.map_zero, zero_comp] at this
  exact this.symm

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
