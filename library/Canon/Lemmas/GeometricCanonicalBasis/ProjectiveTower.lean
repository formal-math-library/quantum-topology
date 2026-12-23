import Canon.Lemmas.GeometricCanonicalBasis.CoordinateSubspace
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ProjectiveLine
import Canon.Lemmas.GeometricCanonicalBasis.LinearAdjunction

/-!
# Towers of projective lines

An affine space over an open subscheme of `H` is open in a tower of projective lines over `H`. The
direct images along projective lines satisfy duality, and so do those along such towers.

## Main definitions

* `HasDuality f n`: duality for a good morphism `f` of relative dimension `n`.

## Main results

* `hasDuality_projectiveLine`: duality for projective lines.
* `exists_tower`: the tower.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Y S : Scheme.{u}}

variable (ℓ k) in
/-- The morphism `f` is good, and on constructible complexes its direct image is left adjoint to the
inverse image, shifted by `2 n`. -/
structure HasDuality (f : X ⟶ S) (n : ℕ) : Prop where
  isGood : IsGood ℓ k f
  nonempty_hom_equiv (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    {M : AdicComplex ℓ X} {N : AdicComplex ℓ S} (hM : M.IsConstructible) (hN : N.IsConstructible) :
    Nonempty (((AdicComplex.pushforward ℓ f).obj M ⟶ N) ≃ₗ[PadicAlgCl ℓ]
      (M ⟶ ((AdicComplex.pullback ℓ f).obj N)⟦(2 * n : ℤ)⟧))

/-- Isomorphisms satisfy duality without a shift. -/
theorem hasDuality_of_isIso (f : X ⟶ S) [IsIso f] : HasDuality ℓ k f 0 where
  isGood := .of_isClosedImmersion f
  nonempty_hom_equiv s _ _ M N _ _ := by
    let e := (AdicComplex.pushforward ℓ f).asEquivalence
    exact ⟨(homLinearEquiv _ (F := AdicComplex.pushforward ℓ f) e.toAdjunction M N).trans
      (Linear.homCongr _ (Iso.refl M) ((e.symm.toAdjunction.leftAdjointUniq
        (AdicComplex.pullbackPushforwardAdjunction ℓ f)).app N ≪≫
          ((shiftFunctorZero _ ℤ).app _).symm))⟩

/-- Duality is compatible with composition. -/
theorem HasDuality.comp {f : X ⟶ Y} {g : Y ⟶ S} {m n : ℕ} (hf : HasDuality ℓ k f m)
    (hg : HasDuality ℓ k g n) : HasDuality ℓ k (f ≫ g) (m + n) where
  isGood := MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ hf.isGood hg.isGood
  nonempty_hom_equiv s _ _ M N hM hN := by
    have := hg.isGood.isProper
    obtain ⟨e₁⟩ := hg.nonempty_hom_equiv s
      (hf.isGood.isConstructible_pushforward (IsPullback.id_horiz f) (g ≫ s) hM) hN
    obtain ⟨e₂⟩ := hf.nonempty_hom_equiv (g ≫ s) hM (isConstructible_shift (hN.pullback g) (2 * n))
    refine ⟨((Linear.homCongr _ ((AdicComplex.pushforwardComp ℓ f g).symm.app M)
      (Iso.refl N)).trans (e₁.trans e₂)).trans (Linear.homCongr _ (Iso.refl M) ?_)⟩
    exact (shiftFunctor _ (2 * m : ℤ)).mapIso (((AdicComplex.pullback ℓ f).commShiftIso _).app _ ≪≫
      (shiftFunctor _ (2 * n : ℤ)).mapIso ((AdicComplex.pullbackComp ℓ f g).app N)) ≪≫
        ((shiftFunctorAdd' _ (2 * n : ℤ) (2 * m) (2 * (m + n : ℕ))
          (by push_cast; ring)).app _).symm

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- Duality for projective lines. -/
theorem hasDuality_projectiveLine {f : X ⟶ S} (L : ProjectiveLine f) : HasDuality ℓ k f 1 := by
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  refine ⟨L.isGood, fun s _ _ M N hM hN ↦ ?_⟩
  have := L.isProper
  have := isNoetherian_of_finiteType s
  have := isNoetherian_of_finiteType (f ≫ s)
  obtain ⟨η, hη⟩ := L.exists_unit s (hM.isGenerated (f ≫ s))
  rw [Nat.cast_one, mul_one]
  exact ⟨.ofBijective
    { toFun g := η ≫ ((AdicComplex.pullback ℓ f).map g)⟦(2 : ℤ)⟧'
      map_add' a b := by simp
      map_smul' r a := by simp } (hη N (hN.isGenerated s))⟩

/-- An affine space over an open subscheme `U` of `H` is open in a scheme that is obtained from `H`
in as many steps as there are coordinates, each of them a projective line. -/
theorem exists_tower {U H : Scheme.{u}} (χ : U ⟶ H) [IsOpenImmersion χ] (J : Type u) [Finite J] :
    ∃ (T : Scheme.{u}) (t : T ⟶ H) (j : 𝔸(J; U) ⟶ T),
      IsOpenImmersion j ∧ j ≫ t = 𝔸(J; U) ↘ U ≫ χ ∧ HasDuality ℓ k t (Nat.card J) := by
  induction J using Finite.induction_empty_option with
  | @of_equiv A B e hA =>
    obtain ⟨T, t, j, _, hj, ht⟩ := hA
    have := isIso_coordinateInclusion U e.symm.bijective
    exact ⟨T, t, coordinateInclusion U e.symm ≫ j, inferInstance,
      by rw [Category.assoc, hj, coordinateInclusion_over_assoc], Nat.card_congr e ▸ ht⟩
  | h_empty =>
    refine ⟨H, 𝟙 H, 𝔸(PEmpty.{u + 1}; U) ↘ U ≫ χ, inferInstance, Category.comp_id _, ?_⟩
    rw [Nat.card_of_isEmpty]
    exact hasDuality_of_isIso _
  | @h_option B _ hB =>
    obtain ⟨T, t, j, _, hj, ht⟩ := hB
    obtain ⟨T', t', ⟨L⟩⟩ := exists_projectiveLine T
    have : IsOpenImmersion (AffineSpace.map PUnit.{u + 1} j) :=
      MorphismProperty.of_isPullback (AffineSpace.isPullback_map j).flip ‹_›
    refine ⟨T', t' ≫ t, (optionIso U B).hom ≫ AffineSpace.map PUnit j ≫ L.z, inferInstance, ?_,
      ?_⟩
    · rw [Category.assoc, Category.assoc, reassoc_of% L.z_comp, AffineSpace.map_over_assoc, hj,
        optionIso_hom_over_assoc, AffineSpace.reindex_over_assoc]
    · rw [Finite.card_option, add_comm]
      exact (hasDuality_projectiveLine hℓ L).comp ht

end ComparisonTheorems.GeometricCanonicalBasis
