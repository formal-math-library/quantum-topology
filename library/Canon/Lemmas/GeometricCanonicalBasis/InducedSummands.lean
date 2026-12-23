import Canon.Lemmas.CategoryTheory.KrullSchmidt.Summand
import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth
import Canon.Lemmas.GeometricCanonicalBasis.InducedComplex
import Canon.Lemmas.GeometricCanonicalBasis.InductionCells
import Canon.Lemmas.GeometricCanonicalBasis.StoutPullback
import Canon.Lemmas.GeometricCanonicalBasis.TensorSummand
import Canon.Lemmas.KTheory.KrullSchmidtFunctorBasis

/-!
# Induction of direct summands

The inverse image of a stout perverse sheaf along the map that sends an exact sequence to the
representation with a stable subrepresentation is stout up to shift. So if two complexes induce a
direct sum of shifts of stout perverse sheaves, then their direct summands induce complexes as well.

## Main results

* `AdicComplex.IsStout.pullback_imageMap`: the inverse image.
* `exists_isInduced_of_biprod`: induction of direct summands.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u}
  [Field k] {t w : I → ℕ}
  (hl : ∀ {S : Scheme.{u}} (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace S]
    {L : AdicComplex ℓ S} (J : Type u) [Finite J], L.IsStout →
      (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L)⟦(Nat.card J : ℤ)⟧).IsStout)

include hl

/-- The inverse image of a stout perverse sheaf on the scheme of exact sequences is stout up to
shift. -/
theorem AdicComplex.IsStout.pullback_imageMap
    {P : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])} (hP : P.IsStout) :
    (((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj P)⟦((∑ᶠ i, (t i * t i + w i * w i) : ℕ)
      : ℤ)⟧).IsStout := by
  obtain ⟨_, _, _⟩ := noetherianSpace_flagScheme (out := out) (inn := inn) (k := k) (t + w) ![t, w]
  obtain ⟨s, hs, cover⟩ := exists_section_imageMap out inn k t w
  let a := flagMap out inn k (t + w) ![t, w] ≫ repSpace out inn k (t + w) ↘ Spec (.of k)
  refine hP.pullback_of_surjective a (imageMap out inn k t w) fun x => ?_
  obtain ⟨σ, hx⟩ := cover x
  obtain ⟨_, -, -, -, L, C, hLC⟩ := hs σ
  let φ := s σ ≫ imageMap out inn k t w
  refine ⟨φ.opensRange, hx, ?_⟩
  let f := (imageMap out inn k t w ⁻¹ᵁ φ.opensRange).ι
  let g := imageMap out inn k t w ∣_ φ.opensRange ≫ φ.isoOpensRange.inv
  have sq : IsPullback f g (imageMap out inn k t w) φ :=
    (isPullback_morphismRestrict (imageMap out inn k t w) φ.opensRange).flip.of_iso (Iso.refl _)
      (Iso.refl _) φ.isoOpensRange.symm (Iso.refl _) (by simp [f]) (by simp [g]) (by simp) (by simp)
  obtain ⟨J, _, c, hJ, _⟩ := exists_isOpenImmersion_of_isPullback_imageMap sq hLC
  rw [← hJ]
  let S := 𝔸(ChartIndex out inn ![t, w]; Spec (.of k))
  let c' := AffineSpace.homOfVector g c
  let n : ℤ := Nat.card J
  have hc : c' ≫ 𝔸(J; S) ↘ S = g := AffineSpace.homOfVector_over _ _
  have e : (AdicComplex.pullback ℓ c').obj (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj
      ((AdicComplex.pullback ℓ φ).obj P))⟦n⟧) ≅ (AdicComplex.pullback ℓ f).obj
        (((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj P)⟦n⟧) :=
    ((AdicComplex.pullback ℓ c').commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
      ((AdicComplex.pullbackComp ℓ c' _).app _ ≪≫ (eqToIso (congrArg _ hc)).app _ ≪≫
        (AdicComplex.pullbackComp ℓ g φ).app P ≪≫ (eqToIso (congrArg _ sq.w.symm)).app P ≪≫
          (AdicComplex.pullbackComp ℓ f _).symm.app P) ≪≫
            ((AdicComplex.pullback ℓ f).commShiftIso n).symm.app _
  by_cases h₀ : IsZero ((AdicComplex.pullback ℓ c').obj (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj
      ((AdicComplex.pullback ℓ φ).obj P))⟦n⟧))
  · exact .inr (h₀.of_iso e.symm)
  · have := noetherianSpace_of_locallyOfFiniteType (𝔸(J; S) ↘ S ≫ S ↘ Spec (.of k))
    have := c'.isOpenEmbedding.isInducing.noetherianSpace
    have := quasiCompact_of_noetherianSpace_source c'
    have h₁ : ((AdicComplex.pullback ℓ φ).obj P).IsStout :=
      hP.pullback_of_isOpenImmersion a φ fun h => h₀ ((AdicComplex.pullback ℓ c').map_isZero
        ((shiftFunctor _ n).map_isZero ((AdicComplex.pullback ℓ _).map_isZero h)))
    exact .inl (isStout_of_iso e ((hl (S ↘ Spec (.of k)) J h₁).pullback_of_isOpenImmersion
      (𝔸(J; S) ↘ S ≫ S ↘ Spec (.of k)) c' h₀))

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
/-- Let the exterior tensor product of `A ⊞ A'` and `B ⊞ B'` come from a direct sum of shifts of
stout perverse sheaves. Then `A` and `B` induce a complex. -/
theorem exists_isInduced_of_biprod
    {K A A' : AdicComplex ℓ (repSpace out inn k t)} {L B B' : AdicComplex ℓ (repSpace out inn k w)}
    (hK : K.IsConstructible) (hL : L.IsConstructible) (e : K ≅ A ⊞ A') (e' : L ≅ B ⊞ B')
    {M : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])}
    (hM : ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj K).IsTensorProduct
      ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj L)
      ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj M))
    (hM' : shiftSums AdicComplex.IsStout M) : ∃ D, A.IsInduced B D := by
  obtain ⟨⟨n, hn⟩, -⟩ := hK.pullback (quotMap out inn k t w)
  obtain ⟨⟨n', hn'⟩, -⟩ := hL.pullback (subMap out inn k t w)
  obtain ⟨M₁, M₂, h₁, ⟨f⟩⟩ := hM.exists_biprod ((AdicComplex.pullback ℓ _).mapIso e ≪≫
    (AdicComplex.pullback ℓ _).mapBiprod A A') hn
  obtain ⟨N₁, N₂, h₂, ⟨f'⟩⟩ := h₁.symm.exists_biprod ((AdicComplex.pullback ℓ _).mapIso e' ≪≫
    (AdicComplex.pullback ℓ _).mapBiprod B B') hn'
  obtain ⟨m, P, s, hP, ⟨g⟩⟩ := hM'
  let F := AdicComplex.pullback ℓ (imageMap out inn k t w)
  have hloc (c : Fin m) : IsLocalRing (End ((F.obj (P c))⟦s c⟧)) := by
    let d : ℤ := (∑ᶠ i, (t i * t i + w i * w i) : ℕ)
    have : IsLocalRing (End ((F.obj (P c))⟦d⟧)) := ((hP c).pullback_imageMap hl).isLocalRing_end
    exact isLocalRing_end_of_iso ((shiftFunctorAdd' _ d (s c - d) (s c) (add_sub_cancel _ _)).app _)
      (isLocalRing_end_shift _ _)
  obtain ⟨J, _, σ, ⟨i⟩⟩ := exists_iso_biproduct_of_biprod_iso (fun c => (F.obj (P c))⟦s c⟧) hloc
    ((biprod.associator N₁ N₂ M₂).symm ≪≫ biprod.mapIso f'.symm (Iso.refl _) ≪≫ f.symm ≪≫
      F.mapIso g ≪≫ F.mapBiproduct _ ≪≫ biproduct.mapIso fun c => (F.commShiftIso (s c)).app (P c))
  refine ⟨_, ⨁ fun j => (P (σ j))⟦s (σ j)⟧, shiftSums_of_iso _ _ _
    (fun j => (hP (σ j)).isSimplePerverse) (Iso.refl _), h₂.symm.of_iso (Iso.refl _) (Iso.refl _)
      (i ≪≫ ?_), ⟨Iso.refl _⟩⟩
  exact (biproduct.mapIso fun j => ((F.commShiftIso (s (σ j))).app (P (σ j))).symm) ≪≫
    (F.mapBiproduct _).symm

end ComparisonTheorems.GeometricCanonicalBasis
