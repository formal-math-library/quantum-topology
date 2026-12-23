import Canon.Lemmas.GeometricCanonicalBasis.CellularStout
import Canon.Lemmas.GeometricCanonicalBasis.ChartCover
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.LocallyNoetherian
import Canon.Lemmas.GeometricCanonicalBasis.OccursUpToShift
import Canon.Lemmas.GeometricCanonicalBasis.SequenceSmooth
import Canon.Lemmas.GeometricCanonicalBasis.TensorPullback
import Canon.FurtherNotions.GeometricCanonicalBasis.Induction
import Canon.Lemmas.GeometricCanonicalBasis.StoutAffineSpace

/-!
# Induced complexes on the cells

The scheme of representations with a stable subrepresentation has a cellular cover by affine spaces
over `Z`, the product of two spaces of representations. So a complex on it is determined by its
inverse image on the scheme of exact sequences, if this is the exterior tensor product of two
complexes `A` and `B`.

## Main results

* `AdicComplex.IsInduced.nonempty_iso`: the complex that `A` and `B` induce is unique up to
  isomorphism.
* `shiftSums_isStout_of_isTensorProduct`: the exterior tensor product descends to a direct sum of
  shifts of stout perverse sheaves if it is such a sum on `Z`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The inverse image commutes with the tensor product of constructible complexes. -/
theorem AdicComplex.IsConstructible.isTensorProduct_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {K L M : AdicComplex ℓ X} (hK : K.IsConstructible) (hL : L.IsConstructible)
    (h : K.IsTensorProduct L M) : ((AdicComplex.pullback ℓ f).obj K).IsTensorProduct
      ((AdicComplex.pullback ℓ f).obj L) ((AdicComplex.pullback ℓ f).obj M) := by
  obtain ⟨⟨m, hm⟩, -⟩ := hK
  obtain ⟨⟨n, hn⟩, -⟩ := hL
  have : K.obj.IsLE m := ⟨hm.1⟩
  have : L.obj.IsLE n := ⟨hn.1⟩
  exact h.pullback f m n

section Cellular

variable {S X : Scheme.{u}} {J : Type u} {κ : Type*} {φ : κ → (𝔸(J; S) ⟶ X)}

/-- A constructible complex is cellular if its restrictions to the affine spaces are tensor products
of inverse images of complexes on `S`. -/
theorem AdicComplex.isCellular_of_isTensorProduct
    {A B : AdicComplex ℓ S} {K : AdicComplex ℓ X} (hA : A.IsConstructible) (hB : B.IsConstructible)
    (hK : K.IsConstructible)
    (h : ∀ σ, ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj A).IsTensorProduct
      ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj B) ((AdicComplex.pullback ℓ (φ σ)).obj K)) :
    K.IsCellular φ := by
  intro σ
  let z : S ⟶ 𝔸(J; S) := AffineSpace.homOfVector (𝟙 S) 0
  have e (L : AdicComplex ℓ S) : (AdicComplex.pullback ℓ z).obj
      ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L) ≅ L :=
    (AdicComplex.pullbackComp ℓ z _).app L ≪≫
      (eqToIso (congrArg _ (AffineSpace.homOfVector_over _ _))).app L ≪≫
        (AdicComplex.pullbackId ℓ).app L
  have h₁ := ((hA.pullback _).isTensorProduct_pullback z (hB.pullback _) (h σ)).of_iso (e A) (e B)
    (Iso.refl _)
  exact ⟨_, (hK.pullback _).pullback z, (h σ).nonempty_iso (hA.isTensorProduct_pullback _ hB h₁)
    (Iso.refl _) (Iso.refl _)⟩

end Cellular

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  {t w : I → ℕ} {A : AdicComplex ℓ (repSpace out inn k t)}
  {B : AdicComplex ℓ (repSpace out inn k w)}

/-- The charts of the scheme of representations with a stable subrepresentation, for complexes whose
inverse images on the scheme of exact sequences are exterior tensor products. -/
theorem exists_isCellularCover_isTensorProduct [Infinite k] {Z : Scheme.{u}}
    {p : Z ⟶ repSpace out inn k t} {q : Z ⟶ repSpace out inn k w}
    (h : IsPullback p q (repSpace out inn k t ↘ Spec (.of k)) (repSpace out inn k w ↘ Spec (.of k)))
    (hA : A.IsConstructible) (hB : B.IsConstructible) :
    ∃ (J : Type u) (_ : Finite J) (κ : Type u)
      (φ : κ → (𝔸(J; Z) ⟶ flagScheme out inn k (t + w) ![t, w])) (_ : ∀ σ, IsOpenImmersion (φ σ))
      (b : κ), IsCellularCover φ b ∧
      (∃ s : 𝔸(J; Z) ⟶ sequenceScheme out inn k t w, s ≫ imageMap out inn k t w = φ b) ∧
      ∀ (M : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])),
        ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj A).IsTensorProduct
          ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj B)
          ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj M) →
        ∀ σ, ((AdicComplex.pullback ℓ (𝔸(J; Z) ↘ Z)).obj
          ((AdicComplex.pullback ℓ p).obj A)).IsTensorProduct
            ((AdicComplex.pullback ℓ (𝔸(J; Z) ↘ Z)).obj ((AdicComplex.pullback ℓ q).obj B))
            ((AdicComplex.pullback ℓ (φ σ)).obj M) := by
  obtain ⟨φ, hφ, ⟨b, hb⟩, hs⟩ := exists_isCellularCover h
  refine ⟨_, inferInstance, _, φ, hφ, b, hb, (hs b).imp fun _ => And.left, fun M hM σ => ?_⟩
  obtain ⟨s, h₁, h₂, h₃⟩ := hs σ
  obtain ⟨e₁⟩ := nonempty_pullback_iso s (imageMap out inn k t w) h₁ ⟨Iso.refl _⟩ (K := M)
  obtain ⟨e₂⟩ := nonempty_pullback_iso s (quotMap out inn k t w) h₂ ⟨Iso.refl _⟩ (K := A)
  obtain ⟨e₃⟩ := nonempty_pullback_iso s (subMap out inn k t w) h₃ ⟨Iso.refl _⟩ (K := B)
  exact ((hA.pullback _).isTensorProduct_pullback s (hB.pullback _) hM).of_iso
    (e₂ ≪≫ ((AdicComplex.pullbackComp ℓ _ p).app A).symm)
    (e₃ ≪≫ ((AdicComplex.pullbackComp ℓ _ q).app B).symm) e₁

/-- The schemes of flags are of finite type over the field. -/
theorem noetherianSpace_flagScheme (d : I → ℕ) {m : ℕ} (ν : Fin m → I → ℕ) :
    LocallyOfFiniteType (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) ∧
      NoetherianSpace (flagScheme out inn k d ν) ∧
        IsLocallyNoetherian (flagScheme out inn k d ν) := by
  have := isProper_flagMap (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  have : CompactSpace (repSpace out inn k d) := inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace (flagMap out inn k d ν)
  exact ⟨inferInstance, noetherianSpace_of_locallyOfFiniteType
    (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))),
    LocallyOfFiniteType.isLocallyNoetherian
      (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)))⟩

variable [IsAlgClosed k] [NeZero (ℓ : k)]

/-- The complex that two constructible complexes induce is unique up to isomorphism. -/
theorem AdicComplex.IsInduced.nonempty_iso {D D' : AdicComplex ℓ (repSpace out inn k (t + w))}
    (hA : A.IsConstructible) (hB : B.IsConstructible) (h : A.IsInduced B D)
    (h' : A.IsInduced B D') : Nonempty (D ≅ D') := by
  obtain ⟨M, hM, hT, ⟨e⟩⟩ := h
  obtain ⟨M', hM', hT', ⟨e'⟩⟩ := h'
  let p := pullback.fst (repSpace out inn k t ↘ Spec (.of k)) (repSpace out inn k w ↘ Spec (.of k))
  obtain ⟨J, _, κ, φ, _, b, hφ, ⟨s, hs⟩, hφ'⟩ := exists_isCellularCover_isTensorProduct
    (IsPullback.of_hasPullback (repSpace out inn k t ↘ Spec (.of k))
      (repSpace out inn k w ↘ Spec (.of k))) hA hB
  obtain ⟨_, _, _⟩ := noetherianSpace_flagScheme (out := out) (inn := inn) (k := k) (t + w) ![t, w]
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ repSpace out inn k t ↘ Spec (.of k))
  have : IsNoetherian (Limits.pullback (repSpace out inn k t ↘ Spec (.of k))
    (repSpace out inn k w ↘ Spec (.of k))) := { }
  have hc {K : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])}
      (hK : shiftSums AdicComplex.IsSimplePerverse K)
      (hK' : ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj A).IsTensorProduct
        ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj B)
        ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj K)) :
      K.IsCellular φ ∧ shiftSums AdicComplex.IsPerverse K := by
    refine ⟨AdicComplex.isCellular_of_isTensorProduct (hA.pullback p) (hB.pullback _)
      (shiftSums_le _ (Q := AdicComplex.IsConstructible)
        (fun P hP => AdicComplex.IsPerverse.isConstructible hP.isPerverse) _ hK) (hφ' K hK'), ?_⟩
    obtain ⟨m, P, n, hP, e⟩ := hK
    exact ⟨m, P, n, fun r => (hP r).isPerverse, e⟩
  obtain ⟨f⟩ := hT.nonempty_iso hT' (Iso.refl _) (Iso.refl _)
  obtain ⟨e₁⟩ := nonempty_pullback_iso s (imageMap out inn k t w) hs ⟨Iso.refl _⟩ (K := M)
  obtain ⟨e₂⟩ := nonempty_pullback_iso s (imageMap out inn k t w) hs ⟨Iso.refl _⟩ (K := M')
  obtain ⟨g⟩ := nonempty_iso_of_isCellular (p ≫ repSpace out inn k t ↘ Spec (.of k))
    (flagMap out inn k (t + w) ![t, w] ≫ (repSpace out inn k (t + w) ↘ Spec (.of k))) hφ
    (hc hM hT).1 (hc hM' hT').1 (hc hM hT).2 (hc hM' hT').2
    (e₁.symm ≪≫ (AdicComplex.pullback ℓ s).mapIso f ≪≫ e₂)
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso ((AdicComplex.pushforward ℓ _).mapIso g) ≪≫ e'.symm⟩

/-- Let `M` be a complex whose inverse image on the scheme of exact sequences is the exterior tensor
product of `A` and `B`. If the exterior tensor product `L` of `A` and `B` is a direct sum of shifts
of stout perverse sheaves and has no endomorphisms of the degrees `-1`, `-3` and so on, then `M` is
a direct sum of shifts of stout perverse sheaves as well. -/
theorem shiftSums_isStout_of_isTensorProduct
    (hl : ∀ {S : Scheme.{u}} (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace S]
      {L : AdicComplex ℓ S} (J : Type u) [Finite J], L.IsStout →
        (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L)⟦(Nat.card J : ℤ)⟧).IsStout)
    (hA : A.IsConstructible) (hB : B.IsConstructible) {Z : Scheme.{u}}
    {p : Z ⟶ repSpace out inn k t} {q : Z ⟶ repSpace out inn k w}
    (h : IsPullback p q (repSpace out inn k t ↘ Spec (.of k)) (repSpace out inn k w ↘ Spec (.of k)))
    {L : AdicComplex ℓ Z} (hL : ((AdicComplex.pullback ℓ p).obj A).IsTensorProduct
      ((AdicComplex.pullback ℓ q).obj B) L) (hL₁ : shiftSums AdicComplex.IsStout L)
    (hL₂ : ∀ (c : ℕ) (f : L ⟶ L⟦(1 - 2 * c : ℤ)⟧), 0 < c → f = 0)
    {M : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])}
    (hM : ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj A).IsTensorProduct
      ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj B)
      ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj M)) :
    shiftSums AdicComplex.IsStout M := by
  obtain ⟨J, _, κ, φ, _, b, hφ, -, hφ'⟩ := exists_isCellularCover_isTensorProduct h hA hB
  obtain ⟨_, _, _⟩ := noetherianSpace_flagScheme (out := out) (inn := inn) (k := k) (t + w) ![t, w]
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback h.flip inferInstance
  have : QuasiCompact p := MorphismProperty.of_isPullback h.flip inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ repSpace out inn k t ↘ Spec (.of k))
  have : IsNoetherian Z := { }
  have hL₀ : L.IsConstructible := shiftSums_le _ (Q := AdicComplex.IsConstructible)
    (fun P hP => AdicComplex.IsPerverse.isConstructible hP.isPerverse) _ hL₁
  obtain ⟨m, N, n, hN, ⟨e⟩⟩ := hL₁
  let F := AdicComplex.pullback ℓ (𝔸(J; Z) ↘ Z)
  let d : ℤ := Nat.card J
  let e' : F.obj L ≅ ⨁ fun c => ((F.obj (N c))⟦d⟧)⟦n c - d⟧ := F.mapIso e ≪≫ F.mapBiproduct _ ≪≫
    biproduct.mapIso fun c => (F.commShiftIso (n c)).app (N c) ≪≫
      (shiftFunctorAdd' _ d (n c - d) (n c) (by ring)).app _
  obtain ⟨P, hP, e⟩ := exists_isStout_biproduct
    (flagMap out inn k (t + w) ![t, w] ≫ (repSpace out inn k (t + w) ↘ Spec (.of k)))
    (p ≫ repSpace out inn k t ↘ Spec (.of k)) hφ hL₀ (Q := M)
    (fun σ => (hφ' M hM σ).nonempty_iso
      ((hA.pullback _).isTensorProduct_pullback _ (hB.pullback _) hL) (Iso.refl _) (Iso.refl _))
    (fun c g hc => eq_zero_of_surjective_map (isFullyFaithfulAt_affineSpace
      (((isConstructible_shift hL₀ (1 - 2 * c : ℤ)).isGenerated
        (p ≫ repSpace out inn k t ↘ Spec (.of k))).hasLineInvariance
          (p ≫ repSpace out inn k t ↘ Spec (.of k))) L).2
        (fun g => hL₂ c g hc) (Iso.refl _) ((F.commShiftIso _).symm.app L) g)
    (fun c => hl (p ≫ repSpace out inn k t ↘ Spec (.of k)) J (hN c)) e'
  exact ⟨m, P, _, fun c => (hP c).1, e⟩

end ComparisonTheorems.GeometricCanonicalBasis
