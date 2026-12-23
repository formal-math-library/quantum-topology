import Canon.Lemmas.GeometricCanonicalBasis.AffineBundle
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Iteration
import Canon.Lemmas.GeometricCanonicalBasis.IrreducibleConstant
import Canon.Lemmas.GeometricCanonicalBasis.LineShriek
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekConstant

/-!
# Direct images with compact support along bundles of affine spaces

The direct image with compact support of the constant sheaf along a bundle of affine spaces with `e`
coordinates over an irreducible scheme is the constant sheaf, shifted by `-2e`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The coordinates of the identity of an affine space. -/
theorem homOfVector_coord (P : Type u) (S : Scheme.{u}) :
    AffineSpace.homOfVector (𝔸(P; S) ↘ S) (AffineSpace.coord S) = 𝟙 𝔸(P; S) :=
  AffineSpace.hom_ext (by simp) fun i => by
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {S T X : Scheme.{u}}

/-- The direct image with compact support along the identity. -/
theorem isConstantImage_id [IsOfFiniteType k S] :
    IsConstantImage ℓ k (𝟙 S) (AdicComplex.constant ℓ S) := by
  obtain ⟨e⟩ := nonempty_lowerShriek_iso_extendByZero (ℓ := ℓ) (k := k) (f := 𝟙 S)
  exact ⟨inferInstance, ⟨(ObjectProperty.ι _).mapIso (e.app (constructibleConstant S)) ≪≫
    (AdicComplex.extendByZeroId ℓ S).app _⟩⟩

variable [IsAlgClosed k] [NeZero (ℓ : k)]

/-- The direct image with compact support of the constant sheaf along an affine line. -/
theorem isConstantImage_line [IsOfFiniteType k S] :
    IsConstantImage ℓ k (AffineLine S ↘ S) ((AdicComplex.constant ℓ S)⟦(-2 : ℤ)⟧) :=
  ⟨inferInstance, AdicComplex.nonempty_lowerShriek_line_constant_iso ℓ k S⟩

/-- The direct image with compact support of the constant sheaf along an affine space. -/
theorem isConstantImage_of_isIso_homOfVector (P : Type u) [Finite P] :
    ∀ {S T : Scheme.{u}} [IsOfFiniteType k S] (p : T ⟶ S) (ξ : P → Γ(T, ⊤)),
      IsIso (AffineSpace.homOfVector p ξ) →
        IsConstantImage ℓ k p ((AdicComplex.constant ℓ S)⟦(-2 * Nat.card P : ℤ)⟧) := by
  refine Finite.induction_empty_option (P := fun P => ∀ {S T : Scheme.{u}} [IsOfFiniteType k S]
    (p : T ⟶ S) (ξ : P → Γ(T, ⊤)), IsIso (AffineSpace.homOfVector p ξ) → IsConstantImage ℓ k p
      ((AdicComplex.constant ℓ S)⟦(-2 * Nat.card P : ℤ)⟧)) (fun {P P'} e h => ?_) ?_
        (fun {P} _ h => ?_) P
  · intro S T _ p ξ hp
    rw [← Nat.card_congr e]
    exact h p (ξ ∘ e) (isIso_homOfVector_comp e hp)
  · intro S T _ p ξ hp
    have : IsIso p := by
      rw [← AffineSpace.homOfVector_over p ξ]
      infer_instance
    have h₀ : (-2 * Nat.card PEmpty.{u + 1} : ℤ) = 0 := by simp
    rw [h₀]
    exact (isConstantImage_id.isIso_comp p).of_iso ((shiftFunctorZero _ ℤ).symm.app _)
  · intro S T _ p ξ hp
    let r := AffineLine S ↘ S
    have hq := isIso_homOfVector_option hp
    generalize hq' : affinePoint p (ξ none) = q at hq
    have hqr : q ≫ r = p := by rw [← hq', AffineSpace.homOfVector_over]
    have h₁ := h q _ hq
    have sq := (IsPullback.of_horiz_isIso (fst := AffineSpace.homOfVector q (ξ ∘ some)) (snd := q)
      (f := 𝔸(P; AffineLine S) ↘ AffineLine S) (g := 𝟙 _)
        ⟨by rw [AffineSpace.homOfVector_over, Category.comp_id]⟩).paste_horiz
          (AffineSpace.isPullback_map (n := P) r)
    rw [Category.id_comp] at sq
    obtain ⟨_, ⟨e⟩⟩ := isConstantImage_line (ℓ := ℓ) (k := k) (S := S)
    have := IsCompactifiable.of_isPullback_comp (ℓ := ℓ) (k := k) sq
    refine hqr ▸ (h₁.comp r).of_iso (((AdicComplex.lowerShriek ℓ k r).commShiftIso _).app _ ≪≫
      (shiftFunctor _ _).mapIso e ≪≫ (shiftFunctorAdd' _ _ _ _ ?_).symm.app _)
    rw [Finite.card_option]
    push_cast
    ring

/-- The direct image with compact support of the constant sheaf along a bundle of affine spaces. -/
theorem IsAffineBundle.isConstantImage {a : T ⟶ X} {e : ℕ} (ha : IsAffineBundle a e)
    [PreirreducibleSpace X] [h : IsCompactifiable ℓ k a] :
    IsConstantImage ℓ k a ((AdicComplex.constant ℓ X)⟦(-2 * e : ℤ)⟧) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  have : IsOfFiniteType k X := ⟨s, ‹_›, ‹_›⟩
  let K := (AdicComplex.lowerShriek ℓ k a).obj (AdicComplex.constant ℓ T)
  have hK : IsConstantImage ℓ k a K := ⟨h, ⟨Iso.refl _⟩⟩
  obtain hX | hX := isEmpty_or_nonempty X
  · have h₀ (L : AdicComplex ℓ X) : IsZero L := AdicComplex.isZero_of_forall_exists isEmptyElim
    exact hK.of_iso ((h₀ _).iso (h₀ _))
  have : IrreducibleSpace X := ⟨hX⟩
  have key (x : X) : ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((AdicComplex.pullback ℓ U.ι).obj K ≅ (AdicComplex.constant ℓ U)⟦(-2 * e : ℤ)⟧) := by
    obtain ⟨U, hx, P, _, x, rfl, sq⟩ := ha x
    refine ⟨U, hx, (hK.pullback sq).nonempty_iso
      (isConstantImage_of_isIso_homOfVector P _ (AffineSpace.coord U)
        (homOfVector_coord P U.toScheme ▸ inferInstance))⟩
  obtain ⟨m, ⟨i⟩⟩ := AdicComplex.exists_iso_constant_of_forall_exists (K := K) fun x => by
    obtain ⟨U, hx, i⟩ := key x
    exact ⟨U, U.ι, _, inferInstance, ⟨⟨x, hx⟩, rfl⟩, i⟩
  obtain rfl : m = -2 * e := by
    obtain ⟨U, hx, ⟨i'⟩⟩ := key (Classical.arbitrary X)
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    have j : (AdicComplex.constant ℓ U)⟦m⟧ ≅ (AdicComplex.constant ℓ U)⟦(-2 * e : ℤ)⟧ :=
      (shiftFunctor _ m).mapIso (AdicComplex.pullbackConstantIso ℓ U.ι).symm ≪≫
        ((AdicComplex.pullback ℓ U.ι).commShiftIso m).symm.app _ ≪≫
          (AdicComplex.pullback ℓ U.ι).mapIso i.symm ≪≫ i'
    have := eq_zero_of_constant_iso_shift ((shiftShiftNeg _ m).symm ≪≫
      (shiftFunctor _ (-m)).mapIso j ≪≫ (shiftFunctorAdd' _ _ _ _ rfl).symm.app _)
    lia
  exact hK.of_iso i

end ComparisonTheorems.GeometricCanonicalBasis
