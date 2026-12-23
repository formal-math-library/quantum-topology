import Canon.Lemmas.GeometricCanonicalBasis.IrreducibleConstant
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPair.Chart
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPair.EtaleLocal
import Canon.Lemmas.GeometricCanonicalBasis.ZeroSectionComplement

/-!
# Purity for smooth pairs

Let `i : C ⟶ H` be a closed immersion between smooth schemes over a noetherian ring. The right
adjoint of the direct image along `i` takes the constant sheaf to a complex that is a shift of the
constant sheaf near every point. So it is a shift of the constant sheaf if `C` is irreducible.

Purity for the zero sections of lines is a hypothesis.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

section ZeroSection

variable {S X Z : Scheme.{u}}

/-- Purity for the zero section of an affine space. -/
theorem hasPurity_zero {L : AdicComplex ℓ S} (hL : HasLinePurity L) (J : Type u) [Finite J] :
    HasPurity (AffineSpace.homOfVector (𝟙 S) (0 : J → Γ(S, ⊤))) (𝔸(J; S) ↘ S) L
      (-(2 * Nat.card J)) := by
  have h := hasPurity_coordinateInclusion hL (J := J) (Nat.card J) PEmpty.{u + 1} PEmpty.elim
    (Function.injective_of_subsingleton _) (by simp)
  have h' := h.comp (hasPurity_of_isIso (inv (𝔸(PEmpty.{u + 1}; S) ↘ S)) _ L)
  have e : inv (𝔸(PEmpty.{u + 1}; S) ↘ S) ≫ coordinateInclusion S (PEmpty.elim : _ → J) =
      AffineSpace.homOfVector (𝟙 S) 0 := by
    refine AffineSpace.hom_ext (by simp) fun j ↦ ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      coordinateInclusion_appTop_coord_of_notMem S (by simp), map_zero,
      AffineSpace.homOfVector_appTop_coord, Pi.zero_apply]
  rw [e, zero_add] at h'
  exact h'

/-- Purity for the constant sheaf in terms of `upperShriek`. -/
theorem HasPurity.nonempty_upperShriek_iso {i : Z ⟶ X} {p : X ⟶ S} {n : ℤ}
    (h : HasPurity i p (AdicComplex.constant ℓ S) n) [IsClosedImmersion i] [IsLocallyNoetherian X] :
    Nonempty ((AdicComplex.upperShriek ℓ i).obj (AdicComplex.constant ℓ X) ≅
      (AdicComplex.constant ℓ Z)⟦n⟧) := by
  obtain ⟨G, adj, ⟨e⟩⟩ := h
  exact ⟨((AdicComplex.upperShriekAdjunction ℓ i).rightAdjointUniq adj).app _ ≪≫
    G.mapIso (AdicComplex.pullbackConstantIso ℓ p).symm ≪≫ e ≪≫
      (shiftFunctor _ n).mapIso (AdicComplex.pullbackConstantIso ℓ _)⟩

instance isClosedImmersion_homOfVector {J : Type u} (a : J → Γ(S, ⊤)) :
    IsClosedImmersion (AffineSpace.homOfVector (𝟙 S) a) := by
  have : IsClosedImmersion (AffineSpace.homOfVector (𝟙 S) a ≫ 𝔸(J; S) ↘ S) := by
    rw [AffineSpace.homOfVector_over]
    infer_instance
  exact .of_comp _ (𝔸(J; S) ↘ S)

end ZeroSection

namespace AdicComplex

/-- Purity for a closed subscheme that is, along an étale morphism, the inverse image of the zero
section of an affine space. -/
theorem nonempty_upperShriek_constant_iso {S D U : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : HasLinePurity (constant ℓ S)) {J : Type u} [Finite J] {i : D ⟶ U} [IsClosedImmersion i]
    [IsLocallyNoetherian U] {ψ : D ⟶ S} {φ : U ⟶ 𝔸(J; S)} [Etale φ]
    (sq : IsPullback i ψ φ (AffineSpace.homOfVector (𝟙 S) 0)) :
    Nonempty ((upperShriek ℓ i).obj (constant ℓ U) ≅ (constant ℓ D)⟦-(2 * Nat.card J : ℤ)⟧) := by
  have : IsLocallyNoetherian 𝔸(J; S) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(J; S) ↘ S)
  obtain ⟨a⟩ := nonempty_pullback_upperShriek_iso sq.flip (constant ℓ _)
  obtain ⟨b⟩ := (hasPurity_zero hS J).nonempty_upperShriek_iso
  exact ⟨(upperShriek ℓ i).mapIso (pullbackConstantIso ℓ φ).symm ≪≫ a.symm ≪≫
    (pullback ℓ ψ).mapIso b ≪≫ ((pullback ℓ ψ).commShiftIso _).app _ ≪≫
      (shiftFunctor _ _).mapIso (pullbackConstantIso ℓ ψ)⟩

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C H : Scheme.{u}}
  (hR : ∀ (N : Type u) [Finite N], HasLinePurity (constant ℓ 𝔸(N; Spec (.of R))))
  (i : C ⟶ H) [IsClosedImmersion i] [IsLocallyNoetherian H] (s : H ⟶ Spec (.of R)) [Smooth s]
  [Smooth (i ≫ s)]

include hR s

/-- Purity for smooth pairs: the right adjoint of the direct image along `i` takes the constant
sheaf to a complex that is near every point the constant sheaf, shifted by minus twice the number of
equations. -/
theorem exists_pullback_upperShriek_constant_iso (x : C) :
    ∃ (D : Scheme.{u}) (v : D ⟶ C) (n : ℕ), IsOpenImmersion v ∧ x ∈ Set.range v ∧
      Nonempty ((pullback ℓ v).obj ((upperShriek ℓ i).obj (constant ℓ H)) ≅
        (constant ℓ D)⟦-(2 * n : ℤ)⟧) := by
  obtain ⟨J, N, _, _, U, D, u, v, i', φ, ψ, hu, hx, sq, hφ, sq', -⟩ :=
    exists_etale_affineSpace i s x
  have : IsLocallyNoetherian 𝔸(N; Spec (.of R)) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(N; Spec (.of R)) ↘ Spec (.of R))
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : IsOpenImmersion v := MorphismProperty.of_isPullback sq ‹_›
  obtain ⟨a⟩ := nonempty_pullback_upperShriek_iso sq.flip (constant ℓ H)
  obtain ⟨b⟩ := nonempty_upperShriek_constant_iso (hR N) sq'
  exact ⟨D, v, Nat.card J, inferInstance, hx,
    ⟨a ≪≫ (upperShriek ℓ i').mapIso (pullbackConstantIso ℓ u) ≪≫ b⟩⟩

/-- Purity for smooth pairs with irreducible closed part. -/
theorem exists_upperShriek_constant_iso [IrreducibleSpace C] : ∃ m : ℤ,
    Nonempty ((upperShriek ℓ i).obj (constant ℓ H) ≅ (constant ℓ C)⟦m⟧) :=
  exists_iso_constant_of_forall_exists fun x ↦ by
    obtain ⟨D, v, n, hv, hx, h⟩ := exists_pullback_upperShriek_constant_iso hR i s x
    exact ⟨D, v, _, hv, hx, h⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
