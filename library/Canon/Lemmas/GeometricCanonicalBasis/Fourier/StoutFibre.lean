import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Inversion
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.ZeroSection
import Canon.Lemmas.GeometricCanonicalBasis.StoutClosed

/-!
# Stout complexes and complexes with zero integral

Let `X` be a scheme of finite type over a field, let `T` be the affine line over `X` and let `i` be
the zero section. We attach to a complex `M` on `X` the universal complex with zero integral along
`T` that maps to the direct image `i_* M`. We show that it is stout if and only if `M` is stout.

## Main results

* `ConstructibleComplex.isStoutIn_zeroIntegral_iff`: the equivalence.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

section

variable {k : Type u} [Field k] [NoetherianSpace X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
include s

/-- The dimensions of the points of a noetherian scheme of finite type over a field are bounded. -/
theorem exists_pointDim_le : ∃ d, ∀ x : X, pointDim x ≤ d := by
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨d, hd⟩ := Finite.exists_le fun Z : irreducibleComponents X ↦ pointDim Z.2.1.genericPoint
  refine ⟨d, fun x ↦ (pointDim_le s (IsGenericPoint.specializes (isIrreducible_irreducibleComponent
    |>.isGenericPoint_genericPoint isClosed_irreducibleComponent) mem_irreducibleComponent)).trans
      (hd ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩)⟩

/-- Every constructible complex has a shift that satisfies the support condition. -/
theorem exists_supportLE_shift (K : ConstructibleComplex ℓ X) :
    ∃ n : ℕ, supportLE ℓ X (K⟦(n : ℤ)⟧) := by
  obtain ⟨m, hm⟩ := K.property.1
  obtain ⟨d, hd⟩ := exists_pointDim_le s
  refine ⟨(m + d).toNat, supportLE_shift_iff'.2 ((supportLE_iff_forall_isLEAt s K.property).2
    fun x ↦ AdicComplex.IsLEAt.mono (isLE_pullback _ hm) ?_)⟩
  have := hd x
  lia

end

/-- The sections `0` and `1` of the affine line are disjoint. -/
theorem disjoint_range_lineZero : Disjoint (Set.range (lineZero X))
    (Set.range (affinePoint (𝟙 X) 1)) :=
  (isCompl_range_affinePoint 0).disjoint.mono_right (range_subset_of_isUnit (by simp))

namespace ConstructibleComplex

variable (k : Type u) [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] [IsOfFiniteType k X]
  [NoetherianSpace X] [NoetherianSpace (AffineLine X)]

/-- The right adjoint for the line, followed by the inverse image along a section. -/
noncomputable def lineUpperSectionIso {i : X ⟶ AffineLine X} (h : i ≫ AffineLine X ↘ X = 𝟙 X) :
    lineUpper ℓ k X ⋙ pullback ℓ i ≅ shiftFunctor _ (2 : ℤ) :=
  Functor.isoWhiskerRight (lineIso ℓ k X) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((pullback ℓ i).commShiftIso (2 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (pullbackComp ℓ i (AffineLine X ↘ X) ≪≫ pullbackCongr ℓ h ≪≫ pullbackId ℓ) _ ≪≫
    Functor.leftUnitor _

/-- The fibre of `i_* M ⟶ q^! q_! i_* M` is stout among the complexes with zero integral if and only
if `M` is stout. -/
theorem isStoutIn_zeroIntegral_iff {M : ConstructibleComplex ℓ X}
    {J : ConstructibleComplex ℓ (AffineLine X)}
    {p : J ⟶ (restrictConstructible (AdicComplex.pushforward ℓ (lineZero X))).obj M}
    {δ : (lineUpper ℓ k X).obj ((lowerShriek ℓ k (AffineLine X ↘ X)).obj
      ((restrictConstructible (AdicComplex.pushforward ℓ (lineZero X))).obj M)) ⟶ J⟦(1 : ℤ)⟧}
    (hJ : Triangle.mk p ((lineAdj ℓ k X).unit.app _) δ ∈ distTriang _) :
    IsStoutIn (zeroIntegral ℓ k X) (supportLE ℓ _) J ↔ M.obj.IsStout := by
  obtain ⟨s, _, _⟩ := IsOfFiniteType.exists_locallyOfFiniteType (k := k) (S := X)
  have := isTriangulatedClosed₂_supportLE (ℓ := ℓ) (AffineLine X ↘ X ≫ s)
  obtain ⟨h₁⟩ := nonempty_pushforward_lowerShriek_iso (ℓ := ℓ) (k := k) (s := lineZero X)
    (q := AffineLine X ↘ X) (AffineSpace.homOfVector_over _ _)
  rw [← isStoutIn_top_iff]
  refine isStoutIn_fibre_iff (lineAdj ℓ k X) h₁
    (lineUpperSectionIso k (i := affinePoint (𝟙 X) 1) (AffineSpace.homOfVector_over _ _))
    (fun N ↦ ?_)
    (fun _ _ _ _ ↦ supportLE_of_distTriang_lineAdj k) (fun _ ↦ supportLE_shift) (fun N ↦ ?_)
    (fun _ ↦ supportLE_lineUpper_iff k) (exists_supportLE_shift s) (fun h ↦ ?_) hJ
  · exact .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (isZero_pullback_pushforward_of_disjoint _ _ disjoint_range_lineZero.symm N.obj)
  · refine ⟨fun h ↦ supportLE_of_iso
      ((asIso (AdicComplex.pullbackPushforwardAdjunction ℓ (lineZero X)).counit).app N.obj)
      (supportLE_pullback_of_isImmersion (AffineLine X ↘ X ≫ s) (lineZero X) h),
      supportLE_pushforward_of_isClosedImmersion (lineZero X) N.property (AffineLine X ↘ X ≫ s)⟩
  · exact isStoutIn_top_iff.2 ((isStoutIn_top_iff.1 h).pushforward (AffineLine X ↘ X ≫ s)
      (lineZero X))

end ConstructibleComplex

end ComparisonTheorems.GeometricCanonicalBasis
