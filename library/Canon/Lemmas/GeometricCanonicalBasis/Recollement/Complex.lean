import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ClosedSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complement
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.OpenSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Canon.Lemmas.GeometricCanonicalBasis.Truncation

/-!
# Complexes on a closed subscheme and on its open complement

Let `i : Z ⟶ X` be a closed immersion and `j : U ⟶ X` the open complement, a quasi-compact morphism.
We show that the direct image of sheaves along `i` is exact. We define the extension by zero `j_!`,
left adjoint to the inverse image along `j`, and the functor `i^!`, right adjoint to the direct
image along `i`. Every complex `K` on `X` lies in exact triangles `j_! j^* K ⟶ K ⟶ i_* i^* K` and
`i_* i^! K ⟶ K ⟶ R j_* j^* K`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section FullyFaithful

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X) [(AdicSheaf.pushforward ℓ f).Full]
  [(AdicSheaf.pushforward ℓ f).Faithful]

/-- If the direct image of sheaves is fully faithful, then every complex is the inverse image of its
direct image. -/
instance isIso_counit_pullbackPushforwardAdjunction :
    IsIso (AdicComplex.pullbackPushforwardAdjunction ℓ f).counit :=
  (AdicComplex.pullbackPushforwardAdjunction ℓ f).isIso_counit_of_iso
    ((AdicComplex.pushforward ℓ f).isoWhiskerLeft (AdicComplex.pullbackIso ℓ f) ≪≫
      rightDerivedFunctorPlusCompIso _ _ ≪≫ rightDerivedFunctorPlusCongr
        (asIso (AdicSheaf.pullbackPushforwardAdjunction ℓ f).counit) ≪≫ rightDerivedFunctorPlusId _)

instance : (AdicComplex.pushforward ℓ f).Full :=
  (AdicComplex.pullbackPushforwardAdjunction ℓ f).fullyFaithfulROfIsIsoCounit.full

instance : (AdicComplex.pushforward ℓ f).Faithful :=
  (AdicComplex.pullbackPushforwardAdjunction ℓ f).fullyFaithfulROfIsIsoCounit.faithful

end FullyFaithful

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z U : Scheme.{u}}

variable (i : Z ⟶ X) (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j]

section

variable {i j} [QuasiCompact j] (h : IsCompl (Set.range i) (Set.range j))

include h

/-- A morphism of sheaves is an epimorphism if its inverse images on a closed subscheme and on the
open complement are. -/
theorem epi_of_isCompl {F G : AdicSheaf ℓ X} (f : F ⟶ G) [Epi ((AdicSheaf.pullback ℓ i).map f)]
    [Epi ((AdicSheaf.pullback ℓ j).map f)] : Epi f :=
  Preadditive.epi_of_isZero_cokernel f (isZero_of_isCompl h
    ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (AdicSheaf.pullback ℓ i) f))
    ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (AdicSheaf.pullback ℓ j) f)))

/-- The direct image from a closed subscheme with quasi-compact open complement is exact. -/
theorem preservesFiniteColimits_of_isCompl :
    PreservesFiniteColimits (AdicSheaf.pushforward ℓ i) := by
  let adj := AdicSheaf.pullbackPushforwardAdjunction ℓ i
  have := adj.rightAdjoint_preservesLimits
  have : (AdicSheaf.pushforward ℓ i).PreservesEpimorphisms := ⟨fun {F G} f _ ↦ by
    have : Epi ((AdicSheaf.pullback ℓ i).map ((AdicSheaf.pushforward ℓ i).map f)) := by
      have : Epi ((AdicSheaf.pushforward ℓ i ⋙ AdicSheaf.pullback ℓ i).map f ≫ adj.counit.app G) :=
        adj.counit.naturality f ▸ (inferInstance : Epi (adj.counit.app F ≫ f))
      exact (epi_comp_iff_of_isIso _ (adj.counit.app G)).1 this
    have : Epi ((AdicSheaf.pullback ℓ j).map ((AdicSheaf.pushforward ℓ i).map f)) :=
      (isZero_pullback_pushforward h.disjoint _).epi _
    exact epi_of_isCompl h _⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (AdicSheaf.pushforward ℓ i)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- The cohomology of a complex vanishes in the degrees in which the cohomology of its inverse
images on a closed subscheme and on the open complement does. -/
theorem isZero_homology_of_isCompl {K : AdicComplex ℓ X} {n : ℤ}
    (hi : IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj
      ((AdicComplex.pullback ℓ i).obj K)))
    (hj : IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj
      ((AdicComplex.pullback ℓ j).obj K))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj K) :=
  isZero_of_isCompl h (hi.of_iso ((AdicComplex.pullbackHomologyIso ℓ i n).app K).symm)
    (hj.of_iso ((AdicComplex.pullbackHomologyIso ℓ j n).app K).symm)

/-- Complexes on a closed subscheme and on the open complement form a recollement. -/
theorem isRecollement : IsRecollement (AdicComplex.pullbackPushforwardAdjunction ℓ i)
    (AdicComplex.pullbackPushforwardAdjunction ℓ j) where
  full := inferInstance
  faithful := inferInstance
  full' := inferInstance
  faithful' := inferInstance
  isZero_obj M := by
    have := (AdicSheaf.pullbackPushforwardAdjunction ℓ i).rightAdjoint_preservesLimits
    have := preservesFiniteColimits_of_isCompl (ℓ := ℓ) h
    exact (plus_isZero_iff _).2 fun n ↦ (isZero_pullback_pushforward h.disjoint _).of_iso
      ((AdicComplex.pullbackHomologyIso ℓ j n).app _ ≪≫ (AdicSheaf.pullback ℓ j).mapIso
        ((rightDerivedFunctorPlusHomologyIso (AdicSheaf.pushforward ℓ i) n).app M))
  isZero_of_isZero hi hj := (plus_isZero_iff _).2 fun n ↦ isZero_homology_of_isCompl h
    ((DerivedCategory.Plus.homologyFunctor _ n).map_isZero hi)
    ((DerivedCategory.Plus.homologyFunctor _ n).map_isZero hj)

end

section Open

variable [QuasiCompact j]

instance : (AdicComplex.pullback ℓ j).IsRightAdjoint := by
  obtain ⟨Z, i, _, h⟩ := exists_isCompl_range j
  exact (isRecollement h).isRightAdjoint

namespace AdicComplex

variable (ℓ)

/-- The extension by zero of complexes on an open subscheme. -/
noncomputable def extendByZero : AdicComplex ℓ U ⥤ AdicComplex ℓ X := (pullback ℓ j).leftAdjoint

/-- The extension by zero is left adjoint to the inverse image. -/
noncomputable def extendByZeroAdjunction : extendByZero ℓ j ⊣ pullback ℓ j :=
  Adjunction.ofIsRightAdjoint _

/-- The extension by zero commutes with shifts. -/
noncomputable instance : (extendByZero ℓ j).CommShift ℤ :=
  (extendByZeroAdjunction ℓ j).leftAdjointCommShift ℤ

instance : (extendByZeroAdjunction ℓ j).CommShift ℤ := Adjunction.commShift_of_rightAdjoint _ ℤ

/-- The extension by zero is triangulated. -/
instance : (extendByZero ℓ j).IsTriangulated :=
  (extendByZeroAdjunction ℓ j).isTriangulated_leftAdjoint

/-- The extension by zero is fully faithful. -/
noncomputable def fullyFaithfulExtendByZero : (extendByZero ℓ j).FullyFaithful :=
  (Adjunction.Triple.mk (extendByZeroAdjunction ℓ j)
    (pullbackPushforwardAdjunction ℓ j)).fullyFaithfulEquiv.symm (.ofFullyFaithful _)

instance : (extendByZero ℓ j).Full := (fullyFaithfulExtendByZero ℓ j).full

instance : (extendByZero ℓ j).Faithful := (fullyFaithfulExtendByZero ℓ j).faithful

end AdicComplex

end Open

instance [IsLocallyNoetherian X] : (AdicComplex.pushforward ℓ i).IsLeftAdjoint := by
  obtain ⟨V, h⟩ := exists_isCompl_range_ι i
  exact (isRecollement h).isLeftAdjoint

namespace AdicComplex

section Closed

variable (ℓ) (f : Z ⟶ X) [(pushforward ℓ f).IsLeftAdjoint]

/-- The right adjoint of the derived direct image, if there is one. It exists for closed immersions
into locally Noetherian schemes. -/
noncomputable def upperShriek : AdicComplex ℓ X ⥤ AdicComplex ℓ Z := (pushforward ℓ f).rightAdjoint

/-- The derived direct image is left adjoint to `upperShriek`. -/
noncomputable def upperShriekAdjunction : pushforward ℓ f ⊣ upperShriek ℓ f :=
  Adjunction.ofIsLeftAdjoint _

/-- The right adjoint of the derived direct image commutes with shifts. -/
noncomputable instance : (upperShriek ℓ f).CommShift ℤ :=
  (upperShriekAdjunction ℓ f).rightAdjointCommShift ℤ

instance : (upperShriekAdjunction ℓ f).CommShift ℤ := Adjunction.commShift_of_leftAdjoint _ ℤ

/-- The right adjoint of the derived direct image is triangulated. -/
instance : (upperShriek ℓ f).IsTriangulated :=
  (upperShriekAdjunction ℓ f).isTriangulated_rightAdjoint

end Closed

variable {i j} [QuasiCompact j] (h : IsCompl (Set.range i) (Set.range j)) (K : AdicComplex ℓ X)

include h

/-- The exact triangle of the extension by zero. -/
theorem exists_triangle_extendByZero :
    ∃ δ, Triangle.mk ((extendByZeroAdjunction ℓ j).counit.app K)
      ((pullbackPushforwardAdjunction ℓ i).unit.app K) δ ∈ distTriang (AdicComplex ℓ X) :=
  (isRecollement h).exists_triangle_counit _ K

/-- The exact triangle of the right adjoint of the direct image from a closed subscheme. -/
theorem exists_triangle_upperShriek [(pushforward ℓ i).IsLeftAdjoint] :
    ∃ δ, Triangle.mk ((upperShriekAdjunction ℓ i).counit.app K)
      ((pullbackPushforwardAdjunction ℓ j).unit.app K) δ ∈ distTriang (AdicComplex ℓ X) :=
  (isRecollement h).exists_triangle_unit _ K

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
