import Canon.Lemmas.GeometricCanonicalBasis.Generation.Devissage
import Canon.Lemmas.GeometricCanonicalBasis.Generation.IntegralConstants
import Canon.Lemmas.GeometricCanonicalBasis.Generation.NormalCover
import Canon.Lemmas.GeometricCanonicalBasis.Generation.OpenPart
import Canon.Lemmas.GeometricCanonicalBasis.Lisse

/-!
# Generation of constructible complexes

Let `X` be a noetherian scheme over an algebraically closed field in which `ℓ` is invertible. The
direct images of the constant sheaf along integral morphisms to `X` generate all constructible
complexes, if we allow triangles, direct summands and approximation. The proof reduces to a lisse
sheaf on an open subscheme, which becomes constant after an integral base change.

## Main results

* `AdicComplex.IsConstructible.prop`: the generation theorem.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open DerivedCategory

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {Z : Scheme.{u}} [IsIntegral Z] {U : Z.Opens} (hU : IsAffineOpen U) [Nonempty U]

include hU in
/-- A complex on an integral scheme that is a lisse sheaf on an affine open subscheme and vanishes
on its complement is built from direct images of the constant sheaf along integral morphisms, after
inverse image along a surjective integral morphism. -/
theorem exists_triangEnvelope_pullback [QuasiSeparatedSpace Z] {D : Scheme.{u}} (i : D ⟶ Z)
    [IsClosedImmersion i] (hi : IsCompl (Set.range i) U) {K : AdicComplex ℓ Z}
    (hK : IsZero ((AdicComplex.pullback ℓ i).obj K)) {F : AdicSheaf ℓ U} (hF : F.IsLisse)
    (e : (AdicComplex.pullback ℓ U.ι).obj K ≅ (Plus.singleFunctor _ 0).obj F) :
    ∃ (Z' : Scheme.{u}) (p : Z' ⟶ Z), IsIntegralHom p ∧ Surjective p ∧
      (integralConstants ℓ Z').triangEnvelope ((AdicComplex.pullback ℓ p).obj K) := by
  obtain ⟨Z', p, j, hp, hs, hj, hr⟩ := exists_integral_cover hU
  refine ⟨Z', p, hp, hs, ?_⟩
  let i' : pullback i p ⟶ Z' := pullback.snd i p
  have hc : IsCompl (Set.range i') (Set.range j) := by
    rw [Scheme.Pullback.range_snd, hr, ← hi.compl_eq, Set.preimage_compl]
    exact isCompl_compl
  have : QuasiSeparatedSpace Z' := quasiSeparatedSpace_of_quasiSeparated p
  have : QuasiCompact j := inferInstance
  have hR := isRecollement (ℓ := ℓ) hc
  let q : Spec _ ⟶ U := IsOpenImmersion.lift U.ι (j ≫ p) <| by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hr.le ⟨z, rfl⟩
  have hq : q ≫ U.ι = j ≫ p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨I, _, ⟨e'⟩⟩ := (hF.pullback q).exists_iso_free
  let M := (Plus.singleFunctor (AdicSheaf ℓ Z') 0).obj (SheafOfModules.free I)
  let f {Y : Scheme.{u}} (g : Y ⟶ Z') : (AdicComplex.pullback ℓ g).obj M ≅
      (Plus.singleFunctor _ 0).obj (SheafOfModules.free I) :=
    (AdicComplex.pullbackSingleIso ℓ g 0).app _ ≪≫
      (Plus.singleFunctor _ 0).mapIso (pullbackFreeIso g I)
  refine hR.prop_of_iso (M := M) ?_ ?_ ?_ ?_
  · refine IsZero.of_iso ((AdicComplex.pullback ℓ (pullback.fst i p)).map_isZero hK) ?_
    exact (AdicComplex.pullbackComp ℓ i' p).app K ≪≫ eqToIso (by rw [pullback.condition]) ≪≫
      ((AdicComplex.pullbackComp ℓ (pullback.fst i p) i).app K).symm
  · refine (AdicComplex.pullbackComp ℓ j p).app K ≪≫ eqToIso (by rw [hq]) ≪≫
      ((AdicComplex.pullbackComp ℓ q U.ι).app K).symm ≪≫ (AdicComplex.pullback ℓ q).mapIso e ≪≫
      (AdicComplex.pullbackSingleIso ℓ q 0).app F ≪≫ (Plus.singleFunctor _ 0).mapIso e' ≪≫
      (f j).symm
  · exact prop_free (ObjectProperty.le_triangEnvelope _ _
      ⟨Z', 𝟙 Z', inferInstance, ⟨((AdicComplex.pushforwardId ℓ).app _).symm⟩⟩) I
  · refine ObjectProperty.prop_of_iso _ ((AdicComplex.pushforward ℓ i').mapIso (f i')).symm ?_
    exact prop_free (P := (integralConstants ℓ Z').triangEnvelope.inverseImage
      (AdicComplex.pushforward ℓ i')) (ObjectProperty.le_triangEnvelope _ _
        ⟨_, i', inferInstance, ⟨Iso.refl _⟩⟩) I

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]

/-- A thick subcategory that is closed under approximation and contains the direct images of the
constant sheaf along integral morphisms contains all constructible complexes. -/
theorem AdicComplex.IsConstructible.prop {X : Scheme.{u}} [IsNoetherian X] (x : X ⟶ Spec (.of k))
    {P : ObjectProperty (AdicComplex ℓ X)} [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hP : IsClosedUnderApproximation Plus.TStructure.t P) (h : integralConstants ℓ X ≤ P)
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) : P K := by
  refine hK.induction P fun {Z D} i k _ _ _ {U} _ {K F} hU hk hK hF ⟨e⟩ ↦ ?_
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated i
  obtain ⟨Z', p, _, _, hM⟩ := exists_triangEnvelope_pullback hU k hk hK hF e
  exact prop_of_triangEnvelope_pullback (i ≫ x) p
    (P := P.inverseImage (AdicComplex.pushforward ℓ i))
    (hP.inverseImage _ fun _ _ _ ↦ inferInstance)
    (fun N hN ↦ h _ (integralConstants_pushforward i hN)) hM

end ComparisonTheorems.GeometricCanonicalBasis
