import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicModules
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ConstantComplex
import Canon.Lemmas.GeometricCanonicalBasis.DerivedSections
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.EtaleSections
import Canon.Lemmas.GeometricCanonicalBasis.Truncation
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence

/-!
# Direct images of the constant sheaf along integral morphisms

Let `X` be a scheme over an algebraically closed field in which `ℓ` is invertible. The sheaf `ℚ̄_ℓ`
has no cohomology in positive degrees over the affine objects of the pro-étale site over which all
étale covers split. Inverse images of such objects along integral morphisms are of the same kind. So
the derived direct image of the constant sheaf along an integral morphism lies in degree zero.

## Main results

* `AdicComplex.isLE_of_forall_isLE_sections`: degrees of a complex and of its derived sections.
* `AdicComplex.isLE_sections_constant`: sections of the constant sheaf.
* `AdicComplex.isLE_pushforward_constant`: direct images along integral morphisms.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory StatementNotions
  StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- A complex of sheaves is exact in one degree if its complexes of sections over the affine schemes
over which all étale covers split are. -/
theorem exactAt_of_forall_exactAt_sections {K : CochainComplex (AdicSheaf ℓ X) ℤ} {n : ℤ}
    (h : ∀ U : X.ProEt, IsAffine U.left → HasEtaleSections Γ(U.left, ⊤) →
      (((AdicSheaf.sections ℓ U).mapHomologicalComplex (.up ℤ)).obj K).ExactAt n) :
    K.ExactAt n := by
  let T := SheafOfModules.toSheaf.{u + 1} (coefficientSheaf ℓ X)
  have hT : PreservesFiniteColimits T :=
    (((Functor.exact_tfae T).out 0 3).1 fun _ hS ↦ shortExact_toSheaf hS :
      _ ∧ PreservesFiniteColimits _).2
  refine ((K.sc n).exact_map_iff_of_faithful T).1 ?_
  refine exact_of_forall_imageSieve_mem fun U y hy ↦ mem_topology_of_forall_affine fun V i hV ↦ ?_
  obtain ⟨W, hW, q, hq, hW'⟩ := exists_affine_hasEtaleSections hV
  refine (Scheme.ProEt.topology X).superset_covering ?_ hq
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact (ShortComplex.ab_exact_iff _).1 (h W hW hW') ((K.X n).val.presheaf.map (q ≫ i).op y)
    ((NatTrans.naturality_apply (T.map (K.sc n).g).hom (q ≫ i).op y).trans
      ((congrArg _ hy).trans (map_zero _)))

section

variable (J : UnitsResolution.{u, u} (ULift.{u} ℤ)) {k : Type u} [Field k] [NeZero (ℓ : k)]
  (p : X ⟶ Spec (.of k))

include p in
/-- Over affine schemes over which all étale covers split the complex of Tate modules is exact in
positive degrees. -/
theorem exactAt_sections_tateSheafComplex {U : X.ProEt} (hU : IsAffine U.left)
    [HasEtaleSections Γ(U.left, ⊤)] {n : ℤ} (hn : 0 < n) :
    (((sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⋙
      (evaluation _ _).obj (op U)).mapHomologicalComplex (.up ℤ)).obj
        (tateSheafComplex ℓ J X)).ExactAt n := by
  obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt hn
  refine (HomologicalComplex.exactAt_iff' _ (n : ℤ) _ (n + 1 + 1) (by simp)
    (by simp [add_assoc])).2 ((ShortComplex.ab_exact_iff _).2 fun y hy ↦ ?_)
  have hd (m : ℤ) (x : (functionPresheaf X (tateFunctor ℓ J m)).obj (op U)) :
      ((tateSheafComplex ℓ J X).d m (m + 1)).hom.app (op U) ((toFunctionSheaf X _).app (op U) x) =
        (toFunctionSheaf X (tateFunctor ℓ J (m + 1))).app (op U)
          ((tateDifferential ℓ J m).app (intAlgebra.obj Γ(U.left, ⊤)) x) := by
    rw [tateSheafComplex_d]
    exact (toFunctionSheaf_naturality _ (op U) x).symm
  have hb (m : ℤ) := bijective_toFunctionSheaf_app (hasWeaklyEtaleDescent_tateFunctor ℓ J m) hU
  obtain ⟨z, rfl⟩ := (hb _).2 y
  have : HasEtaleSections (intAlgebra.obj Γ(U.left, ⊤)) := ‹_›
  obtain ⟨x, rfl⟩ := (exact_uliftFunctor_map (exact_tateComplex (A := intAlgebra.obj Γ(U.left, ⊤)) J
    (isUnit_natCast_functions p U) n) z).1 ((hb _).1 ((hd _ _).symm.trans (hy.trans
      (map_zero _).symm)))
  exact ⟨(toFunctionSheaf X _).app (op U) x, hd _ _⟩

end

namespace AdicComplex

/-- A complex lies in degrees at most `n` if its derived sections over the affine schemes over which
all étale covers split do. -/
theorem isLE_of_forall_isLE_sections {K : AdicComplex ℓ X} {n : ℤ}
    (h : ∀ U : X.ProEt, IsAffine U.left → HasEtaleSections Γ(U.left, ⊤) →
      ((sections ℓ U).obj K).IsLE n) : K.IsLE n := by
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_injective_iso _ K
  refine (plus_isLE_iff _ n).2 fun i hi ↦ ?_
  have h₁ : M.obj.ExactAt i := exactAt_of_forall_exactAt_sections fun U hU hU' ↦ by
    have h₂ := isIso_homologyToRightDerived_app (F := AdicSheaf.sections ℓ U)
      (isAcyclicClass_injective _) hM i
    refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (.of_iso ?_
      (@asIso _ _ _ _ _ h₂))
    exact .of_iso ((plus_isLE_iff _ n).1 (h U hU hU') i hi)
      ((Plus.homologyFunctor AddCommGrpCat.{u + 1} i).mapIso ((sections ℓ U).mapIso e))
  exact .of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 h₁)
    ((Plus.homologyFunctor _ i).mapIso e.symm ≪≫ (homologyFunctorFactors _ i).app M.obj)

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] (p : X ⟶ Spec (.of k))

include p

/-- The constant sheaf has no cohomology in positive degrees over affine schemes over which all
étale covers split. -/
theorem isLE_sections_constant {U : X.ProEt} (hU : IsAffine U.left)
    [HasEtaleSections Γ(U.left, ⊤)] : ((sections ℓ U).obj (constant ℓ X)).IsLE 0 := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨J⟩ := exists_unitsResolution (ULift.{u} ℤ)
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_injective_iso _ (constant ℓ X)
  obtain ⟨x, hx⟩ := exists_tateModule_addOrderOf (ℓ := ℓ) k
  let T := SheafOfModules.toSheaf.{u + 1} (coefficientSheaf ℓ X)
  have hT : PreservesFiniteColimits T :=
    (((Functor.exact_tfae T).out 0 3).1 fun _ hS ↦ shortExact_toSheaf hS :
      _ ∧ PreservesFiniteColimits _).2
  let F := sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⋙
    (evaluation _ _).obj (op U)
  have hF := isAcyclicClass_sections (hasEnoughCovers_affineObjects (X := X)) hU
  let N := T.mapCochainComplexPlus.obj M
  let N' : CochainComplex.Plus (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
    ⟨tateSheafComplex ℓ J X, 0,
      (CochainComplex.isStrictlyGE_iff _ _).2 fun _ ↦ isZero_tateSheafComplex_X ℓ J X⟩
  have h₀ := (isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_constantToTate J p hx)
  let i : Plus.Q.obj N ≅ Plus.Q.obj N' :=
    (T.mapDerivedPlusFactors.app ((HomotopyCategory.Plus.quotient _).obj M)).symm ≪≫
      T.mapDerivedPlus.mapIso e ≪≫ (singlePlusIso T).app _ ≪≫
        (TStructure.t.plus.fullyFaithfulι).preimageIso
          ((singleFunctorIsoCompQ _ 0).app _ ≪≫ @asIso _ _ _ _ _ h₀)
  refine (plus_isLE_iff _ 0).2 fun n hn ↦ ?_
  have h₁ := isIso_homologyToRightDerived_app (F := AdicSheaf.sections ℓ U)
    (isAcyclicClass_injective _) hM n
  have h₂ := isIso_homologyToRightDerived_app hF (K := N) (fun i ↦
    have := hM i
    isCechAcyclic_of_injective_module (M.obj.X i)) n
  have h₃ := isIso_homologyToRightDerived_app hF (K := N')
    (fun i ↦ isCechAcyclic_functionSheaf (hasWeaklyEtaleDescent_tateFunctor ℓ J i)) n
  have h₄ := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (exactAt_sections_tateSheafComplex (ℓ := ℓ) J p hU hn)
  have h₅ := (h₄.of_iso (@asIso _ _ _ _ _ h₃).symm).of_iso
    ((Plus.homologyFunctor _ n).mapIso (F.rightDerivedFunctorPlus.mapIso i))
  have h₆ := IsZero.of_iso (h₅.of_iso (@asIso _ _ _ _ _ h₂)) (@asIso _ _ _ _ _ h₁).symm
  exact h₆.of_iso ((Plus.homologyFunctor _ n).mapIso ((sections ℓ U).mapIso e)).symm

/-- The derived direct image of the constant sheaf along an integral morphism lies in degree
zero. -/
theorem isLE_pushforward_constant (f : Y ⟶ X) [IsIntegralHom f] :
    ((pushforward ℓ f).obj (constant ℓ Y)).IsLE 0 := by
  refine isLE_of_forall_isLE_sections fun U hU _ ↦ ?_
  have : IsIntegralHom (proEtBaseChangeFst f U) := by
    have h : IsPullback (proEtBaseChangeFst f U) ((proEtBaseChange f).obj U).hom U.hom f :=
      .of_hasPullback U.hom f
    exact MorphismProperty.of_isPullback h.flip ‹_›
  let := (proEtBaseChangeFst f U).appTop.hom.toAlgebra
  have : Algebra.IsIntegral Γ(U.left, ⊤) Γ(((proEtBaseChange f).obj U).left, ⊤) :=
    ⟨IsIntegralHom.isIntegral_app (proEtBaseChangeFst f U) ⊤ (isAffineOpen_top _)⟩
  have := hasEtaleSections_of_isIntegral Γ(U.left, ⊤) Γ(((proEtBaseChange f).obj U).left, ⊤)
  have h := isLE_sections_constant (ℓ := ℓ) (f ≫ p) (isAffine_proEtBaseChange f hU)
  refine (plus_isLE_iff _ 0).2 fun i hi ↦ ((plus_isLE_iff _ 0).1 h i hi).of_iso
    ((Plus.homologyFunctor _ i).mapIso (asIso ((restrictSections f (𝟙 _)).app (constant ℓ Y))))

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
