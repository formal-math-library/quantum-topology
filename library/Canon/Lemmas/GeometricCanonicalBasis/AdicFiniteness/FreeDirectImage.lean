import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.IntegerRing
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Rationalization
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.ScalarExtension
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.SectionCohomology
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicModules
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AffineCover
import Canon.Lemmas.GeometricCanonicalBasis.FreeSheaf
import Canon.Lemmas.GeometricCanonicalBasis.HomologyBasis
import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian

/-!
# Free direct images

Let `c : X ⟶ S` be an affine morphism and `L₀` a lattice in a sheaf `L` of `ℚ̄_ℓ`-modules on `X`. We
compute the higher direct images of `L` by the rationalization of an injective resolution of `L₀`.
They are free if the cohomology modules of the lattice have bases up to torsion.

## Main results

* `exists_isLocalBasis_of_isBasisUpTo`: bases up to torsion of the cohomology of the lattice give
  local bases of the higher direct images.
* `nonempty_iso_free_of_isBasisUpTo`: the higher direct images are free.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A resolution of an object is isomorphic to it in the derived category. -/
theorem nonempty_singleFunctor_iso_of_quasiIso {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {F : C} {K : CochainComplex.Plus C} {K₀ : CochainComplex C ℤ}
    (e : K₀ ≅ (CochainComplex.singleFunctor C 0).obj F) {f : K₀ ⟶ K.obj} (_ : QuasiIso f) :
    Nonempty ((Plus.singleFunctor C 0).obj F ≅ Plus.Q.obj K) :=
  ⟨Plus.ι.preimageIso ((singleFunctorIsoCompQ C 0).app F ≪≫ Q.mapIso e.symm ≪≫ asIso (Q.map f) ≪≫
    (quotientCompQhIso C).symm.app K.obj)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} {X S : Scheme.{u}}

/-- The sections of a sheaf of `ℚ̄_ℓ`-modules as a module over the ring of functions. -/
@[instance_reducible]
def adicSectionsModule (L : AdicSheaf ℓ S) (U : S.ProEtᵒᵖ) :
    Module ((coefficientPresheaf ℓ S).obj U) (L.val.obj U) :=
  inferInstanceAs (Module ((coefficientSheaf ℓ S).obj.obj U) (L.val.obj U))

attribute [local instance] adicSectionsModule

variable (c : X ⟶ S) (M : SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X)) (V : S.ProEt)

/-- The map from the sections of a direct image to those of its rationalization. -/
def rationalizeSections : SectionModule ((modulePushforward _ c).obj M) V
    →ₛₗ[(subringSections (integerRing ℓ E) S (op V)).subtype]
      ((AdicSheaf.pushforward ℓ c).obj ((rationalization E X).obj M)).val.obj (op V) where
  toFun := ((toRationalization E).app M).val.app (op ((proEtBaseChange c).obj V))
  map_add' x y := map_add (((toRationalization E).app M).val.app
    (op ((proEtBaseChange c).obj V))).hom x y
  map_smul' r x := (((toRationalization E).app M).val.app
    (op ((proEtBaseChange c).obj V))).hom.map_smul ((subringSheafMap _ c).hom.app (op V) r) x

variable {M}

/-- The linear map on sections of the direct image of the rationalization of a morphism. -/
def rationalizedMap {M N : SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X)} (f : M ⟶ N)
    (V : S.ProEt) : ((AdicSheaf.pushforward ℓ c).obj ((rationalization E X).obj M)).val.obj (op V)
      →ₗ[(coefficientPresheaf ℓ S).obj (op V)]
        ((AdicSheaf.pushforward ℓ c).obj ((rationalization E X).obj N)).val.obj (op V) :=
  (((AdicSheaf.pushforward ℓ c).map ((rationalization E X).map f)).val.app (op V)).hom

/-- The map to the rationalization is natural. -/
theorem map_rationalizeSections {M N : SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X)}
    (f : M ⟶ N) (V : S.ProEt) (x : SectionModule ((modulePushforward _ c).obj M) V) :
    rationalizedMap c f V (rationalizeSections c M V x) =
      rationalizeSections c N V (sectionMap V ((modulePushforward _ c).map f) x) :=
  (congrArg (fun φ : M ⟶ (SheafOfModules.restrictScalars (subringSheafι _ X)).obj
    ((rationalization E X).obj N) ↦ φ.val.app (op ((proEtBaseChange c).obj V)) x)
      ((toRationalization E).naturality f)).symm

/-- The map to the rationalization commutes with restriction. -/
theorem restrict_rationalizeSections {V W : S.ProEt} (g : W ⟶ V)
    (x : SectionModule ((modulePushforward _ c).obj M) V) :
    ((AdicSheaf.pushforward ℓ c).obj ((rationalization E X).obj M)).val.restrictₛₗ g.op
      (rationalizeSections c M V x) = rationalizeSections c M W (sectionRestrict _ g x) :=
  (PresheafOfModules.naturality_apply ((toRationalization E).app M).val
    ((proEtBaseChange c).map g).op x).symm

variable [FiniteDimensional ℚ_[ℓ] E]

/-- Over an affine object of the base, the sections of the rationalization are an extension of
scalars of the sections of the module, if the module is acyclic on affine objects. -/
theorem isRationalization_rationalizeSections
    (hM : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X) M.val.presheaf)
    (hV : IsAffine ((proEtBaseChange c).obj V).left) : IsRationalization (integerRing ℓ E)
      (constantSection ℓ (op V)) ℓ (rationalizeSections c M V) where
  exists_eq x := exists_eq_constantCombination hM hV x
  exists_smul_eq_zero ha _ h i := smul_eq_zero_of_constantCombination hM hV ha h i

variable (E) {V} in
/-- Functions on an affine scheme are combinations of functions with values in the ring `O`. -/
theorem exists_eq_sum_constantSection (hV : IsAffine V.left)
    (f : (coefficientPresheaf ℓ S).obj (op V)) :
    ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (g : Fin n → subringSections (integerRing ℓ E) S (op V)),
      f = ∑ i, constantSection ℓ (op V) (a i) • (g i).1 := by
  obtain ⟨n, a, g, hg, h⟩ := exists_eq_sum_of_mem_adicFunctions E f.down.2
  let s (i : Fin n) : subringSections (integerRing ℓ E) S (op V) :=
    ⟨⟨⟨g i, fun x ↦ ⟨E, inferInstance, .of_forall fun y ↦ (hg i y).1⟩⟩⟩, hg i⟩
  refine ⟨n, a, s, ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ (h x).trans ?_))⟩
  exact (map_sum (coefficientEval (ℓ := ℓ) V x)
    (fun i ↦ constantSection ℓ (op V) (a i) • (s i).1) Finset.univ).symm

/-- The rationalization of an injective resolution. -/
abbrev rationalizedResolution (R : InjectiveResolution M) : CochainComplex (AdicSheaf ℓ X) ℤ :=
  ((rationalization E X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex

attribute [local instance] HasDerivedCategory.standard

/-- The rationalization of an injective resolution computes the higher direct images. -/
theorem nonempty_homology_iso [IsAffineHom c] (R : InjectiveResolution M) (q : ℤ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ q).obj ((AdicComplex.pushforward ℓ c).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((rationalization E X).obj M))) ≅
        HomologicalComplex.homology (((AdicSheaf.pushforward ℓ c).mapHomologicalComplex (.up ℤ)).obj
          (rationalizedResolution R)) q) := by
  let G := rationalization E X
  have : (AdicSheaf.pushforward ℓ c).IsRightAdjoint :=
    (AdicSheaf.pullbackPushforwardAdjunction ℓ c).isRightAdjoint
  have : CochainComplex.IsStrictlyGE (rationalizedResolution R) 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      G.map_isZero (R.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  let A : CochainComplex.Plus (AdicSheaf ℓ X) := ⟨rationalizedResolution R, 0, this⟩
  have hA i : cechAcyclicModules (affineObjects X) (coefficientSheaf ℓ X) (A.obj.X i) :=
    isCechAcyclic_rationalization (isCechAcyclic_of_injective_module (R.cochainComplex.X i))
  have := isIso_homologyToRightDerived_app (AdicSheaf.isAcyclicClass_pushforward (ℓ := ℓ) c) hA q
  have hR : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map R.ι') := inferInstance
  obtain ⟨e⟩ := nonempty_singleFunctor_iso_of_quasiIso (K := A)
    ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app M) hR
  exact ⟨(Plus.homologyFunctor _ q).mapIso ((AdicComplex.pushforward ℓ c).mapIso e) ≪≫
    (asIso ((homologyToRightDerived (AdicSheaf.pushforward ℓ c) q).app A)).symm⟩

variable [IsAffineHom c] {R : InjectiveResolution M} {q : ℤ} {ϖ : integerRing ℓ E} {r m : ℕ}
  {V : S.ProEt} (hV : IsAffine V.left)
  {y : Fin r → LinearMap.ker (sectionMap V ((resolutionPushforward c R).d q (q + 1)))}
  (hy : IsBasisUpTo (constantSubring _ (op V) ϖ) m fun i ↦ cohomologyClass _ _ _ (y i))

include hV hy

/-- Cocycles whose classes are a basis up to torsion are linearly independent modulo coboundaries
after rationalization. -/
theorem eq_zero_of_isBasisUpTo {b : Fin r → (coefficientPresheaf ℓ S).obj (op V)}
    {w : ((AdicSheaf.pushforward ℓ c).obj
      ((rationalization E X).obj (R.cochainComplex.X (q - 1)))).val.obj (op V)}
    (h : ∑ i, b i • rationalizeSections c _ V (y i).1 =
      rationalizedMap c (R.cochainComplex.d (q - 1) q) V w) : b = 0 := by
  have hX i := isRationalization_rationalizeSections c V
    (isCechAcyclic_of_injective_module (A := affineObjects X) (R.cochainComplex.X i))
    (isAffine_proEtBaseChange c hV)
  have hκ (a : integerRing ℓ E) : (subringSections (integerRing ℓ E) S (op V)).subtype
      (constantSubring _ (op V) a) = constantSection ℓ (op V) a := rfl
  have h₀ := exists_eq_sum_constantSection E hV
  have hd := map_rationalizeSections c (R.cochainComplex.d (q - 1) q) V
  have hℓ : ((ℓ : ℕ) : PadicAlgCl ℓ) ≠ 0 := norm_pos_iff.1 (norm_prime ℓ).1
  refine IsRationalization.eq_zero (I := Fin r) (y := fun i ↦ (y i).1)
    (d₁ := sectionMap V ((modulePushforward _ c).map (R.cochainComplex.d (q - 1) q)))
    (e₁ := rationalizedMap c (R.cochainComplex.d (q - 1) q) V)
    hκ hℓ (ϖ := ϖ) (m := m) h₀ (hX (q - 1)) (hX q) hd (fun b' w' h' ↦ ?_) h
  refine hy.eq_zero b' ?_
  simp only [← map_smul, ← map_sum]
  refine (cohomologyClass_eq_zero_iff _).2 ⟨w', h'.symm.trans ?_⟩
  simp only [Submodule.coe_smul, Submodule.coe_sum]
  rfl

/-- If the classes of some cocycles are a basis up to torsion, then after rationalization every
cocycle is a combination of them plus a coboundary. -/
theorem exists_eq_add_of_isBasisUpTo (hϖ₀ : ϖ ≠ 0) {x : ((AdicSheaf.pushforward ℓ c).obj
      ((rationalization E X).obj (R.cochainComplex.X q))).val.obj (op V)}
    (hx : rationalizedMap c (R.cochainComplex.d q (q + 1)) V x = 0) :
    ∃ (b : Fin r → (coefficientPresheaf ℓ S).obj (op V)) (w : ((AdicSheaf.pushforward ℓ c).obj
      ((rationalization E X).obj (R.cochainComplex.X (q - 1)))).val.obj (op V)),
        x = ∑ i, b i • rationalizeSections c _ V (y i).1 +
          rationalizedMap c (R.cochainComplex.d (q - 1) q) V w := by
  have hX i := isRationalization_rationalizeSections c V
    (isCechAcyclic_of_injective_module (A := affineObjects X) (R.cochainComplex.X i))
    (isAffine_proEtBaseChange c hV)
  have hκ (a : integerRing ℓ E) : (subringSections (integerRing ℓ E) S (op V)).subtype
      (constantSubring _ (op V) a) = constantSection ℓ (op V) a := rfl
  have hℓ : ((ℓ : ℕ) : PadicAlgCl ℓ) ≠ 0 := norm_pos_iff.1 (norm_prime ℓ).1
  refine IsRationalization.exists_eq_add (I := Fin r) (y := fun i ↦ (y i).1)
    (d₁ := sectionMap V ((modulePushforward _ c).map (R.cochainComplex.d (q - 1) q)))
    (e₁ := rationalizedMap c (R.cochainComplex.d (q - 1) q) V)
    (d₂ := sectionMap V ((modulePushforward _ c).map (R.cochainComplex.d q (q + 1))))
    (e₂ := rationalizedMap c (R.cochainComplex.d q (q + 1)) V)
    hκ hℓ (m := m) (hX q) (hX (q + 1)) (map_rationalizeSections c _ V)
    (map_rationalizeSections c _ V) hϖ₀ (fun z hz ↦ ?_) hx
  obtain ⟨b, hb⟩ := hy.exists_eq (cohomologyClass _ _ _ ⟨z, hz⟩)
  simp only [← map_smul, ← map_sum] at hb
  obtain ⟨w, hw⟩ := (cohomologyClass_eq_iff).1 hb
  refine ⟨fun i ↦ constantSubring _ (op V) ϖ ^ m • b i, w, hw.trans ?_⟩
  refine congrArg (· + _) ?_
  simp only [Submodule.coe_smul, Submodule.coe_sum]
  exact Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _)

omit hV hy

/-- A basis up to torsion of the cohomology of the complexes of sections gives a local basis of the
cohomology sheaf. -/
theorem exists_isLocalBasis_of_isBasisUpTo (hϖ₀ : ϖ ≠ 0)
    {v : Fin r → SectionCohomology (resolutionPushforward c R) q (proEtTop S)}
    (hv : ∀ V : S.ProEt, IsAffine V.left → IsBasisUpTo (constantSubring _ (op V) ϖ) m
      fun i ↦ cohomologyRestrict _ q (toProEtTop V) (v i)) :
    ∃ e : Fin r → ((((AdicSheaf.pushforward ℓ c).mapHomologicalComplex (.up ℤ)).obj
      (rationalizedResolution R)).sc' (q - 1) q (q + 1)).homology.val.obj (op (proEtTop S)),
        IsLocalBasis e := by
  choose y hy using fun i ↦ surjective_cohomologyClass _ _ _ (v i)
  have hy' {V : S.ProEt} (g : V ⟶ proEtTop S) (hV : IsAffine V.left) :
      IsBasisUpTo (constantSubring _ (op V) ϖ) m fun i ↦ cohomologyClass _ _ _
        (cocycleRestrict (resolutionPushforward c R) q g (y i)) := by
    obtain rfl : g = toProEtTop V :=
      MorphismProperty.Over.Hom.ext ((Category.comp_id _).symm.trans (Over.w g.hom))
    simpa only [← hy, cohomologyRestrict_cohomologyClass] using hv V hV
  refine exists_isLocalBasis_homology (z := fun i ↦ rationalizeSections c _ _ (y i).1)
    (A := affineObjects S) (fun i ↦ ?_) (fun U P h ↦ ?_) (fun V g hV b w h ↦ ?_)
    fun V g hV x hx ↦ ?_
  · exact (map_rationalizeSections c (R.cochainComplex.d q (q + 1)) _ (y i).1).trans
      ((congrArg (rationalizeSections c _ _) (y i).2).trans (map_zero _))
  · exact mem_topology_of_forall_affine fun V f hV ↦ by
      rw [Sieve.pullback_eq_top_of_mem _ (h V f hV)]
      exact (Scheme.ProEt.topology S).top_mem V
  · refine eq_zero_of_isBasisUpTo c hV (hy' g hV) (w := w) (Eq.trans ?_ h)
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (b i • ·) (restrict_rationalizeSections c g (y i).1).symm
  · obtain ⟨b, w, h⟩ := exists_eq_add_of_isBasisUpTo c hV (hy' g hV) hϖ₀ hx
    refine ⟨b, w, h.trans (congrArg (· + _) ?_)⟩
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (b i • ·) (restrict_rationalizeSections c g (y i).1).symm

/-- The higher direct images of a sheaf are free if the cohomology modules of a lattice in it have a
basis up to torsion. -/
theorem nonempty_iso_free_of_isBasisUpTo {L : AdicSheaf ℓ X}
    (L₀ : AdicLattice (integerRing ℓ E) (ϖ : PadicAlgCl ℓ) L) (R : InjectiveResolution L₀.sheaf)
    (hϖ₀ : ϖ ≠ 0) {v : Fin r → SectionCohomology (resolutionPushforward c R) q (proEtTop S)}
    (hv : ∀ V : S.ProEt, IsAffine V.left → IsBasisUpTo (constantSubring _ (op V) ϖ) m
      fun i ↦ cohomologyRestrict _ q (toProEtTop V) (v i)) :
    Nonempty ((Plus.homologyFunctor _ q).obj ((AdicComplex.pushforward ℓ c).obj
      ((Plus.singleFunctor _ 0).obj L)) ≅ SheafOfModules.free (ULift.{u + 1} (Fin r))) := by
  obtain ⟨e, he⟩ := exists_isLocalBasis_of_isBasisUpTo c hϖ₀ hv
  have hT : IsTerminal (proEtTop S) := IsTerminal.ofUniqueHom toProEtTop fun V g ↦
    MorphismProperty.Over.Hom.ext ((Category.comp_id _).symm.trans (Over.w g.hom))
  obtain ⟨e₁⟩ := IsLocalBasis.nonempty_iso_free hT (he.reindex (Equiv.ulift.{u + 1}))
  obtain ⟨e₂⟩ := nonempty_homology_iso c R q
  obtain ⟨e₃⟩ := L₀.nonempty_iso
  exact ⟨(Plus.homologyFunctor _ q).mapIso ((AdicComplex.pushforward ℓ c).mapIso
    ((Plus.singleFunctor _ 0).mapIso e₃.symm)) ≪≫ e₂ ≪≫
      HomologicalComplex.homologyIsoSc' _ (q - 1) q (q + 1) (by simp) (by simp) ≪≫ e₁⟩

end ComparisonTheorems.GeometricCanonicalBasis
