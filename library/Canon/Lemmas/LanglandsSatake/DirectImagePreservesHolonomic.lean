import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageAssembly
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageChartSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic

/-!
# Direct images keep holonomic complexes

For a map of smooth schemes with quasi-compact source and separated target the direct image of a
bounded complex of D-modules with holonomic cohomology is one. On a chart `A` of the source over a
chart `V` of the target a holonomic module has a finite resolution by summands of free modules,
whose tensor products with the transfer bimodule are acyclic for direct image along the affine map
`A ⟶ Y`; the direct image is then a complex of quasi-coherent modules determined on `V`, where its
cohomology has small characteristic varieties.

## Main results

* `LanglandsSatake.holonomicComplexes_directImage`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace Opposite
  ClassicalLanglands

namespace LanglandsSatake

-- one path to the instances on the integers and on sheaves, as in the files imported here, so that
-- the kernel compares complexes without unfolding them
attribute [local instance high] SemilatticeInf.toPartialOrder Lattice.toSemilatticeInf
  instLatticeInt TopologicalSpace.Opens.instPartialOrder sheafToPresheaf_isRightAdjoint
attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts

/-- A functor's image of a resolution of an object resolves the image of the object. -/
theorem quasiIso_map_comp_singleMap {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {P : CochainComplex C ℤ} {M : C}
    (ε : P ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)
    (h : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M).hom) :=
  quasiIso_comp _ _

/-- Over `U` the tensor product of a resolution of `K` is any complex isomorphic in the derived
category to the derived tensor product with `K`. -/
theorem nonempty_iso_restrict_of_tensorComplex_iso {Z : Scheme.{u}} {k : Type u} [Field k]
    {S R : Sheaf (Opens.grothendieckTopology Z.toTopCat) RingCat.{u}}
    (α : constRing Z.toTopCat k ⟶ R.obj) (T : RelativeBimodule (𝟙 Z.toTopCat) S.obj R.obj)
    (U : Z.Opens)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (restrictSheafRing U S))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
    {F : CochainComplex (SheafOfModules.{u} R) ℤ} {M : SheafOfModules.{u} R}
    (ε : F ⟶ (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M)
    (b : ℤ) [F.IsStrictlyLE b]
    (hε : QuasiIso (((restrictModules U R).mapHomologicalComplex (ComplexShape.up ℤ)).map ε))
    (hF : ∀ p, ∃ (m : ℕ) (_ : HasBiproduct fun _ : Fin m => SheafOfModules.freeOn R U),
      Nonempty (Retract (F.X p) (⨁ fun _ : Fin m => SheafOfModules.freeOn R U)))
    {I : CochainComplex (SheafOfModules.{u} S) ℤ}
    (e : DerivedCategory.Q.obj ((RelativeBimodule.tensorComplex α T).obj
      ((HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M)) ≅
      DerivedCategory.Q.obj I) :
    Nonempty (DerivedCategory.Q.obj (((restrictModules U S).mapHomologicalComplex _).obj
        ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj F)) ≅
      DerivedCategory.Q.obj (((restrictModules U S).mapHomologicalComplex _).obj I)) := by
  obtain ⟨e₀⟩ :=
    @RelativeBimodule.nonempty_iso_restrict_tensorComplex _ k _ _ _ α T U ‹_› _ _ ε b _ hε hF
  exact ⟨e₀ ≪≫ ((restrictModules U S).mapDerivedCategoryFactors.app _).symm ≪≫
    (restrictModules U S).mapDerivedCategory.mapIso e ≪≫
      (restrictModules U S).mapDerivedCategoryFactors.app I⟩

section Chart

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) (hn : V ≤ dimensionLocus Y n)
  {A : X.left.Opens} (hA : IsAffineOpen A) {d : ℕ}
  (cA : CoordinateSystem k Γ(X.left, A) (Fin d)) (hd : A ≤ dimensionLocus X d)
  (hAV : A ≤ f.left ⁻¹ᵁ V)

/-- The ring `f⁻¹D_Y` on the source. -/
abbrev sourceRing : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u} :=
  inverseImageRing f.left.base (differentialOperatorSheaf Y).obj

variable (A) in
/-- The restriction of `f⁻¹D_Y` to `A`, on the scheme `A`. -/
def chartRing : Sheaf (Opens.grothendieckTopology A.toScheme) RingCat.{u} :=
  restrictSheafRing A (sourceRing f)

variable (A) in
/-- The map `D_Y → g_* (f⁻¹D_Y|A)` for the composite `g` of the inclusion of `A` with `f`. -/
def chartRingMap : differentialOperatorSheaf Y ⟶
    ((Opens.map (A.ι ≫ f.left).base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology A.toScheme)).obj
      (chartRing f A) :=
  operatorsToPushforward f ≫ ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology X.left)).map
      (directImageRingMap A (sourceRing f))

variable (A) in
/-- The direct image from a chart of the restriction is the direct image of the extension. -/
def chartPushforwardIso :
    restrictModules A (sourceRing f) ⋙ directImageModules A (sourceRing f) ⋙ pushforwardModules f ≅
      extendFromOpen A (sourceRing f) ⋙ pushforwardModules f :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictDirectImageIso A (sourceRing f)) (pushforwardModules f)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
variable (A) in
/-- Direct image to `Y` from an affine chart is exact on modules with split sections. -/
theorem isAcyclicClass_chartPushforward [IsAffineHom (A.ι ≫ f.left)] :
    (directImageModules A (sourceRing f) ⋙ pushforwardModules f).IsAcyclicClass
      (HasSplitSections (X := A.toScheme) (A.ι ≫ f.left)) := by
  have h := isAcyclicClass_pushforward_splitsOnAffines (A.ι ≫ f.left) (chartRingMap f A)
  exact h

include hV c hn hA cA hd hAV in
/-- The homology of the image on `Y` of a complex of chart summands resolving a holonomic module
on a chart is holonomic. -/
theorem isHolonomicDModule_homology_chartImage [Y.left.IsSeparated]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (P : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] (hP : ∀ p, IsChartSummand A (P.X p))
    (ε : P ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)
    (hε : QuasiIso (((LanglandsStatement.sectionsAt A).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ε))
    [(chartImage f A).Additive] (p : ℤ) :
    IsHolonomicDModule
      ((((chartImage f A).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology p) := by
  classical
  let C := ((chartImage f A).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hC : ∀ q, isQuasicoherentDModule Y (C.X q) := fun q => by
    obtain ⟨m, ⟨r⟩⟩ := hP q
    exact isQuasicoherentDModule_chartImage f hV c hn hA cA hd hAV r
  have hH : isQuasicoherentDModule Y (C.homology p) := isQuasicoherentDModule_homology C hC p
  refine isHolonomicDModule_of_injective_restriction hH (W := V) (fun U hU => ?_) (fun U hU => ?_)
    fun x hx => ?_
  · exact isCompact_inf_of_smooth hU V
  · exact injective_map_homology C hC hU (hU.inf hV) inf_le_left
      (fun q => bijective_map_chartImage f hAV (P.X q) U) p
  refine ⟨⟨V, hV⟩, n, c, hx, ?_⟩
  let := chartLeftModule f hAV
  let := chartRightModule f (A := A)
  have := smulCommClass_chartSections f hAV
  let N : CochainComplex (ModuleCat.{u} (differentialOperatorsOn X A)) ℤ :=
    ((LanglandsStatement.sectionsAt A).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have : N.IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      (LanglandsStatement.sectionsAt A).map_isZero (P.isZero_of_isStrictlyLE b i hi)
  have : ∀ q, Projective (N.X q) := fun q => by
    obtain ⟨m, ⟨r⟩⟩ := hP q
    have := projective_sectionsAt_sumFreeOn (X := X) A (m := m)
    exact (r.map (LanglandsStatement.sectionsAt A)).projective
  let ε' : N ⟶ (HomologicalComplex.single (ModuleCat.{u} (differentialOperatorsOn X A))
      (ComplexShape.up ℤ) 0).obj (dSections M A) :=
    ((LanglandsStatement.sectionsAt A).mapHomologicalComplex (ComplexShape.up ℤ)).map ε ≫
      ((HomologicalComplex.singleMapHomologicalComplex (LanglandsStatement.sectionsAt A)
        (ComplexShape.up ℤ) 0).app M).hom
  have : QuasiIso ε' := quasiIso_map_comp_singleMap (LanglandsStatement.sectionsAt A) ε hε
  let := Module.compHom (dSections M A) (algebraMap k (differentialOperatorsOn X A))
  have : IsScalarTower k (differentialOperatorsOn X A) (dSections M A) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := smooth_sections (X := X) hA
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k Γ(X.left, A)).out
  have hg : Algebra.adjoin k (Set.range (Subtype.val : s → Γ(X.left, A))) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  have hdim : (differentialFrameOn X hA cA).HasCharDimLE (dSections M A) d := (isHolonomicDModule_iff.1 hM).2 ⟨A, hA⟩ d cA
  have h := hasCharDimLE_homology_chartTensor f hV c hn hA cA hd hAV N b ε' hg
    (hdim.hasGrowth (differentialFrameOn_coeff_algebraMap hA cA) hg) p
  obtain ⟨e₁⟩ := nonempty_homology_chartImage_sections_iso f hAV P hP p
  obtain ⟨e₂⟩ := nonempty_homology_sections_iso C hC hV p
  have := isNoetherianRing_sections (X := Y) hV
  let e : dSections (C.homology p) V ≅ _ := (e₁ ≪≫ e₂).symm
  exact h.of_injective e.hom.hom (ModuleCat.mono_iff_injective _ |>.1 inferInstance)

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hV c hn hA cA hd hAV in
/-- **The direct image of a holonomic module from a chart** is bounded with holonomic
cohomology. -/
theorem boundedHomologyIn_pushforward_extendComplex [Y.left.IsSeparated]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (sourceRing f))]
    (I : CochainComplex (SheafOfModules.{u} (sourceRing f)) ℤ) [I.IsKInjective]
    (e : DerivedCategory.Q.obj ((RelativeBimodule.tensorComplex (constantsHom X)
        (transferBimoduleLeft f)).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) ≅ DerivedCategory.Q.obj I) :
    DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y))
      ((derivedPushforwardModules f).obj (DerivedCategory.Q.obj (extendComplex A I))) := by
  classical
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing A (sourceRing f)))
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing A (sourceRing f))
  have : IsAffine A.toScheme := hA
  have : IsAffineHom ((A.ι ≫ f.left) ≫ Y.hom) := isAffineHom_of_isAffine _
  have : IsSeparated Y.hom := IsSeparated.of_comp Y.hom (terminal.from _)
  have : IsAffineHom (A.ι ≫ f.left) := IsAffineHom.of_comp (A.ι ≫ f.left) Y.hom
  obtain ⟨P, ε, hGE, hLE, hP, hres, hsec⟩ :=
    exists_chartResolution_of_isCoherentDModule hA cA hM.1
  let r : CochainComplex (SheafOfModules.{u} (sourceRing f)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing A (sourceRing f))) ℤ :=
    (restrictModules A (sourceRing f)).mapHomologicalComplex (ComplexShape.up ℤ)
  let G := directImageModules A (sourceRing f) ⋙ pushforwardModules f
  have hGadd : G.Additive := ⟨fun {M N φ ψ} => rfl⟩
  let K' := r.obj
    (((transferBimoduleLeft f).sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  have : K'.IsStrictlyGE (-((d + 1 : ℕ) : ℤ)) := inferInstance
  obtain ⟨e₁⟩ : Nonempty (DerivedCategory.Q.obj K' ≅ DerivedCategory.Q.obj (r.obj I)) :=
    @nonempty_iso_restrict_of_tensorComplex_iso X.left k _ _ _
      (constantsHom X) (transferBimoduleLeft f) A _ _ _ _ ε 0 _ hres (fun p => by
        obtain ⟨m, hm⟩ := hP p
        exact ⟨m, inferInstance, hm⟩) I e
  -- replace `K'` by injectives
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective
    ⟨K', -((d + 1 : ℕ) : ℤ), inferInstance⟩ (-((d + 1 : ℕ) : ℤ))
  let J := ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj
  have hJ : J.IsStrictlyGE (-((d + 1 : ℕ) : ℤ)) :=
    have := hL
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 this
  have hinj : ∀ q, Injective (J.X q) := fun q => (L.obj.X q).property
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J (-((d + 1 : ℕ) : ℤ))
  have : QuasiIso i.hom := hi
  have hsplit : ∀ q, HasSplitSections (A.ι ≫ f.left) (K'.X q) := fun q => by
    obtain ⟨m, ⟨t⟩⟩ := hP q
    exact hasSplitSections_chartTensor f hV c hn hA cA hd hAV _ t
  have hacl := isAcyclicClass_chartPushforward f A
  have : PreservesFiniteLimits (pushforwardModules f) :=
    have : PreservesLimitsOfSize.{0, 0} (pushforwardModules f) :=
      (inverseImageModulesAdjunction f.left.base
        (differentialOperatorSheaf Y)).rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteLimits G := comp_preservesFiniteLimits _ _
  have : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom) :=
    hacl.quasiIso_map i.hom (-((d + 1 : ℕ) : ℤ)) (-((d + 1 : ℕ) : ℤ)) hsplit
      fun q => hacl.of_injective _
  have : (r.obj I).IsKInjective := isKInjective_restrictModules A (sourceRing f) I
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing A (sourceRing f))
  obtain ⟨a₁⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj G
    (X := DerivedCategory.Q.obj K') (asIso (DerivedCategory.Q.map i.hom))
  obtain ⟨a₂⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj G e₁
  -- the extension of `I` is K-injective
  have : (extendComplex A I).IsKInjective := by
    have := CategoryTheory.Adjunction.isKInjective_mapHomologicalComplex_obj
      (restrictModulesAdjunction A (sourceRing f)) (r.obj I)
    exact CochainComplex.isKInjective_of_iso (show ((directImageModules A
      (sourceRing f)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (r.obj I) ≅ extendComplex A I from
        HomologicalComplex.Hom.isoOfComponents
          (fun q => (restrictDirectImageIso A (sourceRing f)).app (I.X q))
          fun q q' _ => ((restrictDirectImageIso A (sourceRing f)).hom.naturality (I.d q q')).symm)
  have := isLeftAdjoint_Qh_sheafOfModules (sourceRing f)
  obtain ⟨a₀⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj (pushforwardModules f)
    (X := DerivedCategory.Q.obj (extendComplex A I)) (I := extendComplex A I) (Iso.refl _)
  let η := chartPushforwardIso f A
  have a₃ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (r.obj I) ≅
      ((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (extendComplex A I) :=
    HomologicalComplex.Hom.isoOfComponents (fun q => η.app (I.X q))
      fun q q' _ => (η.hom.naturality (I.d q q')).symm
  have hcim : (chartImage f A).Additive := ⟨fun {M N φ ψ} => by
    show (pushforwardModules f).map ((extendFromOpen A _).map
      ((transferBimoduleLeft f).sheafTensorOnSheaves.map (φ + ψ))) = _
    rw [Functor.map_add, Functor.map_add, Functor.map_add]
    rfl⟩
  let C := ((chartImage f A).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have a₄ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ≅ C :=
    HomologicalComplex.Hom.isoOfComponents
      (fun q => η.app ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (P.X q)))
      fun q q' _ => (η.hom.naturality
        ((transferBimoduleLeft f).sheafTensorOnSheaves.map (P.d q q'))).symm
  have b₀ : DerivedCategory.Q.obj C ≅
      (derivedPushforwardModules f).obj (DerivedCategory.Q.obj (extendComplex A I)) :=
    (DerivedCategory.Q.mapIso a₄).symm ≪≫
      asIso (DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)) ≪≫
        a₁.symm ≪≫ a₂ ≪≫ DerivedCategory.Q.mapIso a₃ ≪≫ a₀.symm
  refine ObjectProperty.prop_of_iso _ b₀ ⟨⟨⟨-((d + 1 : ℕ) : ℤ), ?_⟩, 0, ?_⟩, fun p => ?_⟩
  · exact (DerivedCategory.isGE_Q_obj_iff C _).2 inferInstance
  · exact (DerivedCategory.isLE_Q_obj_iff C _).2 inferInstance
  · exact (IsHolonomicDModule (X := Y)).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors _ p).app C).symm
      (isHolonomicDModule_homology_chartImage f hV c hn hA cA hd hAV hM P 0 hP ε hsec p)

end Chart

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [Y.left.IsSeparated] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **Direct images keep bounded complexes with holonomic cohomology**, for a quasi-compact
smooth source and a separated smooth target. -/
theorem holonomicComplexes_directImage
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hM : holonomicComplexes X M) : holonomicComplexes Y ((directImage f).obj M) :=
  holonomicComplexes_directImage_of_chart f
    (fun _ hN I _ e _ hV _ c hn _ hA _ cA hd hAV =>
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
      boundedHomologyIn_pushforward_extendComplex f hV c hn hA cA hd hAV hN I e) M hM

end LanglandsSatake

end
