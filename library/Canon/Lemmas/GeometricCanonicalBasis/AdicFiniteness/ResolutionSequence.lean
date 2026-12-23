import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.CohomologyBasis
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FunctorHomology
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.ImageResolution
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.ReductionSequence
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicModules

/-!
# The cohomology of a sheaf of modules and of its resolution

Let `c : X ⟶ S` be an affine morphism, `M` a sheaf of modules over the functions on `X` with values
in a subring of `ℚ̄_ℓ`, and `R` an injective resolution of `M`. Over affine schemes `U` over `S`,
the cohomology of the complex of sections of the direct image of `R` is the cohomology of `M` over
the base change of `X` to `U`: injective sheaves of modules are acyclic on affine schemes.

## Main definitions

* `toResolutionCohomology`: the comparison, as a homomorphism.
* `reductionSequence`: a long exact sequence for the multiplication by a constant `ϖ` on the
  cohomology of `M`, as a sequence for the cohomology of the direct image of the resolution.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Exact

variable {D : Type*} [Category* D] {H H' N : D ⥤ AddCommGrpCat.{u}} (e : H ≅ H') {μ : H ⟶ H}
  {μ' : H' ⟶ H'} (h : e.hom ≫ μ' = μ ≫ e.hom) (T : D)

include h

/-- An isomorphism preserves exactness at the source of an endomorphism. -/
theorem exact_comp_iso_hom {δ : N ⟶ H} (hδ : Function.Exact (δ.app T) (μ.app T)) :
    Function.Exact ((δ ≫ e.hom).app T) (μ'.app T) := by
  have h₁ : Function.Bijective (e.hom.app T) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  intro y
  obtain ⟨x, rfl⟩ := h₁.2 y
  have h₂ : μ'.app T (e.hom.app T x) = e.hom.app T (μ.app T x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h T) x
  rw [h₂, map_eq_zero_iff _ h₁.1, hδ x]
  exact exists_congr fun z ↦ h₁.1.eq_iff.symm

/-- An isomorphism preserves exactness at the target of an endomorphism. -/
theorem exact_comp_iso_inv {ι : H ⟶ N} (hι : Function.Exact (μ.app T) (ι.app T)) :
    Function.Exact (μ'.app T) ((e.inv ≫ ι).app T) := by
  have h₁ : Function.Bijective (e.hom.app T) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  intro y
  obtain ⟨x, rfl⟩ := h₁.2 y
  have h₂ : (e.inv ≫ ι).app T (e.hom.app T x) = ι.app T x :=
    congrArg (ι.app T) (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id T) x)
  have h₃ (z : H.obj T) : μ'.app T (e.hom.app T z) = e.hom.app T (μ.app T z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h T) z
  rw [h₂, hι x]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨e.hom.app T z, by rw [h₃, hz]⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := h₁.2 z
  exact ⟨z, h₁.1 (by rw [← h₃, hz])⟩

omit h in
/-- Isomorphisms preserve exactness in the middle. -/
theorem exact_comp_iso {K K' : D ⥤ AddCommGrpCat.{u}} (e' : K ≅ K') {ι : H ⟶ N} {δ : N ⟶ K}
    (hN : Function.Exact (ι.app T) (δ.app T)) :
    Function.Exact ((e.inv ≫ ι).app T) ((δ ≫ e'.hom).app T) := by
  have h₁ : Function.Surjective (e.inv.app T) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).2
  have h₂ : Function.Injective (e'.hom.app T) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  exact fun x ↦ ((map_eq_zero_iff _ h₂).trans (hN x)).trans
    (h₁.exists (p := fun y ↦ ι.app T y = x))

end Exact

/-- The functor from sheaves of modules to abelian sheaves is exact. -/
theorem preservesHomology_toSheaf {X : Scheme.{u}}
    (A : Sheaf (Scheme.ProEt.topology X) RingCat.{u + 1}) :
    (SheafOfModules.toSheaf.{u + 1} A).PreservesHomology :=
  ((Functor.exact_tfae (SheafOfModules.toSheaf.{u + 1} A)).out 0 2).1 fun _ hS ↦
    shortExact_toSheaf hS

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} (c : X ⟶ S)
  {M : SheafOfModules.{u + 1} (subringSheaf O X)} (R : InjectiveResolution M) (q : ℤ) (U : S.ProEt)

/-- An injective resolution of a sheaf of modules, as a complex of abelian sheaves. -/
abbrev resolutionSheaves :
    CochainComplex.Plus (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
  imageResolution (SheafOfModules.toSheaf.{u + 1} _) R

/-- The presheaves of sections of the resolution. -/
abbrev resolutionPresheaves : CochainComplex (X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ℤ :=
  ((sheafToPresheaf _ _).mapHomologicalComplex (.up ℤ)).obj (resolutionSheaves R).obj

/-- A cocycle of the direct image, as a cocycle over the base change. -/
def cocycleHom : LinearMap.ker (sectionMap U ((resolutionPushforward c R).d q (q + 1))) →+
    (((resolutionPresheaves R).d q (q + 1)).app (op ((proEtBaseChange c).obj U))).hom.ker where
  toFun z := ⟨z.1, z.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A cocycle of the direct image is a coboundary if and only if it is one over the base change. -/
theorem functorClass_cocycleHom_eq_zero_iff
    (z : LinearMap.ker (sectionMap U ((resolutionPushforward c R).d q (q + 1)))) :
    functorClass (resolutionPresheaves R) q _ (cocycleHom c R q U z) = 0 ↔
      cohomologyClass _ q U z = 0 :=
  (functorClass_eq_zero_iff (L := resolutionPresheaves R) (z := cocycleHom c R q U z)
    (sub_add_cancel q 1)).trans (cohomologyClass_eq_zero_iff z).symm

/-- The cohomology of the base changes to schemes over `S`. -/
abbrev resolutionCohomology : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (proEtBaseChange c).op ⋙ (abelianCohomology X q).obj (Plus.Q.obj (resolutionSheaves R))

/-- The class of a cocycle in the cohomology of the base change. -/
def cocycleToCohomology : LinearMap.ker (sectionMap U ((resolutionPushforward c R).d q (q + 1))) →+
    (resolutionCohomology c R q).obj (op U) :=
  (((toAbelianCohomology X q).app (resolutionSheaves R)).app _).hom.comp
    ((functorClass (resolutionPresheaves R) q _).comp (cocycleHom c R q U))

/-- The comparison of the cohomology of the sections with the cohomology of the base change. -/
def toResolutionCohomology : SectionCohomology (resolutionPushforward c R) q U →+
    (resolutionCohomology c R q).obj (op U) :=
  (cohomologyClass (resolutionPushforward c R) q U).toAddMonoidHom.liftOfSurjective
    (surjective_cohomologyClass _ q U) ⟨cocycleToCohomology c R q U, fun z hz ↦
      (congrArg (((toAbelianCohomology X q).app (resolutionSheaves R)).app _).hom
        ((functorClass_cocycleHom_eq_zero_iff c R q U z).2 hz)).trans (map_zero _)⟩

variable {U}

/-- The comparison sends the class of a cocycle to its class. -/
theorem toResolutionCohomology_cohomologyClass
    (z : LinearMap.ker (sectionMap U ((resolutionPushforward c R).d q (q + 1)))) :
    toResolutionCohomology c R q U (cohomologyClass _ q U z) = cocycleToCohomology c R q U z :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

variable {R q} in
/-- The comparison commutes with restriction. -/
theorem toResolutionCohomology_restrict {V : S.ProEt} (g : V ⟶ U)
    (t : SectionCohomology (resolutionPushforward c R) q U) :
    toResolutionCohomology c R q V (cohomologyRestrict _ q g t) =
      (resolutionCohomology c R q).map g.op (toResolutionCohomology c R q U t) := by
  obtain ⟨z, rfl⟩ := surjective_cohomologyClass _ q U t
  rw [cohomologyRestrict_cohomologyClass, toResolutionCohomology_cohomologyClass,
    toResolutionCohomology_cohomologyClass]
  let τ := (toAbelianCohomology X q).app (resolutionSheaves R)
  have h := map_functorClass (L := resolutionPresheaves R) ((proEtBaseChange c).map g).op
    (z := cocycleHom c R q U z) (z' := cocycleHom c R q V (cocycleRestrict _ q g z)) rfl
  exact (congrArg (τ.app _) h.symm).trans (NatTrans.naturality_apply τ _ _)

/-- The comparison is bijective over affine schemes. -/
theorem bijective_toResolutionCohomology [IsAffineHom c] (hU : IsAffine U.left) :
    Function.Bijective (toResolutionCohomology c R q U) := by
  have h := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_toAbelianCohomology_app q
    (K := resolutionSheaves R) (fun i ↦ isCechAcyclic_of_injective_module (R.cochainComplex.X i))
      (isAffine_proEtBaseChange c hU))
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := surjective_cohomologyClass _ q U t
    rw [toResolutionCohomology_cohomologyClass] at ht
    exact (functorClass_cocycleHom_eq_zero_iff c R q U z).1 (h.1 (ht.trans (map_zero _).symm))
  · obtain ⟨y, rfl⟩ := h.2 y
    obtain ⟨z, rfl⟩ := surjective_functorClass y
    exact ⟨cohomologyClass _ q U ⟨z.1, z.2⟩, toResolutionCohomology_cohomologyClass c R q _⟩

/-- The multiplication by a constant on the cohomology of the base changes. -/
abbrev resolutionCohomologyEnd (ϖ : O) : resolutionCohomology c R q ⟶ resolutionCohomology c R q :=
  Functor.whiskerLeft (proEtBaseChange c).op ((abelianCohomology X q).map
    (Plus.Q.map (imageResolutionEnd (constantCenter X ϖ) (SheafOfModules.toSheaf.{u + 1} _) R)))

/-- The comparison commutes with multiplication by constants. -/
theorem resolutionCohomologyEnd_app (ϖ : O)
    (t : SectionCohomology (resolutionPushforward c R) q U) :
    (resolutionCohomologyEnd c R q ϖ).app (op U) (toResolutionCohomology c R q U t) =
      toResolutionCohomology c R q U (ϖ • t) := by
  obtain ⟨z, rfl⟩ := surjective_cohomologyClass _ q U t
  refine Eq.trans ?_ (congrArg (toResolutionCohomology c R q U)
    (map_smul (cohomologyClass _ q U) (constantSubring O (op U) ϖ) z))
  rw [toResolutionCohomology_cohomologyClass, toResolutionCohomology_cohomologyClass]
  let φ := imageResolutionEnd (constantCenter X ϖ) (SheafOfModules.toSheaf.{u + 1} _) R
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((toAbelianCohomology X q).naturality φ)
    (op ((proEtBaseChange c).obj U))) (functorClass (resolutionPresheaves R) q _
      (cocycleHom c R q U z))
  exact h.symm.trans (congrArg (((toAbelianCohomology X q).app (resolutionSheaves R)).app _)
    (homologyMap_functorClass (((sheafToPresheaf _ _).mapHomologicalComplex (.up ℤ)).map φ.hom)
      (z := cocycleHom c R q U z)
      (z' := cocycleHom c R q U (constantSubring O (op U) ϖ • z)) rfl))

variable {q} (M) (ϖ : O)

/-- The cohomology of `M` over the base changes to schemes over `S`. -/
abbrev moduleCohomology (q : ℤ) : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (proEtBaseChange c).op ⋙ (sheafCohomology X q).obj ((SheafOfModules.toSheaf.{u + 1} _).obj M)

/-- The multiplication by a constant on the cohomology of `M`. -/
abbrev moduleCohomologyEnd (q : ℤ) : moduleCohomology c M q ⟶ moduleCohomology c M q :=
  Functor.whiskerLeft (proEtBaseChange c).op ((sheafCohomology X q).map
    ((SheafOfModules.toSheaf.{u + 1} _).map ((constantCenter X ϖ).app M)))

variable {M}

/-- The cohomology of `M` is that of its resolution. -/
theorem exists_iso_resolutionCohomology (q : ℤ) :
    ∃ e : moduleCohomology c M q ≅ resolutionCohomology c R q,
      e.hom ≫ resolutionCohomologyEnd c R q ϖ = moduleCohomologyEnd c M ϖ q ≫ e.hom := by
  have := preservesHomology_toSheaf (subringSheaf O X)
  obtain ⟨e, he⟩ := exists_iso_imageResolution (constantCenter X ϖ) (SheafOfModules.toSheaf _) R
  let F := abelianCohomology X q ⋙ (Functor.whiskeringLeft _ _ _).obj (proEtBaseChange c).op
  exact ⟨F.mapIso e, (F.map_comp _ _).symm.trans ((congrArg F.map he).trans (F.map_comp _ _))⟩

variable [IsAffineHom c] {N N' : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}

/-- A long exact sequence for the multiplication by `ϖ` on the cohomology of `M`, as a sequence for
the direct image of the resolution. -/
def reductionSequence {δ : N ⟶ moduleCohomology c M q} {ι : moduleCohomology c M q ⟶ N'}
    (hδ : ∀ T, Function.Exact (δ.app T) ((moduleCohomologyEnd c M ϖ q).app T))
    (hι : ∀ T, Function.Exact ((moduleCohomologyEnd c M ϖ q).app T) (ι.app T)) :
    ReductionSequence (resolutionPushforward c R) q ϖ N N' where
  H := resolutionCohomology c R q
  toH U := toResolutionCohomology c R q U
  toH_restrict g t := toResolutionCohomology_restrict c g t
  bijective_toH hU := bijective_toResolutionCohomology c R q hU
  δ := δ ≫ (exists_iso_resolutionCohomology c R ϖ q).choose.hom
  ι := (exists_iso_resolutionCohomology c R ϖ q).choose.inv ≫ ι
  μ := resolutionCohomologyEnd c R q ϖ
  μ_toH t := resolutionCohomologyEnd_app c R q ϖ t
  exact_δ _ := exact_comp_iso_hom _ (exists_iso_resolutionCohomology c R ϖ q).choose_spec _ (hδ _)
  exact_ι _ := exact_comp_iso_inv _ (exists_iso_resolutionCohomology c R ϖ q).choose_spec _ (hι _)

/-- Consecutive long exact sequences stay exact in the middle. -/
theorem exact_reductionSequence {δ : N ⟶ moduleCohomology c M q} {ι : moduleCohomology c M q ⟶ N'}
    (hδ : ∀ T, Function.Exact (δ.app T) ((moduleCohomologyEnd c M ϖ q).app T))
    (hι : ∀ T, Function.Exact ((moduleCohomologyEnd c M ϖ q).app T) (ι.app T)) {q' : ℤ}
    {N'' : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}} {δ' : N' ⟶ moduleCohomology c M q'}
    {ι' : moduleCohomology c M q' ⟶ N''}
    (hδ' : ∀ T, Function.Exact (δ'.app T) ((moduleCohomologyEnd c M ϖ q').app T))
    (hι' : ∀ T, Function.Exact ((moduleCohomologyEnd c M ϖ q').app T) (ι'.app T)) {T : S.ProEtᵒᵖ}
    (h : Function.Exact (ι.app T) (δ'.app T)) :
    Function.Exact ((reductionSequence c R ϖ hδ hι).ι.app T)
      ((reductionSequence c R ϖ hδ' hι').δ.app T) :=
  exact_comp_iso _ _ _ h

end ComparisonTheorems.GeometricCanonicalBasis
