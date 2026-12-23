import Canon.Lemmas.Algebra.Homology.RowBicomplex
import Canon.Lemmas.GeometricCanonicalBasis.PullbackMonoidal
import Canon.Lemmas.Homology.LeftDerivedMinus
import Canon.FurtherNotions.GeometricCanonicalBasis.InverseImage
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# K-flat resolutions of complexes of sheaves of modules

Let `K` be a complex of sheaves of modules over a sheaf of commutative rings that is bounded above.
As a complex of presheaves of modules it has a resolution `P` by projective presheaves of modules.
The sheaf associated with a projective presheaf of modules is flat. So the sheaves associated with
`P` form a K-flat resolution of `K`. Inverse images of projective presheaves of modules are
projective, hence all inverse images of this resolution are K-flat, too.

## Main results

* `isKFlat_of_preservesHomology`: a complex of flat objects that is bounded above is K-flat.
* `preservesHomology_tensorLeft_sheafification`: the sheaf associated with a projective presheaf of
  modules is flat.
* `AdicSheaf.exists_isKFlat`: a complex of sheaves of `ℚ̄_ℓ`-modules that is bounded above has a
  K-flat resolution all of whose inverse images are K-flat.
* `AdicComplex.exists_isKFlat`: the same for objects of the derived category.
-/

universe v u

open CategoryTheory Limits Opposite MonoidalCategory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Flat

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- A complex of flat objects that is bounded above is K-flat. -/
theorem isKFlat_of_preservesHomology (P : CochainComplex C ℤ) (n : ℤ) [P.IsStrictlyLE n]
    (h : ∀ i, (tensorLeft (P.X i)).PreservesHomology) : P.IsKFlat := by
  intro L _ hL i
  let B := (((curriedTensor C).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj P).obj L
  have hB p q (hp : n < p) : IsZero ((B.X p).X q) :=
    (tensorRight (L.X q)).map_isZero (P.isZero_of_isStrictlyLE n p hp)
  have h₁ : QuasiIso (HomologicalComplex₂.total.map (0 : B ⟶ B) (.up ℤ)) :=
    HomologicalComplex₂.quasiIso_total_map_of_columns (b := n) _ hB hB fun p ↦ ⟨fun q ↦ by
      have h₀ : (B.X p).ExactAt q := (hL q).map (tensorLeft (P.X p))
      exact (quasiIsoAt_iff_exactAt _ _ h₀).2 h₀⟩
  have h₂ : HomologicalComplex₂.total.map (0 : B ⟶ B) (.up ℤ) = 0 := by
    ext : 1
    exact HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ by simp
  have h₃ := h₁.quasiIsoAt i
  rw [quasiIsoAt_iff_isIso_homologyMap, h₂, HomologicalComplex.homologyMap_zero] at h₃
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    ((IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ h₃))

end Flat

section Exact

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian A] [Abelian B]
  [Abelian D]

/-- A functor that is isomorphic to an exact functor is exact. -/
theorem preservesHomology_of_natIso {E E' : A ⥤ B} [E.PreservesZeroMorphisms]
    [E'.PreservesZeroMorphisms] (e : E ≅ E') [E.PreservesHomology] : E'.PreservesHomology :=
  E'.preservesHomology_of_map_exact fun S hS ↦ ShortComplex.exact_of_iso (S.mapNatIso e) (hS.map E)

/-- A functor on a reflective subcategory with exact reflector `L` is exact if its composition with
`L` is exact. -/
theorem preservesHomology_of_comp {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) [IsIso adj.counit]
    [L.Additive] [L.PreservesHomology] (E : B ⥤ D) [E.PreservesZeroMorphisms]
    [(L ⋙ E).PreservesHomology] : E.PreservesHomology := by
  refine E.preservesHomology_of_map_exact fun S hS ↦ ?_
  have := adj.right_adjoint_additive
  let T := S.map G
  let e : T.map L ≅ S := S.mapNatIso (asIso adj.counit)
  let e' : T.map (L ⋙ E) ≅ S.map E := E.mapShortComplex.mapIso e
  refine ShortComplex.exact_of_iso e' ((ShortComplex.exact_iff_isZero_homology _).2 ?_)
  refine IsZero.of_iso (E.map_isZero ?_) (T.mapHomologyIso (L ⋙ E))
  exact ((ShortComplex.exact_iff_isZero_homology _).1
    (ShortComplex.exact_of_iso e.symm hS)).of_iso (T.mapHomologyIso L).symm

end Exact

section Presheaf

variable {C : Type (u + 1)} [Category.{u} C]

/-- The category of presheaves of modules has enough projective objects. -/
theorem enoughProjectives_presheafOfModules (R : Cᵒᵖ ⥤ RingCat.{u + 1}) :
    EnoughProjectives (PresheafOfModules.{u + 1} R) where
  presentation M := by
    obtain ⟨ι, X, π, hπ⟩ := exists_epi_sigma_free M
    have (U : C) : Projective ((PresheafOfModules.free R).obj (uliftYoneda.{u + 1}.obj U)) :=
      ⟨fun f e _ ↦ by
        obtain ⟨x, hx⟩ := PresheafOfModules.surjective_of_epi e (op U) (freeYonedaEquiv f)
        refine ⟨freeYonedaEquiv.symm x, freeYonedaEquiv.injective ?_⟩
        rw [freeYonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hx⟩
    exact ⟨{ p := _, f := π }⟩

variable {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}}
  (P : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)) [Projective P]

/-- The sections of a projective presheaf of modules form flat modules. -/
theorem flat_obj_of_projective (U : Cᵒᵖ) : Module.Flat (R.obj U) (P.obj U) := by
  let π : PresheafOfModules.freeObj (P.presheaf ⋙ forget _) ⟶ P :=
    PresheafOfModules.freeObjDesc (𝟙 _)
  have : Epi π := PresheafOfModules.epi_of_surjective fun V x ↦
    ⟨ModuleCat.freeMk x, ModuleCat.freeDesc_apply _ _⟩
  have h : Module.Flat (R.obj U) ((P.presheaf ⋙ forget _).obj U →₀ R.obj U) := inferInstance
  exact Module.Flat.of_retract (f := h) ((Projective.factorThru (𝟙 P) π).app U).hom (π.app U).hom
    (congrArg (fun f ↦ (f.app U).hom) (Projective.factorThru_comp (𝟙 P) π))

/-- The tensor product with a projective presheaf of modules is exact. -/
theorem preservesFiniteLimits_tensorLeft : PreservesFiniteLimits (tensorLeft P) where
  preservesFiniteLimits _ _ _ := ⟨fun {_} ↦ ⟨fun {_} hc ↦
    ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun U ↦
      have := flat_obj_of_projective P U
      isLimitOfPreserves (tensorLeft (show ModuleCat (R.obj U) from P.obj U))
        (isLimitOfPreserves (PresheafOfModules.evaluation _ U) hc)⟩⟩⟩

attribute [local instance] isMonoidal_inverseImage_W_toPresheaf
  monoidalPreadditive_presheafOfModules sheafOfModulesMonoidalCategory
  moduleSheafificationMonoidal monoidalPreadditive_sheafOfModules additive_moduleSheafification
  enoughProjectives_presheafOfModules

variable {J : GrothendieckTopology C} (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] [HasSheafify J AddCommGrpCat.{u + 1}]

/-- The sheaf associated with a projective presheaf of modules is flat. -/
theorem preservesHomology_tensorLeft_sheafification :
    (tensorLeft ((moduleSheafification hR).obj P)).PreservesHomology := by
  have := preservesFiniteLimits_tensorLeft P
  have := preservesHomology_of_natIso
    (Functor.Monoidal.commTensorLeft (moduleSheafification hR) P).symm
  exact preservesHomology_of_comp (PresheafOfModules.sheafificationAdjunction.{u + 1}
    (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}).obj)) _

/-- A complex of sheaves of modules that is bounded above has a resolution by the sheaves associated
with projective presheaves of modules. -/
theorem exists_quasiIso_sheafification
    (K : CochainComplex (SheafOfModules.{u + 1} (⟨_, hR⟩ : Sheaf J RingCat.{u + 1})) ℤ) (n : ℤ)
    [hK : K.IsStrictlyLE n] :
    ∃ (P : CochainComplex (PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)) ℤ)
      (π : ((moduleSheafification hR).mapHomologicalComplex (.up ℤ)).obj P ⟶ K),
      QuasiIso π ∧ (∀ i, Projective (P.X i)) ∧ P.IsStrictlyLE n := by
  let L := moduleSheafification hR
  let adj := PresheafOfModules.sheafificationAdjunction.{u + 1}
    (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}).obj)
  let G := SheafOfModules.forget.{u + 1} (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}) ⋙
    PresheafOfModules.restrictScalars (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}).obj)
  have : G.Additive := adj.right_adjoint_additive
  obtain ⟨P, p, hp, hP, hn⟩ := CochainComplex.exists_quasiIso_projective
    ((G.mapHomologicalComplex (.up ℤ)).obj K) n
  let ε : (L.mapHomologicalComplex (.up ℤ)).obj ((G.mapHomologicalComplex (.up ℤ)).obj K) ≅ K :=
    HomologicalComplex.Hom.isoOfComponents (fun i ↦ (asIso adj.counit).app (K.X i))
      fun i j _ ↦ (adj.counit.naturality (K.d i j)).symm
  exact ⟨P, (L.mapHomologicalComplex (.up ℤ)).map p ≫ ε.hom, inferInstance, hP, hn⟩

end Presheaf

section Pullback

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {F : C ⥤ D}

attribute [local instance] isRightAdjoint_pushforward in
/-- The inverse image of a projective presheaf of modules is projective. -/
theorem projective_pullback {R : Cᵒᵖ ⥤ RingCat.{u + 1}} {S : Dᵒᵖ ⥤ RingCat.{u + 1}}
    (φ : R ⟶ F.op ⋙ S) (P : PresheafOfModules.{u + 1} R) [Projective P] :
    Projective ((PresheafOfModules.pullback φ).obj P) := by
  have : (PresheafOfModules.pushforward.{u + 1} φ).PreservesEpimorphisms :=
    ⟨fun f _ ↦ PresheafOfModules.epi_of_surjective fun U ↦
      PresheafOfModules.surjective_of_epi f (F.op.obj U)⟩
  exact (PresheafOfModules.pullbackPushforwardAdjunction φ).map_projective P inferInstance

attribute [local instance] isMonoidal_inverseImage_W_toPresheaf
  monoidalPreadditive_presheafOfModules sheafOfModulesMonoidalCategory
  monoidalPreadditive_sheafOfModules

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}} (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  {S : Dᵒᵖ ⥤ CommRingCat.{u + 1}} (hS : Presheaf.IsSheaf K (S ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] [HasSheafify J AddCommGrpCat.{u + 1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] [HasSheafify K AddCommGrpCat.{u + 1}]
  (φ : (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}) ⟶
    (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj ⟨_, hS⟩)

/-- The inverse image of the sheaf associated with a projective presheaf of modules is flat. -/
theorem preservesHomology_tensorLeft_pullback
    (P : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)) [Projective P] :
    (tensorLeft ((SheafOfModules.pullback.{u + 1} φ).obj
      ((moduleSheafification hR).obj P))).PreservesHomology := by
  let ψ : R ⋙ forget₂ CommRingCat RingCat ⟶ F.op ⋙ S ⋙ forget₂ CommRingCat RingCat := φ.hom
  have : (PresheafOfModules.pushforward.{u + 1} φ.hom).IsRightAdjoint :=
    isRightAdjoint_pushforward ψ
  have := projective_pullback ψ P
  let Q := (moduleSheafification hS).obj ((PresheafOfModules.pullback ψ).obj P)
  have : (tensorLeft Q).PreservesHomology := preservesHomology_tensorLeft_sheafification _ hS
  exact preservesHomology_of_natIso (E := tensorLeft Q)
    ((curriedTensor _).mapIso ((SheafOfModules.sheafificationCompPullback φ).symm.app P))

end Pullback

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

attribute [local instance] AdicSheaf.monoidalCategory AdicSheaf.monoidalPreadditive

/-- A complex of sheaves of `ℚ̄_ℓ`-modules that is bounded above has a K-flat resolution all of
whose inverse images are K-flat. -/
theorem AdicSheaf.exists_isKFlat (K : CochainComplex (AdicSheaf ℓ X) ℤ) (n : ℤ)
    [hK : K.IsStrictlyLE n] :
    ∃ (P : CochainComplex (AdicSheaf ℓ X) ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsStrictlyLE n ∧
      P.IsKFlat ∧ ∀ {Y : Scheme.{u}} (f : Y ⟶ X), CochainComplex.IsKFlat
        (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj P) := by
  obtain ⟨P, π, hπ, hP, hn⟩ :=
    exists_quasiIso_sheafification (coefficientSheaf ℓ X).property K n (hK := hK)
  let L := moduleSheafification (coefficientSheaf ℓ X).property
  let Q : CochainComplex (AdicSheaf ℓ X) ℤ := (L.mapHomologicalComplex (.up ℤ)).obj P
  have hQ : Q.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    L.map_isZero (P.isZero_of_isStrictlyLE n i hi)
  refine ⟨Q, π, hπ, hQ, isKFlat_of_preservesHomology Q n fun i ↦
    have := hP i
    preservesHomology_tensorLeft_sheafification (P.X i) (coefficientSheaf ℓ X).property,
    fun f ↦ ?_⟩
  have : CochainComplex.IsStrictlyLE
      (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj Q) n :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      Functor.map_isZero _ (Q.isZero_of_isStrictlyLE n i hi)
  exact isKFlat_of_preservesHomology _ n fun i ↦
    have := hP i
    preservesHomology_tensorLeft_pullback _ _ (coefficientMap ℓ f) (P.X i)

attribute [local instance] HasDerivedCategory.standard

/-- An object of the derived category that is bounded above is represented by a K-flat complex all
of whose inverse images are K-flat. -/
theorem AdicComplex.exists_isKFlat (K : AdicComplex ℓ X) (n : ℤ) [K.obj.IsLE n] :
    ∃ P : CochainComplex (AdicSheaf ℓ X) ℤ, P.IsStrictlyLE n ∧ P.IsKFlat ∧
      (∀ {Y : Scheme.{u}} (f : Y ⟶ X), CochainComplex.IsKFlat
        (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj P)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ K.obj) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := K.obj.exists_iso_Q_obj_of_isLE n
  obtain ⟨P, π, hπ, hn, hP, hf⟩ := AdicSheaf.exists_isKFlat L n
  exact ⟨P, hn, hP, hf, ⟨asIso (DerivedCategory.Q.map π) ≪≫ e.symm⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
