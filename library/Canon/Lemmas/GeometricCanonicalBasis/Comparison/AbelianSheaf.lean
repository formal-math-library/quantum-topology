import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ConstantComplex
import Canon.Lemmas.GeometricCanonicalBasis.ConstantUnitSheaf
import Canon.Lemmas.GeometricCanonicalBasis.DerivedSections

/-!
# Direct images of sheaves of abelian groups on the pro-étale site

We define the direct image of sheaves of abelian groups along a morphism of schemes `f : Y ⟶ X` and
compare it with the direct image of sheaves of `ℚ̄_ℓ`-modules. A functor `F` on rings gives a sheaf
on `X` and a sheaf on `Y`, and the first one maps to the direct image of the second one. So does the
resolution of the constant sheaf by Tate modules.

## Main definitions

* `AbelianSheaf.pushforward`: the direct image.
* `AbelianSheaf.restrict`: the restriction of sections of a direct image.
* `functionSheafMap`: the map to the direct image for the sheaf that a functor on rings gives.
* `tateSheafComplexMap`: the map to the direct image for the resolution of the constant sheaf.

## Main results

* `constantToTate_comp_tateSheafComplexMap`: this map extends the map of the constant sheaves.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AddCommGroup StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The category of sheaves of abelian groups on the pro-étale site of a scheme. -/
abbrev AbelianSheaf (X : Scheme.{u}) := Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}

namespace AbelianSheaf

/-- The direct image of sheaves of abelian groups. -/
def pushforward : AbelianSheaf Y ⥤ AbelianSheaf X :=
  (proEtBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1} (Scheme.ProEt.topology X)
    (Scheme.ProEt.topology Y)

instance : (pushforward f).Additive where
  map_add := rfl

/-- The sections of sheaves of abelian groups over an object of the pro-étale site. -/
abbrev sections (U : X.ProEt) : AbelianSheaf X ⥤ AddCommGrpCat.{u + 1} :=
  (sheafSections (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).obj (op U)

variable {f} {U : X.ProEt} {V : Y.ProEt} (v : V ⟶ (proEtBaseChange f).obj U)

/-- The restriction of sections of a direct image. -/
def restrict : pushforward f ⋙ sections U ⟶ sections V :=
  (sheafSections (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map v.op

instance : (sections U).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (sections U) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))

instance : PreservesAcyclic (pushforward f) (sections U) :=
  preservesAcyclic_of_isAcyclicClass (isAcyclicClass_sections hasEnoughCovers_top trivial)
    fun I _ ↦ (isCechAcyclic_of_injective I).comp (G := proEtBaseChange f) (B := ⊤)
      fun _ _ ↦ trivial

end AbelianSheaf

namespace AdicSheaf

variable (ℓ X) in
/-- The underlying sheaves of abelian groups of sheaves of `ℚ̄_ℓ`-modules. -/
abbrev toAbelian : AdicSheaf ℓ X ⥤ AbelianSheaf X := SheafOfModules.toSheaf _

instance : PreservesFiniteColimits (toAbelian ℓ X) :=
  (((Functor.exact_tfae (toAbelian ℓ X)).out 0 3).1 fun _ hS ↦ shortExact_toSheaf hS :
    _ ∧ PreservesFiniteColimits _).2

instance (U : X.ProEt) : PreservesAcyclic (toAbelian ℓ X) (AbelianSheaf.sections U) :=
  preservesAcyclic_of_isAcyclicClass (isAcyclicClass_sections hasEnoughCovers_top trivial)
    fun I _ ↦ isCechAcyclic_of_injective_module I

variable (ℓ) in
/-- Direct images of sheaves of modules and of their underlying sheaves of abelian groups. -/
def pushforwardToAbelian : AdicSheaf.pushforward ℓ f ⋙ toAbelian ℓ X ≅
    toAbelian ℓ Y ⋙ AbelianSheaf.pushforward f :=
  Iso.refl _

end AdicSheaf

section FunctionSheaf

variable (F : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1})

/-- The map to the direct image for the presheaf that a functor on rings gives. -/
def functionPresheafMap : functionPresheaf X F ⟶ (proEtBaseChange f).op ⋙ functionPresheaf Y F where
  app U := F.map (intAlgebra.map (proEtBaseChangeFst f U.unop).appTop)
  naturality U V g := by
    refine (F.map_comp _ _).symm.trans ((congrArg F.map ?_).trans (F.map_comp _ _))
    refine (intAlgebra.map_comp _ _).symm.trans ((congrArg intAlgebra.map ?_).trans
      (intAlgebra.map_comp _ _))
    exact (Scheme.Hom.comp_appTop _ _).symm.trans ((congrArg Scheme.Hom.appTop
      (isPullback_proEtBaseChangeFst f g.unop).w.symm).trans (Scheme.Hom.comp_appTop _ _))

/-- The map to the direct image for the sheaf that a functor on rings gives. -/
def functionSheafMap : (functionSheaf X).obj F ⟶
    (AbelianSheaf.pushforward f).obj ((functionSheaf Y).obj F) :=
  ⟨sheafifyLift _ (functionPresheafMap f F ≫
    (proEtBaseChange f).op.whiskerLeft (toFunctionSheaf Y F))
      ((AbelianSheaf.pushforward f).obj ((functionSheaf Y).obj F)).property⟩

/-- On a section that comes from the presheaf, the map to the direct image is the pullback of
functions along the base change. -/
lemma functionSheafMap_app (U : X.ProEt) (x : (functionPresheaf X F).obj (op U)) :
    (functionSheafMap f F).hom.app (op U) ((toFunctionSheaf X F).app (op U) x) =
      (toFunctionSheaf Y F).app (op ((proEtBaseChange f).obj U))
        (F.map (intAlgebra.map (proEtBaseChangeFst f U).appTop) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift _ _ _ :
    toFunctionSheaf X F ≫ (functionSheafMap f F).hom = functionPresheafMap f F ≫
      (proEtBaseChange f).op.whiskerLeft (toFunctionSheaf Y F)) (op U)) x

variable {F} in
/-- The map to the direct image is natural in the functor on rings. -/
theorem functionSheafMap_naturality {F' : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}}
    (φ : F ⟶ F') : (functionSheaf X).map φ ≫ functionSheafMap f F' =
      functionSheafMap f F ≫ (AbelianSheaf.pushforward f).map ((functionSheaf Y).map φ) := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _
    ((AbelianSheaf.pushforward f).obj ((functionSheaf Y).obj F')).property ?_)
  ext U x
  refine (congrArg ((functionSheafMap f F').hom.app U)
    (toFunctionSheaf_naturality φ U x).symm).trans ((functionSheafMap_app f F' U.unop _).trans
      (Eq.trans ?_ (congrArg (((functionSheaf Y).map φ).hom.app _)
        (functionSheafMap_app f F U.unop x)).symm))
  exact (congrArg ((toFunctionSheaf Y F').app _) (NatTrans.naturality_apply φ _ x).symm).trans
    (toFunctionSheaf_naturality φ (op ((proEtBaseChange f).obj U.unop))
      (F.map (intAlgebra.map (proEtBaseChangeFst f U.unop).appTop) x))

end FunctionSheaf

variable {k : Type u} [Field k] {x : tateModule (Additive kˣ) (ℓ : ℤ)}
  (hx : ∀ n, addOrderOf (x.1 n) = ℓ ^ n) (p : X ⟶ Spec (.of k))

/-- The identification of the constant sheaf with the Tate modules of the units is compatible with
direct images. -/
theorem functionSheafMap_comp_constantSheafHom :
    functionSheafMap f (tateUnits ℓ) ≫
        (AbelianSheaf.pushforward f).map (constantSheafHom hx (f ≫ p)) =
      constantSheafHom hx p ≫ (AdicSheaf.toAbelian ℓ X).map (AdicSheaf.constantUnit ℓ f) := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ ((AbelianSheaf.pushforward f).obj
    ((AdicSheaf.toAbelian ℓ Y).obj (SheafOfModules.unit (coefficientSheaf ℓ Y)))).property ?_)
  ext U t
  let V := (proEtBaseChange f).obj U.unop
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toFunctionSheaf_constantSheafHom hx p) U) t
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toFunctionSheaf_constantSheafHom hx (f ≫ p)) (op V))
      ((tateUnits ℓ).map (intAlgebra.map (proEtBaseChangeFst f U.unop).appTop) t)
  refine (congrArg ((constantSheafHom hx (f ≫ p)).hom.app (op V))
    (functionSheafMap_app f (tateUnits ℓ) U.unop t)).trans (h₂.trans (Eq.trans ?_
      (congrArg (((AdicSheaf.toAbelian ℓ X).map (AdicSheaf.constantUnit ℓ f)).hom.app U) h₁).symm))
  have h₃ : proEtBaseChangeFst f U.unop ≫ U.unop.hom ≫ p = V.hom ≫ f ≫ p := by
    have h₃ := comp_proEtBaseChangeFst_hom f (𝟙 V)
    have h₄ : (𝟙 V : V ⟶ V).left = 𝟙 V.left := rfl
    rw [h₄, Category.id_comp] at h₃
    rw [← Category.assoc, h₃, Category.assoc]
  have h₄ := unitsToFunctions_map hx (U.unop.hom ≫ p) (proEtBaseChangeFst f U.unop) t.down
  rw [h₃] at h₄
  exact ULift.down_injective (Subtype.ext h₄)

variable (ℓ) (J : UnitsResolution.{u, u} (ULift.{u} ℤ))

/-- The map to the direct image for the complex of sheaves of Tate modules. -/
def tateSheafComplexMap : tateSheafComplex ℓ J X ⟶
    ((AbelianSheaf.pushforward f).mapHomologicalComplex (.up ℤ)).obj (tateSheafComplex ℓ J Y) where
  f n := functionSheafMap f (tateFunctor ℓ J n)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    refine Eq.trans (congrArg (_ ≫ (AbelianSheaf.pushforward f).map ·) (tateSheafComplex_d ℓ J Y i))
      (Eq.trans ?_ (congrArg (· ≫ functionSheafMap f (tateFunctor ℓ J (i + 1)))
        (tateSheafComplex_d ℓ J X i)).symm)
    exact (functionSheafMap_naturality f (tateDifferential ℓ J i)).symm

variable {ℓ}

/-- The map of resolutions extends the map of the constant sheaves. -/
theorem constantToTate_comp_tateSheafComplexMap :
    constantToTate J p hx ≫ (tateSheafComplexMap ℓ f J).f 0 =
      (AdicSheaf.toAbelian ℓ X).map (AdicSheaf.constantUnit ℓ f) ≫
        (AbelianSheaf.pushforward f).map (constantToTate J (f ≫ p) hx) := by
  let P := AbelianSheaf.pushforward f
  have h {A B C : AbelianSheaf X} {A' B' C' : AbelianSheaf Y} (a : A ⟶ B) [IsIso a] (b : A' ⟶ B')
      [IsIso b] {m : A ⟶ P.obj A'} {c : B ⟶ P.obj B'} (h : m ≫ P.map b = a ≫ c) {t : A ⟶ C}
      {t' : A' ⟶ C'} {n : C ⟶ P.obj C'} (h' : t ≫ n = m ≫ P.map t') :
      (inv a ≫ t) ≫ n = c ≫ P.map (inv b ≫ t') := by
    rw [Category.assoc, IsIso.inv_comp_eq, h', ← Category.assoc, ← h, Category.assoc, ← P.map_comp,
      IsIso.hom_inv_id_assoc]
  exact h (constantSheafHom hx p) (constantSheafHom hx (f ≫ p))
    (functionSheafMap_comp_constantSheafHom f hx p)
    (functionSheafMap_naturality f (tateUnitsToTateFunctor ℓ J))

end ComparisonTheorems.GeometricCanonicalBasis
