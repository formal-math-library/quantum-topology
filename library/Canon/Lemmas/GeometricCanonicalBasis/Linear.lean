/-
Sheaves of `ℚ̄_ℓ`-modules form a category that is linear over `ℚ̄_ℓ`, and the derived functors of
linear functors are linear.
-/
import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Canon.FurtherNotions.GeometricCanonicalBasis.InverseImage

/-!
# Scalars act on `ℓ`-adic sheaves

The constant functions act on every sheaf of `ℚ̄_ℓ`-modules, so the category `AdicSheaf ℓ X` of
these sheaves and its derived category `AdicComplex ℓ X` are linear over `ℚ̄_ℓ`. Direct and inverse
images are linear functors.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section General

variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]

/-- A left adjoint of a linear functor is linear. -/
theorem linear_of_adjunction [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) [G.Additive] [G.Linear k] : F.Linear k where
  map_smul {X Y} f r := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, G.map_smul, Linear.comp_smul,
      adj.unit_naturality, adj.unit_naturality, Linear.smul_comp]

/-- The lift of a linear functor to a full subcategory is linear. -/
theorem linear_lift [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] (P : ObjectProperty D)
    (F : C ⥤ D) [F.Linear k] (h : ∀ X, P (F.obj X)) : (P.lift F h).Linear k where
  map_smul f r := P.hom_ext (F.map_smul r f)

variable [Abelian C] [Abelian D] [Linear k C] [Linear k D] [HasDerivedCategory C]
  [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [F.Linear k] [EnoughInjectives C]

instance linear_plusQh : (DerivedCategory.Plus.Qh : _ ⥤ DerivedCategory.Plus C).Linear k :=
  linear_lift ..

instance linear_mapHomotopyCategoryPlus : F.mapHomotopyCategoryPlus.Linear k :=
  linear_lift ..

instance linear_shiftFunctor_plus (n : ℤ) :
    (shiftFunctor (DerivedCategory.Plus C) n).Linear k where
  map_smul f r := by
    have := Functor.linear_of_iso k ((DerivedCategory.Plus.ι (C := C)).commShiftIso n).symm
    exact (DerivedCategory.Plus.ι (C := C)).map_injective
      ((shiftFunctor (DerivedCategory.Plus C) n ⋙ DerivedCategory.Plus.ι).map_smul r f)

/-- The right derived functor of a linear functor is linear. -/
instance linear_rightDerivedFunctorPlus : F.rightDerivedFunctorPlus.Linear k where
  map_smul {K L} f r := by
    let G := F.rightDerivedFunctorPlus
    let σ : G ⟶ G :=
      { app := fun K ↦ G.map (r • 𝟙 K)
        naturality := fun K L f ↦ by
          rw [← G.map_comp, ← G.map_comp, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
            Category.id_comp] }
    have h : σ = r • 𝟙 G := by
      refine Functor.rightDerived_ext G F.rightDerivedFunctorPlusUnit
        (HomotopyCategory.Plus.quasiIso C) _ _ _ (NatTrans.ext (funext fun K ↦ ?_))
      have h := F.rightDerivedFunctorPlusUnit.naturality (r • 𝟙 K)
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp,
        Functor.comp_map, Functor.map_smul, CategoryTheory.Functor.map_id] at h
      exact h.symm.trans ((Linear.comp_smul _ _ _ _ _ _).trans
        (congrArg (r • ·) (Category.comp_id _))).symm
    have h : G.map (r • 𝟙 K) = r • 𝟙 (G.obj K) := congr_app h K
    rw [← Category.id_comp (r • f), Linear.comp_smul, ← Linear.smul_comp, Functor.map_comp, h,
      Linear.smul_comp, Category.id_comp]

end General

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- The constant functions, as sections of the sheaf `ℚ̄_ℓ`. -/
noncomputable def constantSection (U : X.ProEtᵒᵖ) :
    PadicAlgCl ℓ →+* (coefficientPresheaf ℓ X).obj U :=
  ULift.ringEquiv.symm.toRingHom.comp (ContinuousMap.C.codRestrict (adicFunctions ℓ U.unop.left)
    fun a _ ↦ ⟨IntermediateField.adjoin ℚ_[ℓ] {a},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
      .of_forall fun _ ↦ IntermediateField.mem_adjoin_simple_self _ a⟩)

/-- Multiplication by a scalar on a sheaf of `ℚ̄_ℓ`-modules. -/
noncomputable def scalarEnd (a : PadicAlgCl ℓ) (M : AdicSheaf ℓ X) : M ⟶ M where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun m ↦ (show (coefficientSheaf ℓ X).obj.obj U from constantSection ℓ U a) • m
          map_add' := smul_add _
          map_smul' := fun r m ↦ by
            rw [RingHom.id_apply, smul_smul, smul_smul]
            exact congrArg (· • m) (mul_comm (constantSection ℓ U a) r) }
      naturality := fun {U V} f ↦ by
        ext m
        exact (M.val.map_smul f (constantSection ℓ U a) m).symm }

variable {ℓ} in
/-- Multiplication by a scalar commutes with all morphisms. -/
theorem scalarEnd_naturality (a : PadicAlgCl ℓ) {M N : AdicSheaf ℓ X} (f : M ⟶ N) :
    f ≫ scalarEnd ℓ a N = scalarEnd ℓ a M ≫ f := by
  ext U m
  exact ((f.val.app U).hom.map_smul (constantSection ℓ U a) m).symm

/-- Multiplication by `1` is the identity. -/
theorem scalarEnd_one (M : AdicSheaf ℓ X) : scalarEnd ℓ 1 M = 𝟙 M := by
  ext U (m : M.val.obj U)
  exact (congrArg (fun r : (coefficientSheaf ℓ X).obj.obj U ↦ r • m)
    (map_one (constantSection ℓ U))).trans (one_smul _ m)

/-- Multiplication by a product is the composition of the multiplications. -/
theorem scalarEnd_mul (a b : PadicAlgCl ℓ) (M : AdicSheaf ℓ X) :
    scalarEnd ℓ (a * b) M = scalarEnd ℓ b M ≫ scalarEnd ℓ a M := by
  ext U (m : M.val.obj U)
  exact (congrArg (fun r : (coefficientSheaf ℓ X).obj.obj U ↦ r • m)
    (map_mul (constantSection ℓ U) a b)).trans (mul_smul _ _ m)

/-- Multiplication by `0` is zero. -/
theorem scalarEnd_zero (M : AdicSheaf ℓ X) : scalarEnd ℓ 0 M = 0 := by
  ext U (m : M.val.obj U)
  exact (congrArg (fun r : (coefficientSheaf ℓ X).obj.obj U ↦ r • m)
    (map_zero (constantSection ℓ U))).trans (zero_smul _ m)

/-- Multiplication by a sum is the sum of the multiplications. -/
theorem scalarEnd_add (a b : PadicAlgCl ℓ) (M : AdicSheaf ℓ X) :
    scalarEnd ℓ (a + b) M = scalarEnd ℓ a M + scalarEnd ℓ b M := by
  ext U (m : M.val.obj U)
  exact (congrArg (fun r : (coefficientSheaf ℓ X).obj.obj U ↦ r • m)
    (map_add (constantSection ℓ U) a b)).trans (add_smul _ _ m)

/-- The scalars act on all sheaves of `ℚ̄_ℓ`-modules by endomorphisms of the identity functor. -/
noncomputable def scalarCenter (X : Scheme.{u}) : PadicAlgCl ℓ →+* CatCenter (AdicSheaf ℓ X) where
  toFun a := { app := scalarEnd ℓ a, naturality := fun _ _ ↦ scalarEnd_naturality a }
  map_one' := NatTrans.ext (funext (scalarEnd_one ℓ))
  map_mul' a b := NatTrans.ext (funext (scalarEnd_mul ℓ a b))
  map_zero' := NatTrans.ext (funext (scalarEnd_zero ℓ))
  map_add' a b := NatTrans.ext (funext (scalarEnd_add ℓ a b))

/-- The category of sheaves of `ℚ̄_ℓ`-modules is linear over `ℚ̄_ℓ`. -/
noncomputable instance (X : Scheme.{u}) : Linear (PadicAlgCl ℓ) (AdicSheaf ℓ X) :=
  Linear.ofRingMorphism (scalarCenter ℓ X)

instance linear_pushforward (f : Y ⟶ X) : (AdicSheaf.pushforward ℓ f).Linear (PadicAlgCl ℓ) where
  map_smul _ _ := rfl

instance linear_pullback (f : Y ⟶ X) : (AdicSheaf.pullback ℓ f).Linear (PadicAlgCl ℓ) :=
  linear_of_adjunction _ (AdicSheaf.pullbackPushforwardAdjunction ℓ f)

instance linear_adicComplex_pushforward (f : Y ⟶ X) :
    (AdicComplex.pushforward ℓ f).Linear (PadicAlgCl ℓ) :=
  linear_rightDerivedFunctorPlus _ _

instance linear_adicComplex_pullback (f : Y ⟶ X) :
    (AdicComplex.pullback ℓ f).Linear (PadicAlgCl ℓ) :=
  linear_of_adjunction _ (AdicComplex.pullbackPushforwardAdjunction ℓ f)

end ComparisonTheorems.GeometricCanonicalBasis
