import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ComposedModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Casimir
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GeneratedEquivalence
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex

/-!
# Independence of the field of coefficients of the lattices

A complex in `Adic.RationalComplex S F E` has coefficients in the algebraic closure of the `ℓ`-adic
numbers, and the finite extension `E` is the field of coefficients of the lattices. The extension of
scalars of the lattices to a larger field gives an equivalence of categories: every complex over a
larger field is a direct summand of a complex over a smaller one, after an extension of scalars to
the algebraic closure.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.extendConstructible S F E E'`: the extension of scalars of lattices.
* `FurtherNotions.WebsterWilliamson.extendCoefficients S F E E' K`: the extension of scalars of complexes
  with coefficients in `K`, an equivalence if `K` is a field.
* `FurtherNotions.WebsterWilliamson.nonempty_rationalComplex_equivalence`: the independence of `E`.
-/

open CategoryTheory Limits Opposite Idempotents ModuleCat WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Modules

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O]

theorem scalarCounit_coextend (M : ModuleCat.{0} A) (x : O)
    (φ : (coextendScalars (algebraMap A O)).obj M) :
    Adjunction.scalarCounit (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O)) M x φ =
      CoextendScalars.equiv (algebraMap A O) M φ x :=
  congrArg (CoextendScalars.equiv (algebraMap A O) M φ) (one_mul x)

theorem coextendScalars_map_smul (M : ModuleCat.{0} A) (r : A) :
    (coextendScalars.{0, 0, 0} (algebraMap A O)).map (r • 𝟙 M) = algebraMap A O r • 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun (y : O) ↦ ?_)
  let ψ := ModuleCat.CoextendScalars.equiv (algebraMap A O) M φ ∘ₗ
    (scalarModuleEquiv A O).symm.toLinearMap
  change r • ψ y = ψ (y * algebraMap A O r)
  rw [mul_comm, ← Algebra.smul_def, map_smul]

theorem unit_comp_casimirNat {ι : Type} [Fintype ι] (β b : ι → O)
    (h : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower A O M]
      (φ : O →ₗ[A] M) (c : O), ∑ i, β i • φ (b i * c) = c • ∑ i, β i • φ (b i))
    (M : ModuleCat.{0} O) :
    (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O)).unit.app M ≫
      (casimirNat A β b h).app M = (∑ i, β i * b i) • 𝟙 M :=
  ModuleCat.hom_ext (LinearMap.ext fun m ↦ (Finset.sum_congr rfl fun i _ ↦
    (mul_smul (β i) (b i) (m : M)).symm).trans (Finset.sum_smul (x := (m : M))).symm)

variable [Module.Free A O]

theorem coextendNat_comp_scalarCounit (M : ModuleCat.{0} A)
    (i j : Module.Free.ChooseBasisIndex A O) :
    (coextendNat ((Module.Free.chooseBasis A O).coord i)).app M ≫
      Adjunction.scalarCounit (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O)) M
        (Module.Free.chooseBasis A O j) = if i = j then 𝟙 M else 0 := by
  let b := Module.Free.chooseBasis A O
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦
    (scalarCounit_coextend M (b j) ((coextendNat (b.coord i)).app M m)).trans ?_)
  have h : b.coord i (b j) = if i = j then 1 else 0 := by
    rw [b.coord_apply, b.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  refine (congrArg (· • (m : M)) h).trans ?_
  split_ifs
  · exact one_smul ..
  · exact zero_smul ..

theorem sum_scalarCounit_comp [Module.Finite A O] (M : ModuleCat.{0} A) :
    ∑ i, Adjunction.scalarCounit (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O)) M
        (Module.Free.chooseBasis A O i) ≫
      (coextendNat ((Module.Free.chooseBasis A O).coord i)).app M = 𝟙 _ := by
  let b := Module.Free.chooseBasis A O
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ congrArg
    ((coextendNat (b.coord i)).app M) (scalarCounit_coextend M (b i) φ)).trans
      (LinearMap.ext fun (y : O) ↦ ?_)
  let e := CoextendScalars.equiv (algebraMap A O) M
  let ev : (coextendScalars (algebraMap A O)).obj M →+ M :=
    { toFun ψ := e ψ y
      map_zero' := rfl
      map_add' _ _ := rfl }
  refine (map_sum ev _ _).trans ?_
  have h := congrArg (e φ ∘ₗ (scalarModuleEquiv A O).symm.toLinearMap) (b.sum_repr y)
  rw [map_sum] at h
  exact (Finset.sum_congr rfl fun i _ ↦ (map_smul
    (e φ ∘ₗ (scalarModuleEquiv A O).symm.toLinearMap) (b.coord i y) (b i)).symm).trans h

end Modules

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E E' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

instance (A O : Type) [CommRing A] [CommRing O] [Algebra A O] :
    (coextendScalars.{0, 0, 0} (algebraMap A O)).Additive := ⟨rfl⟩

section Extensions

variable {E E'}

/-- The ring of integers of a larger extension is an algebra. -/
instance [h : Fact (E ≤ E')] : Algebra (IntegerRing E) (IntegerRing E') :=
  RingHom.toAlgebra (R := IntegerRing E) (S := IntegerRing E')
    ((IntermediateField.inclusion h.out).restrictScalars ℤ_[ℓ]).mapIntegralClosure.toRingHom

variable [Fact (E ≤ E')]

instance : IsScalarTower (IntegerRing E) (IntegerRing E') (AlgebraicClosure ℚ_[ℓ]) :=
  .of_algebraMap_eq fun _ ↦ rfl

instance [FiniteDimensional ℚ_[ℓ] E'] : Module.Finite (IntegerRing E) (IntegerRing E') :=
  have : IsScalarTower ℤ_[ℓ] (IntegerRing E) (IntegerRing E') := .of_algebraMap_eq fun _ ↦ rfl
  .of_restrictScalars_finite ℤ_[ℓ] _ _

variable [FiniteDimensional ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E']

theorem free_and_hasFrobeniusForm : Module.Free (IntegerRing E) (IntegerRing E') ∧
    HasFrobeniusForm (IntegerRing E) (IntegerRing E') :=
  have : Module.IsTorsionFree (IntegerRing E) (IntegerRing E') :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Function.Injective.of_comp
      (f := algebraMap (IntegerRing E') (AlgebraicClosure ℚ_[ℓ]))
      (FaithfulSMul.algebraMap_injective (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])))
  ⟨inferInstance, hasFrobeniusForm_of_isPrincipalIdealRing _ _⟩

instance : Module.Free (IntegerRing E) (IntegerRing E') := free_and_hasFrobeniusForm.1

instance : HasFrobeniusForm (IntegerRing E) (IntegerRing E') := free_and_hasFrobeniusForm.2

end Extensions

variable [Fact (E ≤ E')]

/-- The extension of scalars, given by the linear maps from the larger ring. -/
def extendModules : Adic.ModuleSystem S F E ⥤ Adic.ModuleSystem S F E' :=
  composeModules S F ℓ (coextendScalars.{0, 0, 0} (algebraMap (IntegerRing E) (IntegerRing E')))

/-- The restriction of scalars. -/
def restrictModules : Adic.ModuleSystem S F E' ⥤ Adic.ModuleSystem S F E :=
  composeModules S F ℓ (restrictScalars.{0} (algebraMap (IntegerRing E) (IntegerRing E')))

instance : (extendModules S F E E').Additive := inferInstanceAs (composeModules ..).Additive

instance : (restrictModules S F E E').Additive := inferInstanceAs (composeModules ..).Additive

/-- Restriction of scalars is left adjoint to extension of scalars. -/
def restrictExtendModules : restrictModules S F E E' ⊣ extendModules S F E E' :=
  composeModulesAdjunction S F ℓ (restrictCoextendScalarsAdj.{0, 0, 0} _)

instance : PreservesLimits (extendModules S F E E') :=
  (restrictExtendModules S F E E').rightAdjoint_preservesLimits

instance : PreservesColimits (restrictModules S F E E') :=
  (restrictExtendModules S F E E').leftAdjoint_preservesColimits

theorem extendModules_map_smul (V : Adic.ModuleSystem S F E) (r : IntegerRing E) :
    (extendModules S F E E').map (r • 𝟙 V) = algebraMap _ (IntegerRing E') r • 𝟙 _ :=
  adicModules_hom_ext fun _ _ ↦ coextendScalars_map_smul _ r

variable [FiniteDimensional ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E']

/-- Extension of scalars is left adjoint to restriction of scalars. -/
def extendRestrictModules : extendModules S F E E' ⊣ restrictModules S F E E' :=
  composeModulesAdjunction S F ℓ (coextendRestrictScalarsAdj.{0} _ _)

instance : PreservesColimits (extendModules S F E E') :=
  (extendRestrictModules S F E E').leftAdjoint_preservesColimits

instance : PreservesLimits (restrictModules S F E E') :=
  (extendRestrictModules S F E E').rightAdjoint_preservesLimits

variable {S F E E'}

/-- The extension of scalars of a constructible sheaf without torsion is one. -/
theorem isTorsionFree_extendModules {V : Adic.ModuleSystem S F E}
    (hV : Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V) :
    Weil.IsConstructible ℓ ((extendModules S F E E').obj V).obj.obj.a ∧
      Adic.IsTorsionFree ((extendModules S F E E').obj V) :=
  ⟨hV.1.coextendScalars _ _, fun m p s hs ↦ LinearMap.ext fun y ↦
    hV.2 m p (CoextendScalars.equiv (algebraMap (IntegerRing E) (IntegerRing E')) _ s y)
      (congrArg (fun s ↦ CoextendScalars.equiv (algebraMap (IntegerRing E) (IntegerRing E')) _ s y)
        hs)⟩

omit [FiniteDimensional ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E'] in
theorem isTorsionFree_restrictModules {V : Adic.ModuleSystem S F E'}
    (hV : Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V) :
    Weil.IsConstructible ℓ ((restrictModules S F E E').obj V).obj.obj.a ∧
      Adic.IsTorsionFree ((restrictModules S F E E').obj V) :=
  ⟨hV.1.restrictScalars _ _, hV.2⟩

omit [FiniteDimensional ℚ_[ℓ] E] in
instance : ObjectProperty.Nonempty fun V : Adic.ModuleSystem S F E ↦
    Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V :=
  have ⟨_, hV⟩ := HasZeroObject.zero (C := Adic.ModuleSystem S F E)
  ⟨_, Adic.isConstructible_and_isTorsionFree_of_isZero hV⟩

variable (S F E E') [S.IsAlgebraic] [NeZero (ℓ : k)]

/-- The extension of scalars of constructible complexes, given by the linear maps from the larger
ring. -/
def extendConstructible : (Adic.constructibleComplex S F E).FullSubcategory ⥤
    (Adic.constructibleComplex S F E').FullSubcategory :=
  generatedFunctor (T := extendModules S F E E') fun _ hM ↦ isTorsionFree_extendModules hM

instance : (extendConstructible S F E E').Additive :=
  inferInstanceAs (generatedFunctor _).Additive

theorem extendConstructible_map_smul {X Y : (Adic.constructibleComplex S F E).FullSubcategory}
    (r : IntegerRing E) (f : X ⟶ Y) : (extendConstructible S F E E').map (r • f) =
      algebraMap _ (IntegerRing E') r • (extendConstructible S F E E').map f :=
  generatedFunctor_map_smul _ (extendModules_map_smul S F E E') r f

/-- The extension of scalars of complexes with coefficients in an algebra over the larger ring. -/
def extendCoefficients (K : Type*) [CommRing K] [Algebra (IntegerRing E) K]
    [Algebra (IntegerRing E') K] [IsScalarTower (IntegerRing E) (IntegerRing E') K] :
    Karoubi (ScalarExtension (IntegerRing E) K (Adic.constructibleComplex S F E).FullSubcategory) ⥤
      Karoubi (ScalarExtension (IntegerRing E') K
        (Adic.constructibleComplex S F E').FullSubcategory) :=
  (functorExtension₂ _ _).obj (ScalarExtension.baseChange K (extendConstructible S F E E')
    (extendConstructible_map_smul S F E E'))

/-- The extension of scalars is an equivalence for coefficients in a field. -/
instance (K : Type*) [Field K] [Algebra (IntegerRing E) K] [Algebra (IntegerRing E') K]
    [IsScalarTower (IntegerRing E) (IntegerRing E') K] [FaithfulSMul (IntegerRing E') K] :
    (extendCoefficients S F E E' K).IsEquivalence := by
  obtain ⟨β, hβ, h⟩ := exists_casimir (IntegerRing E) (IntegerRing E')
  let b := Module.Free.chooseBasis (IntegerRing E) (IntegerRing E')
  refine isEquivalence_generatedFunctor (fun _ hM ↦ isTorsionFree_extendModules hM)
    (extendModules_map_smul S F E E') (restrictExtendModules S F E E') b
    (fun i ↦ composeModulesUnit S F ℓ (coextendNat (b.coord i)))
    (fun _ i j ↦ adicModules_hom_ext fun _ _ ↦ (coextendNat_comp_scalarCounit _ i j).trans ?_)
    (fun _ ↦ adicModules_hom_ext fun m p ↦ ?_) (composeModulesCounit S F ℓ (casimirNat _ β _ h))
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hβ).isUnit
    (fun _ ↦ adicModules_hom_ext fun _ _ ↦ unit_comp_casimirNat β _ h _)
    (fun _ hM ↦ isTorsionFree_restrictModules hM)
  · split_ifs <;> rfl
  · let G : Adic.ModuleSystem S F E ⥤ ModuleCat.{0} (IntegerRing E) := ObjectProperty.ι _ ⋙
      forgetSystem S F _ ⋙ (evaluation _ _).obj m ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj p
    exact (G.map_sum _ _).trans (sum_scalarCounit_comp _)

/-- The equivariant derived category does not depend on the field `E`. -/
theorem nonempty_rationalComplex_equivalence
    (E' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E'] :
    Nonempty (Adic.RationalComplex S F E ≌ Adic.RationalComplex S F E') := by
  have : Fact (E ≤ E ⊔ E') := ⟨le_sup_left⟩
  have : Fact (E' ≤ E ⊔ E') := ⟨le_sup_right⟩
  exact ⟨(extendCoefficients S F E (E ⊔ E') (AlgebraicClosure ℚ_[ℓ])).asEquivalence.trans
    (extendCoefficients S F E' (E ⊔ E') (AlgebraicClosure ℚ_[ℓ])).asEquivalence.symm⟩

end FurtherNotions.WebsterWilliamson
