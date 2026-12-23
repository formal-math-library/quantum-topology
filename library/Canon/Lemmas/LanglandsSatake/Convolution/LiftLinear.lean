import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullbackScalar
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# The lift to graphs is additive and linear

The inverse image `D_{X→Y} ⊗ f⁻¹M` commutes with the constants, so along a smooth map the
extraordinary inverse image is linear on modules; derived sections with support are linear, being
computed by the right adjoint of a linear localisation. So the lift `M ↦ H^{-d} RΓ_E q^! M` is
additive, and linear when `q` is smooth.

## Main results

* `LanglandsSatake.linear_transferPullback`
* `LanglandsSatake.linear_singleFunctor_shriekPullback`
* `LanglandsSatake.linear_derivedSupportedSections`
* `LanglandsSatake.linear_graphLift`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement DerivedCategory

namespace CategoryTheory

/-- A right adjoint of an additive linear functor is linear. -/
theorem Adjunction.linear_rightAdjoint {R : Type*} [Semiring R] {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) [F.Linear R] : G.Linear R where
  map_smul {X Y} f r := (adj.homEquiv _ _).symm.injective (by simp [Adjunction.homEquiv_counit])

/-- A composite of four functors is linear if the composite of the first two and the others are. -/
theorem Functor.linear_comp_of_comp {R : Type*} [Semiring R] {A B C D E : Type*} [Category* A]
    [Category* B] [Category* C] [Category* D] [Category* E] [Preadditive A] [Preadditive C]
    [Preadditive D] [Preadditive E] [CategoryTheory.Linear R A] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [CategoryTheory.Linear R E] {F : A ⥤ B}
    {G : B ⥤ C} (hFG : (F ⋙ G).Linear R) (H : C ⥤ D) (K : D ⥤ E) [H.Linear R] [K.Linear R] :
    (F ⋙ G ⋙ H ⋙ K).Linear R :=
  inferInstanceAs (((F ⋙ G) ⋙ H ⋙ K).Linear R)

end CategoryTheory

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

section Pullback

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- A constant of `Y` acts on operators `f⁻¹O_Y → O_X` from the right as the constant of `X` does
from the left. -/
theorem transferBimodule_act_constant {U : Opens X.left.toTopCat} {V : Opens Y.left.toTopCat}
    (h : U ≤ (Opens.map f.left.base).obj V) (c : k)
    (t : (transferBimodule f).carrier.obj (op U)) :
    (transferBimodule f).act h (MulOpposite.op (constantOperator Y (op V) c)) t =
      constantOperator X (op U) c • t := by
  let φ : (functionSetting f).operators U := t
  change transferPrecompose f h (algebraMap k (differentialOperatorsOn Y V) c) φ =
    transferPostcompose f (algebraMap k (differentialOperatorsOn X U) c) φ
  refine OperatorSetting.operators_ext fun p m => ?_
  refine ((φ.1 (OperatorSetting.shrink h p)).map_smul c _).trans ?_
  exact congrArg (c • ·) (OperatorSetting.apply_shrink φ h p m
    (fun n => restrictSections_self X _ n))

/-- On `D_{X→Y} ⊗ f⁻¹M` a constant times a map is the map followed by the constant. -/
theorem tensorMapApp_constantSmul {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (c : k) (g : M ⟶ N) (U : Opens X.left.toTopCat)
    (z : (transferBimodule f).TensorObj M.val U) :
    (transferBimodule f).tensorMapApp (c • g).val U z =
      constantOperator X (op U) c • (transferBimodule f).tensorMapApp g.val U z := by
  let T := transferBimodule f
  refine DFunLike.congr_fun (T.tensor_ext (M := M.val)
    (φ := T.tensorMapApp (c • g).val U)
    (ψ := (DistribSMul.toAddMonoidHom (T.TensorObj N.val U) (constantOperator X (op U) c)).comp
      (T.tensorMapApp g.val U)) fun V t m => ?_) z
  refine (T.tensorMapApp_tmul _ V t m).trans ?_
  change T.tmul V t (constantOperator Y (op V.1) c • g.val.app (op V.1) m) =
    constantOperator X (op U) c • T.tensorMapApp g.val U (T.tmul V t m)
  rw [T.tensorMapApp_tmul, T.smul_tmul, ← transferBimodule_act_constant f V.2 c t, T.act_tmul]

/-- **The inverse image of D-modules is linear over the constants.** -/
theorem linear_transferPullback :
    (transferBimodule f).sheafTensorOnSheaves.Linear k := by
  let T := transferBimodule f
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (differentialOperatorSheaf X).obj)
  let a := PresheafOfModules.sheafification.{u} (𝟙 (differentialOperatorSheaf X).obj)
  refine { map_smul := fun {M N} g c => (adj.homEquiv _ _).injective ?_ }
  erw [adj.homEquiv_unit, adj.homEquiv_unit]
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <| LinearMap.ext fun z => ?_
  have h₁ := congrArg (fun q => (q.app U).hom z) (adj.unit.naturality (T.tensorMap (c • g).val))
  have h₂ := congrArg (fun q => (q.app U).hom z) (adj.unit.naturality (T.tensorMap g.val))
  refine h₁.symm.trans ?_
  change ((adj.unit.app (T.tensorObj N.val)).app U).hom (T.tensorMapApp (c • g).val U.unop z) = _
  rw [tensorMapApp_constantSmul f c g U.unop z]
  refine (((adj.unit.app (T.tensorObj N.val)).app U).hom.map_smul _ _).trans ?_
  exact congrArg (constantOperator X U c • ·) h₂

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [Smooth f.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The extraordinary inverse image along a smooth map is linear on modules.** -/
theorem linear_singleFunctor_shriekPullback :
    (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0 ⋙
      shriekPullback f).Linear k := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have := linear_transferPullback f
  have : (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0 ⋙
      derivedInverseImage f).Linear k :=
    Functor.linear_of_iso k (derivedInverseImageSingleIso f 0).symm
  let S := componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
    (iSup_dimensionPairLocus f) fun p => (p.1 : ℤ) - p.2
  refine { map_smul := fun {M N} g c => ?_ }
  exact (congrArg S.map (Functor.map_smul (singleFunctor _ 0 ⋙ derivedInverseImage f) c g)).trans
    (componentShift_map_smul _ _ _ _ c)

end Pullback

section Sections

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The sections supported in a closed set are linear over the constants. -/
theorem linear_supportedSections (Z : Closeds X.left) :
    (supportedSections Z (differentialOperatorSheaf X)).Linear k where
  map_smul _ _ := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun _ => Subtype.ext rfl

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Derived sections with support are additive. -/
theorem additive_derivedSupportedSections (Z : Closeds X.left) :
    (derivedSupportedSections Z (differentialOperatorSheaf X)).Additive := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have := (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh
    (C := SheafOfModules.{u} (differentialOperatorSheaf X)))).right_adjoint_additive
  unfold derivedSupportedSections
  infer_instance

/-- **Derived sections with support are linear over the constants.** -/
theorem linear_derivedSupportedSections (Z : Closeds X.left) :
    (derivedSupportedSections Z (differentialOperatorSheaf X)).Linear k := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have := linear_supportedSections (k := k) Z
  have := (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh
    (C := SheafOfModules.{u} (differentialOperatorSheaf X)))).linear_rightAdjoint (R := k)
  unfold derivedSupportedSections
  infer_instance

/-- The cohomology of complexes is linear. -/
theorem linear_homologyFunctor (n : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) n).Linear
      k := by
  let A := SheafOfModules.{u} (differentialOperatorSheaf X)
  have : (HomologicalComplex.shortComplexFunctor A (.up ℤ) n).Linear k :=
    { map_smul := fun _ _ => rfl }
  have : (HomologicalComplex.homologyFunctor A (.up ℤ) n).Linear k :=
    inferInstanceAs ((HomologicalComplex.shortComplexFunctor A (.up ℤ) n ⋙
      ShortComplex.homologyFunctor A).Linear k)
  let : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (HomologicalComplex.homologyFunctor A (.up ℤ) n) (DerivedCategory.homologyFunctor A n) :=
    ⟨DerivedCategory.homologyFunctorFactors A n⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    k (HomologicalComplex.homologyFunctor A (.up ℤ) n) _).1 inferInstance

end Sections

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ)

/-- **The lift to graphs is additive.** -/
instance additive_graphLift [Smooth (ρ.latticeAmbient b k).hom] : (graphLift ρ a b).Additive := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)))
  have := additive_derivedSupportedSections (graphLocus ρ a b)
  unfold graphLift
  infer_instance

/-- **The lift to graphs is linear.** -/
theorem linear_graphLift [CharZero k] [Smooth (ρ.latticeAmbient b k).hom]
    [Smooth (graphLattice ρ a b).left] : (graphLift ρ a b).Linear k := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)))
  have := linear_derivedSupportedSections (k := k) (graphLocus ρ a b)
  have := linear_homologyFunctor (k := k) (X := graphAmbient ρ a b)
    (-(jetsDimension k H (2 * a) : ℤ))
  exact Functor.linear_comp_of_comp (linear_singleFunctor_shriekPullback (graphLattice ρ a b))
    (derivedSupportedSections (graphLocus ρ a b) (differentialOperatorSheaf (graphAmbient ρ a b)))
    (DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ)))

end LanglandsSatake

end
