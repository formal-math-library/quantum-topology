import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ProjectionTransport

/-!
# The points with trivial modification as a map of de Rham prestacks

Over the projection and over the Hecke map the global points form de Rham prestacks of the
prestacks in groupoids of chains.  Under these identifications the map of points that gives every
chain the trivial modification is the de Rham map of that functor of chains.

## Main definitions and results

* `LanglandsTheory.trivialFibreMap`: trivial modifications, on the chains over the projection.
* `LanglandsTheory.operationSpaceIso`: the points over an operation.
* `LanglandsTheory.operationSpaceIso_middleMap`: **the map of points is the de Rham map**.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- The projection, as an operation with the module as output. -/
abbrev droppedOperation : Operation HeckeActionOperad.toFinPtd.{u + 1} :=
  (unitInsertion.{u + 1} n).toForgetOperation.obj (unitSingle.{u + 1} n).longAvoiding

/-- The Hecke map, as an operation with the module as output. -/
abbrev actedOperation : Operation HeckeActionOperad.toFinPtd.{u + 1} :=
  (unitInsertion.{u + 1} n).toBaseOperation.obj (unitSingle.{u + 1} n).upperOperation

/-- A chain over the projection, as a chain along the map that drops the colour. -/
def toForgetChain :
    (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber (droppedOperation.{u} n) ⥤
      ForgetChain χ hχ n where
  obj a := ⟨(unitSingle.{u + 1} n).longAvoiding, a.1, a.2⟩
  map φ := ⟨𝟙 _, φ.1, (fiber_map_fst (HeckeChain.toBase χ hχ) φ).trans (by simp)⟩
  map_id _ := ForgetChain.Hom.ext rfl rfl
  map_comp _ _ := ForgetChain.Hom.ext (Category.id_comp _).symm rfl

omit [CharZero k] in
/-- It is over the Hecke map after the trivial modification. -/
theorem toForgetChain_operation (a) : ((HeckeChain.toBase χ hχ).obj
    ((trivialModification χ hχ n).obj ((toForgetChain χ hχ n).obj a))).1 =
      actedOperation.{u} n :=
  (Functor.congr_obj (trivialModification_toBase_fst χ hχ n)
    ((toForgetChain χ hχ n).obj a)).trans rfl

/-- Trivial modifications, on the chains over the projection. -/
def trivialFibreFunctor :
    (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber (droppedOperation.{u} n) ⥤
      (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber (actedOperation.{u} n) where
  obj a := ⟨_, toForgetChain_operation χ hχ n a⟩
  map {a b} φ := ⟨(trivialModification χ hχ n).map ((toForgetChain χ hχ n).map φ),
    IsHomLift.of_fac' _ _ _ (toForgetChain_operation χ hχ n a) (toForgetChain_operation χ hχ n b)
      ((Functor.congr_hom (trivialModification_toBase_fst χ hχ n)
        ((toForgetChain χ hχ n).map φ)).trans
          ((congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _) (CategoryTheory.Functor.map_id
            ((unitInsertion.{u + 1} n).AvoidsInsertion.ι ⋙ (unitInsertion.{u + 1} n).toBaseOperation)
            (unitSingle.{u + 1} n).longAvoiding)).trans (by simp; exact eqToHom_trans _ _)))⟩
  map_id a := Subtype.ext ((congrArg (trivialModification χ hχ n).map
    ((toForgetChain χ hχ n).map_id a)).trans ((trivialModification χ hχ n).map_id _))
  map_comp φ ψ := Subtype.ext ((congrArg (trivialModification χ hχ n).map
    ((toForgetChain χ hχ n).map_comp φ ψ)).trans ((trivialModification χ hχ n).map_comp _ _))

omit [CharZero k] in
/-- It keeps the algebras. -/
theorem trivialFibreFunctor_toBase :
    trivialFibreFunctor χ hχ n ⋙ Functor.Fiber.fiberInclusion ⋙ HeckeChain.toBase χ hχ ⋙
        CategoryTheory.Prod.snd _ _ =
      Functor.Fiber.fiberInclusion ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _ :=
  congrArg (toForgetChain χ hχ n ⋙ ·) (trivialModification_toBase_snd χ hχ n)

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The prestack in groupoids of chains over an operation. -/
abbrev chainPrestack (ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}) : ClassicalPrestack k :=
  operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) ρ

/-- **Trivial modifications**, as a morphism of prestacks in groupoids. -/
def trivialFibreMap : (chainPrestack χ hχ hG (droppedOperation.{u} n)).toBasedCategory ⥤ᵇ
    (chainPrestack χ hχ hG (actedOperation.{u} n)).toBasedCategory where
  toFunctor := trivialFibreFunctor χ hχ n
  w := trivialFibreFunctor_toBase χ hχ n

omit [CharZero k] in
include hG in
/-- The points of the global spaces are a left fibration over operations and algebras. -/
theorem leftFibrations_globalPoints :
    SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
  (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
    lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ) =
      (globalAutomorphicPoints χ hχ).hom) ▸ MorphismProperty.of_isPullback
        (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _).flip hG

/-- The dg points of the prestack of chains over an operation are the global points over it. -/
def operationSpaceIso (ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}) :
    (Prestack.dgPoints (chainPrestack χ hχ hG ρ).deRham : SSet.{u + 1}) ≅
      operationPoints (globalOperations χ hχ) ρ :=
  Hecke.fibreSpaceIso (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints χ hχ hG) ρ

omit [CharZero k] in
/-- It keeps the algebras. -/
theorem operationSpaceIso_hom_base (ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}) :
    (operationSpaceIso χ hχ hG ρ).hom ≫
        operationPoints.base (globalOperations χ hχ) (globalBase χ hχ) ρ =
      Prestack.dgPoints.algebra (chainPrestack χ hχ hG ρ).deRham :=
  Hecke.fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints χ hχ hG) ρ

omit [CharZero k] in
/-- The chains of the points over an operation are those of the prestack. -/
theorem operationSpaceIso_hom_chains (ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}) :
    (operationSpaceIso χ hχ hG ρ).hom ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫
        globalAutomorphicPoints.toChains χ hχ =
      (Prestack.dgPoints (chainPrestack χ hχ hG ρ).deRham).ι ≫ fst _ _ ≫
        fibreChains (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) ρ :=
  Hecke.fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints χ hχ hG) ρ

omit [CharZero k] in
/-- The chains along the map that drops the colour under chains over the projection. -/
theorem forgetChains_eq {T : SSet.{u + 1}} (f : T ⟶ forgottenPoints χ hχ n)
    (q : T ⟶ (chainPrestack χ hχ hG (droppedOperation.{u} n)).points)
    (h₁ : f ≫ forgottenPoints.toStages χ hχ n =
      SSet.const (nerveEquiv.symm (unitSingle.{u + 1} n).longAvoiding))
    (h₂ : f ≫ forgottenPoints.toGlobal χ hχ n ≫ globalAutomorphicPoints.toChains χ hχ =
      q ≫ nerveMap (Functor.Fiber.fiberInclusion
        (p := HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _)
        (S := droppedOperation.{u} n))) :
    f ≫ forgetChains χ hχ n = q ≫ nerveMap (toForgetChain χ hχ n) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) t
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) t
  have key : ∀ {m : ℕ} {τ : ComposableArrows _ m} {c : ComposableArrows (HeckeChain χ hχ) m}
      (z : ComposableArrows ((HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber
        (droppedOperation.{u} n)) m)
      (_ : τ = (CategoryTheory.Functor.const _).obj (unitSingle.{u + 1} n).longAvoiding)
      (_ : c = z ⋙ Functor.Fiber.fiberInclusion) (h),
      ForgetChain.ofChains χ hχ n τ c h = z ⋙ toForgetChain χ hχ n := by
    rintro m _ _ z rfl rfl h
    rfl
  exact key (q.app d t) e₁ e₂ (forgottenPoints.compat χ hχ n d (f.app d t))

omit [CharZero k] in
/-- The chains under the middle map are trivial modifications. -/
theorem middleMap_chains :
    (unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n) ≫
        pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ =
      (unitSingle.{u + 1} n).dropInclusion ≫ forgetChains χ hχ n ≫
        nerveMap (trivialModification χ hχ n) :=
  (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))))

omit [CharZero k] in
/-- The chains of a point over the projection are those of the prestack. -/
theorem dropInclusion_forgetChains :
    ((operationSpaceIso χ hχ hG (droppedOperation.{u} n)).hom ≫
        (unitSingle.{u + 1} n).dropInclusion) ≫ forgetChains χ hχ n =
      ((Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham).ι ≫
        fst _ _ ≫ ClassicalPrestack.deRhamPoints _) ≫ nerveMap (toForgetChain χ hχ n) := by
  refine forgetChains_eq χ hχ n hG _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg
      ((unitSingle.{u + 1} n).dropInclusion ≫ ·) (Category.assoc _ _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _))).trans ?_)
    exact (operationSpaceIso_hom_chains χ hχ hG _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

omit [CharZero k] in
/-- The chains under the de Rham map are trivial modifications. -/
theorem deRhamMap_trivialFibreMap_chains :
    Prestack.Hom.points (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG)) ≫
        fibreChains (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) (actedOperation.{u} n) =
      (ClassicalPrestack.deRhamPoints _ ≫ nerveMap (toForgetChain χ hχ n)) ≫
        nerveMap (trivialModification χ hχ n) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
    (ClassicalPrestack.isPullback_deRhamPoints (trivialFibreMap χ hχ n hG)).w.symm).trans rfl)

omit [CharZero k] in
/-- **The map of points with trivial modifications is the de Rham map.** -/
theorem operationSpaceIso_middleMap :
    (operationSpaceIso χ hχ hG (droppedOperation.{u} n)).hom ≫
        (unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n) =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG)) ≫
        (operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom := by
  set e₁ := (operationSpaceIso χ hχ hG (droppedOperation.{u} n)).hom with he₁
  set e₂ := (operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom with he₂
  set F := ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG) with hF
  set M := (unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
    with hM
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  have hbase : (e₁ ≫ M) ≫ pullback.snd _ _ ≫ globalBase χ hχ =
      (Prestack.dgPointsMap F ≫ e₂) ≫ pullback.snd _ _ ≫ globalBase χ hχ := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (operationSpaceIso_hom_base χ hχ hG _)).trans
        (Prestack.dgPointsMap_algebra F))).symm)
    exact (congrArg (e₁ ≫ ·) ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n)
      (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n))).trans
        (operationSpaceIso_hom_base χ hχ hG _)
  refine pullback.hom_ext ?_ (by simpa only [Category.assoc] using hbase)
  refine points_hom_ext (isPullback_globalChains χ hχ) ?_ ?_ ?_
  · simp only [Category.assoc]
    rw [hM, he₂, middleMap_chains, operationSpaceIso_hom_chains, he₁]
    refine ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveMap _) (dropInclusion_forgetChains χ hχ n hG)))).trans ?_
    have hι : Prestack.dgPointsMap F ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫ Prestack.Hom.points F := by
      rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    rw [reassoc_of% hι, hF, deRhamMap_trivialFibreMap_chains]
    rfl
  · simp only [Category.assoc]
    have h : ∀ {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {T : SSet.{u + 1}}
        (g : T ⟶ operationPoints (globalOperations χ hχ) ρ),
        g ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toOperation χ hχ =
          SSet.const (nerveEquiv.symm ρ) := fun g =>
      (congrArg (g ≫ ·) pullback.condition.symm).trans
        ((congrArg (g ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    exact ((Category.assoc _ _ _).symm.trans (h (e₁ ≫ M))).trans
      ((Category.assoc _ _ _).symm.trans (h (Prestack.dgPointsMap F ≫ e₂))).symm
  · simp only [Category.assoc, pullback.condition]
    simpa only [Category.assoc] using congrArg (· ≫ toAnimated k) hbase

end LanglandsTheory

end
