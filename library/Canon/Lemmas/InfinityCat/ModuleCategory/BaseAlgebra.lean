import Canon.Lemmas.InfinityCat.ModuleCategory.ConstantFamily
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEnds

/-!
# A commutative algebra as an algebra over itself

A commutative algebra `B` among presentable infinity-categories is the unit of the presentable
infinity-categories that are linear over `B`.  As an algebra over `B` it is its symmetric monoidal
infinity-category with the identity functor.

## Main results

* `FurtherTheory.regularAlgebra_comp_forgetLinear`: the algebra `B` in its modules is `B`.
* `FurtherTheory.isMapOfEnds_of_constant`: a constant diagram leads from its fibration to itself.
* `FurtherTheory.isAlgebraOver_base`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace FurtherTheory

/-- A constant diagram leads from the fibration that it classifies to itself. -/
theorem isMapOfEnds_of_constant {K D : SSet.{u}} [Quasicategory K] {q : D ⟶ K}
    {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {c : catElements φ ⟶ D}
    (h : IsClassifyingEquivalence φ q c)
    {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (hχ : χ = SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ)
    (hφ' : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ) :
    IsMapOfEnds (catElements.proj χ) (firstPart hφ') q c := by
  subst hχ
  have hφ := isCoCartesianFibration_catElementsProj φ
  have hP := isCoCartesianFibration_catElementsProj
    (SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ)
  obtain ⟨c', hc', h'⟩ := exists_isMapOfEnds hP (isPullback_firstPart rfl)
    (isAssociatedMap_id_of_isClassifyingEquivalence h)
  rw [Category.id_comp] at hc'
  rw [Category.comp_id] at h'
  obtain ⟨y, hy, hy', -⟩ := hc'.exists_inverse hφ
  have := h.1.1
  refine h'.comp hP h.1 (hy.comp h.2 h.1) ?_
  exact CatTransfer.areNaturallyEquivalentOver_comp_right c h.2.1 hy'

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}

/-- The modules over `B` are an inner fibration over the pointed finite sets. -/
theorem innerFibration_linear : InnerFibration (commutativeModulesOver.proj PrLTensor.proj B) :=
  have := PrLTensor.innerFibration_proj.{w, u}
  ⟨MorphismProperty.of_isPullback (commutativeModulesOver.isPullback_proj PrLTensor.proj B)
    (commutativeModules.innerFibration_proj PrLTensor.proj).mem⟩

/-- The algebra `B` in its modules is a section. -/
theorem regularAlgebra_comp_proj :
    regularAlgebra PrLTensor.proj B ≫ commutativeModulesOver.proj PrLTensor.proj B = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    SSet.yonedaEquiv.apply_symm_apply σ

/-- The algebra `B` in its modules is `B`. -/
theorem regularAlgebra_comp_forgetLinear :
    regularAlgebra PrLTensor.proj B ≫ forgetLinear B = algebraSection PrLTensor.proj B :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ =>
    congrArg ((algebraSection PrLTensor.proj B).app n) (congrArg (fun φ => φ.app n σ)
      (show semiInertArrows.diagonal ≫ semiInertArrows.target = 𝟙 NFin.{u + 1} from rfl))

/-- An algebra over `B` defines its underlying associative algebra. -/
theorem definesAlgebra_underlyingAssociative
    {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌} {C : SSet.{u}}
    {qC : C ⟶ NFin.{u}} {f : catElements (PrLTensor.algebraDiagram B) ⟶ C}
    (h : IsAlgebraOver B H qC f) : DefinesAlgebra B qC f (underlyingAssociative _ H) :=
  have := innerFibration_linear (B := B)
  ⟨H, h, CatTransfer.areNaturallyEquivalentOver_rfl _⟩

/-- A map of algebras from `B` starts at the diagram of `B`. -/
theorem algebraDiagram_eq {G : NFin.{u + 1} ⊗ Δ[1] ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B}
    (hG : ι₀ ≫ G = regularAlgebra PrLTensor.proj B) : PrLTensor.algebraDiagram B =
      SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram (forgetLinear B) G :=
  congrArg (fun r => NFin.ofULift ≫ r ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
    (regularAlgebra_comp_forgetLinear.symm.trans (congrArg (· ≫ forgetLinear B) hG.symm))

/-- **The base is an algebra over itself** by the identity functor. -/
theorem isAlgebraOver_base
    {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}
    (hH : algebraSection _ H = regularAlgebra PrLTensor.proj B) {D : SSet.{u}} {p : D ⟶ NFin.{u}}
    {c : catElements (PrLTensor.algebraDiagram B) ⟶ D}
    (h : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) p c) : IsAlgebraOver B H p c := by
  have e : mapDiagram (forgetLinear B) (fst _ _ ≫ regularAlgebra PrLTensor.proj B) =
      SSet.uliftFunctor.{u + 1, u}.map (fst _ _) ≫ PrLTensor.algebraDiagram B :=
    congrArg (fun r => SSet.uliftFunctor.{u + 1, u}.map (fst NFin.{u} Δ[1]) ≫ NFin.ofULift ≫ r ≫
      PrLTensor.inclusion ≫ CatInftyTimes.product) regularAlgebra_comp_forgetLinear
  refine ⟨fst _ _ ≫ regularAlgebra PrLTensor.proj B, ?_, ?_, ?_, algebraDiagram_eq rfl,
    isMapOfEnds_of_constant h e _⟩
  · rw [Category.assoc, regularAlgebra_comp_proj, Category.comp_id]
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc, hH]

end FurtherTheory
