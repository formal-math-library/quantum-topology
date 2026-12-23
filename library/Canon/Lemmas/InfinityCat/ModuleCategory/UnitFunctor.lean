import Canon.Lemmas.InfinityCat.CommutativeModules.UnitSquare
import Canon.Lemmas.InfinityCat.ModuleCategory.BaseAlgebra
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEndsUnique

/-!
# The functor of a commutative algebra over another one

Let `B` be a commutative algebra among presentable infinity-categories.  A commutative algebra among
the presentable infinity-categories that are linear over `B` is a symmetric monoidal
infinity-category with a symmetric monoidal functor from `B`, its unit.  Every algebra has such a
functor, and it is unique up to an equivalence of its targets.

## Main results

* `FurtherTheory.exists_isAlgebraOver`
* `FurtherTheory.IsAlgebraOver.exists_isEquivalenceOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open InfinityCat.commutativeModules

noncomputable section

namespace FurtherTheory

/-- The diagram of infinity-categories of a square in `Pr^L`. -/
def squareDiagram (T : (NFin.{u + 1} ⊗ Δ[1]) ⊗ Δ[1] ⟶ PrLTensor.{w, u}) :
    SSet.uliftFunctor.{u + 1, u}.obj ((NFin.{u} ⊗ Δ[1]) ⊗ Δ[1]) ⟶ CatInfty.{u} :=
  (LeftStraighten.Family.uliftTensorIso (NFin.{u} ⊗ Δ[1]) ⦋1⦌).inv ≫
    (LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ▷ Δ[1] ≫
      NFin.ofULift ▷ Δ[1] ▷ Δ[1] ≫ T ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The start of a map in `Pr^L`. -/
theorem map_ι₀_mapDiagram (D : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u}) :
    SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram (𝟙 _) D = PrLTensor.diagram (ι₀ ≫ D) := rfl

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {G : NFin.{u + 1} ⊗ Δ[1] ⟶ commutativeModulesOver PrLTensor.proj B}
  (hG : G ≫ commutativeModulesOver.proj PrLTensor.proj B = fst _ _)

/-- The unit of an algebra starts at `B`. -/
theorem algebraDiagram_eq_unit : PrLTensor.algebraDiagram B =
    SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram (𝟙 _) (ι₁ ≫ unitSquare hG) := by
  have e : ι₀ ≫ ι₁ ≫ unitSquare hG = algebraSection PrLTensor.proj B := by
    rw [← reassoc_of% SSet.ι₁_comp (ι₀ : NFin.{u + 1} ⟶ _), ι₀_whiskerRight_unitSquare,
      ι₁_fst_assoc]
  exact (congrArg PrLTensor.diagram e.symm).trans (map_ι₀_mapDiagram _).symm

/-- **A map of algebras from `B` is the unit**: both have the same functor. -/
theorem exists_isMapOfEnds_unit (hG₀ : ι₀ ≫ G = regularAlgebra PrLTensor.proj B)
    (h₁ : PrLTensor.algebraDiagram B =
      SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram (forgetLinear B) G)
    {D : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u}} (hD : D = ι₁ ≫ unitSquare hG)
    (h₂ : PrLTensor.algebraDiagram B =
      SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram (𝟙 _) D) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ NFin.{u}) (f : _ ⟶ Y),
      IsMapOfEnds (catElements.proj (mapDiagram (forgetLinear B) G)) (firstPart h₁) q f ∧
        IsMapOfEnds (catElements.proj (mapDiagram (𝟙 _) D)) (firstPart h₂) q f :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exists_isMapOfEnds_of_diagram (χ := squareDiagram (unitSquare hG))
    (congrArg (mapDiagram (𝟙 _)) (ι₀_unitSquare hG hG₀)).symm
    (congrArg (mapDiagram (𝟙 _)) (ι₀_whiskerRight_unitSquare hG)).symm
    (congrArg (mapDiagram (𝟙 _)) (ι₁_whiskerRight_unitSquare hG)).symm
    (congrArg (mapDiagram (𝟙 _)) hD) h₁ h₂

variable {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}

/-- **The functor of an algebra over `B` is unique** up to an equivalence of its targets. -/
theorem IsAlgebraOver.exists_isEquivalenceOver {C C' : SSet.{u}} {qC : C ⟶ NFin.{u}}
    {qC' : C' ⟶ NFin.{u}} {f : catElements (PrLTensor.algebraDiagram B) ⟶ C}
    {f' : catElements (PrLTensor.algebraDiagram B) ⟶ C'} (h : IsAlgebraOver B H qC f)
    (h' : IsAlgebraOver B H qC' f') :
    ∃ y : C ⟶ C', IsEquivalenceOver qC qC' y ∧ AreNaturallyEquivalentOver qC' f' (f ≫ y) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, hG, hO, hH, hφ, h⟩ := h
  obtain ⟨G', hG', hO', hH', hφ', h'⟩ := h'
  obtain ⟨Y, q, g, h₁, h₂⟩ := exists_isMapOfEnds_unit hG hO hφ rfl (algebraDiagram_eq_unit hG)
  obtain ⟨Y', q', g', h₁', h₂'⟩ := exists_isMapOfEnds_unit hG' hO' hφ'
    (ι₁_unitSquare hG hG' (hH.trans hH'.symm)) (algebraDiagram_eq_unit hG)
  have hP (χ : SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ Δ[1]) ⟶ CatInfty.{u}) :=
    isCoCartesianFibration_catElementsProj χ
  obtain ⟨y₁, hy₁, e₁⟩ := h.exists_isEquivalenceOver (hP _) (isPullback_firstPart _) h₁
  obtain ⟨y₂, hy₂, e₂⟩ := h₂.exists_isEquivalenceOver (hP _) (isPullback_firstPart _) h₂'
  obtain ⟨y₃, hy₃, e₃⟩ := h₁'.exists_isEquivalenceOver (hP _) (isPullback_firstPart _) h'
  have hC := (h.isAssociatedMap (hP _) (isPullback_firstPart _)).2.isCoCartesianFibration (hP _)
  have hC' := (h'.isAssociatedMap (hP _) (isPullback_firstPart _)).2.isCoCartesianFibration (hP _)
  have hy := hy₂.comp hy₃ (hy₁.isCoCartesianFibration hC)
  have := hC'.1
  refine ⟨y₁ ≫ y₂ ≫ y₃, hy₁.comp hy hC, ?_⟩
  have e₁' := CatTransfer.areNaturallyEquivalentOver_comp_right (y₂ ≫ y₃) hy.1 e₁
  have e₂' := CatTransfer.areNaturallyEquivalentOver_comp_right y₃ hy₃.1 e₂
  rw [Category.assoc] at e₁' e₂'
  exact CatTransfer.areNaturallyEquivalentOver_trans hC' e₃
    (CatTransfer.areNaturallyEquivalentOver_trans hC' e₂' e₁')

variable (H) in
/-- **Every algebra over `B` has a functor from `B`.** -/
theorem exists_isAlgebraOver : ∃ (C : SSet.{u}) (qC : C ⟶ NFin.{u}) (f : _ ⟶ C),
    IsAlgebraOver B H qC f := by
  obtain ⟨G, hG, hO, hH⟩ := exists_map_regularAlgebra (isOperadMap_algebraSection _ H).1
  have hP := isCoCartesianFibration_catElementsProj (mapDiagram (forgetLinear B) G)
  have hl := isCoCartesianFibration_lastPart hP
  have := hl.1
  obtain ⟨f, hf⟩ := exists_isMapOfEnds_of_lastPart hP (isPullback_firstPart (algebraDiagram_eq hO))
    hl (CatTransfer.isEquivalenceOver_refl _)
  exact ⟨_, _, f, G, hG, hO, hH, algebraDiagram_eq hO, hf⟩

end FurtherTheory

end
