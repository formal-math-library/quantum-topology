import Canon.Lemmas.InfinityCat.CommutativeModules.TrivialLift
import Canon.Lemmas.InfinityCat.ModuleCategory.AssociatedEnds
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialCentre

/-!
# Algebras over the unit of the presentable infinity-categories

A commutative algebra `B` in `Pr^L` is the unit if it carries all maps of pointed finite sets to
coCartesian edges.  Then every symmetric monoidal presentable infinity-category is in one way an
algebra among those that are linear over `B`: it has a symmetric monoidal functor from `B`.

## Main results

* `FurtherTheory.exists_isMapOfEnds_of_isClassifyingEquivalence`
* `FurtherTheory.exists_isAlgebraOver_of_isTrivial`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace FurtherTheory

open InfinityCat

/-- **The target of a map between the ends** may be every fibration that the restriction of the
diagram to the last end classifies. -/
theorem exists_isMapOfEnds_of_isClassifyingEquivalence {K Y : SSet.{u}} [Quasicategory K]
    {q : Y ⟶ K} {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {φ φ' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (hφ : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ) {c : catElements φ' ⟶ Y}
    (h : IsClassifyingEquivalence φ' q c)
    (hχ : AreNaturallyEquivalent (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ) φ') :
    ∃ f, IsMapOfEnds (catElements.proj χ) (firstPart hφ) q f := by
  have hP := isCoCartesianFibration_catElementsProj χ
  have hφ' := isCoCartesianFibration_catElementsProj φ'
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hχ
  obtain ⟨b, hb⟩ := lastPart.exists_isEquivalenceOver hP
    (isPullback_elementsPull CatObj.forget ι₁ χ)
  obtain ⟨t, ht, -⟩ := (ha.comp hb hφ').exists_inverse hφ'
  have := h.1.1
  exact exists_isMapOfEnds_of_lastPart hP (isPullback_firstPart hφ) h.1
    (ht.comp h.2 (isCoCartesianFibration_lastPart hP))

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌} {C : SSet.{u}} {qC : C ⟶ NFin.{u}}

/-- A map of algebras from `B` to one that `C` classifies is a functor to `C`. -/
theorem exists_isAlgebraOver_of_map
    {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}
    {G : NFin.{u + 1} ⊗ Δ[1] ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B}
    (hG : G ≫ commutativeModulesOver.proj PrLTensor.proj B = fst _ _)
    (hO : ι₀ ≫ G = regularAlgebra PrLTensor.proj B) (hH : ι₁ ≫ G = algebraSection _ H)
    {s : NFin.{u + 1} ⟶ PrLTensor.{w, u}}
    (hs : AreNaturallyEquivalent (algebraSection _ H ≫ forgetLinear B) s)
    {c : catElements (PrLTensor.diagram s) ⟶ C}
    (hc : IsClassifyingEquivalence (PrLTensor.diagram s) qC c) :
    ∃ f, IsAlgebraOver B H qC f := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have h := (hs.comp_right (PrLTensor.inclusion ≫ CatInftyTimes.product)).comp_left NFin.ofULift
  rw [← hH] at h
  obtain ⟨f, hf⟩ := exists_isMapOfEnds_of_isClassifyingEquivalence (algebraDiagram_eq hO) hc h
  exact ⟨f, G, hG, hO, hH, algebraDiagram_eq hO, hf⟩

variable [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
  [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)]

/-- **Every symmetric monoidal presentable infinity-category is an algebra over the unit.** -/
theorem exists_isAlgebraOver_of_isTrivial
    (hB : ∀ e, IsCoCartesianEdge PrLTensor.proj ((algebraSection PrLTensor.proj B).app (op ⦋1⦌) e))
    {H₀ : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
    {c : catElements (PrLTensor.algebraDiagram H₀) ⟶ C}
    (hc : IsClassifyingEquivalence (PrLTensor.algebraDiagram H₀) qC c) :
    ∃ (f : catElements (PrLTensor.algebraDiagram B) ⟶ C)
      (H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌),
      IsAlgebraOver B H qC f ∧ AreNaturallyEquivalentOver PrLTensor.proj
        (algebraSection PrLTensor.proj H₀) (algebraSection _ H ≫ forgetLinear B) := by
  have := PrLTensor.innerFibration_proj.{w, u}
  obtain ⟨t, ht, hst⟩ := commutativeModulesOver.exists_algebra_of_isTrivial hB
    (isOperadMap_algebraSection PrLTensor.proj H₀)
  obtain ⟨H, rfl⟩ := exists_algebraSection_eq ht
  obtain ⟨G, hG, hO, hH⟩ := exists_map_of_isTrivial regularAlgebra_comp_proj
    isCoCartesianEdge_regularAlgebra ht.1
  obtain ⟨f, hf⟩ := exists_isAlgebraOver_of_map hG hO hH hst.areNaturallyEquivalent.symm hc
  exact ⟨f, H, hf, hst⟩

end FurtherTheory
