import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepIsofibration

/-!
# Sections at the positions of colours are those of the colours

Restriction of sections over a tuple to the kept parts factors through the sections at the kept
positions by an equivalence, when the kept points at each of them are equivalent to all points.
For the automorphic spaces: sections at the positions of colours of a tuple are the sections of
the local spaces over its colours.

## Main results

* `LanglandsTheory.exists_isEquivalence_keepSections`
* `LanglandsTheory.exists_isEquivalence_keepColourSections`
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsSpectral (constantChain vertexBase vertexSections operationPoints keepSections
  whiskerLeft_keepSections keepPoints_base leftFibrations_localOperations quasicategory_moduleBase)

noncomputable section

namespace LanglandsTheory

section

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') {p : E ⟶ B ⊗ NFin.{w}} (σ₀ : ComposableArrows O 0)

/-- **Restriction to kept parts is an equivalence on sections at the kept positions**, when at
each of them the kept points are equivalent over the base to all points. -/
theorem exists_isEquivalence_keepSections [Quasicategory (B ⊗ NFin.{w})] (hp : InnerFibration p)
    (hκ : ∀ a, IsEquivalenceOver (operationPoints.base ω' β' _) (operationPoints.base ω β _)
      (keptPointsAt ι α hω (keptOperationAt ι σ₀ a))) :
    ∃ F : MarkedPair.sectionsOver p ((positionRegion ω σ₀ (keptPosition ι σ₀)).ι ≫
        vertexBase ω β σ₀) ⟶ vertexSections ω' β' p (σ₀ ⋙ Φ),
      InfinityCat.IsEquivalence F ∧
        MarkedPair.restriction p (positionRegion ω σ₀ (keptPosition ι σ₀)).ι rfl ≫ F =
          keepSections ι p α hω hβ σ₀ := by
  obtain ⟨g, hg, hdesc⟩ := descends_keep ι α hω hβ p σ₀ hp hκ
  have h : g ≫ (positionRegion ω σ₀ (keptPosition ι σ₀)).ι ≫ vertexBase ω β σ₀ =
      vertexBase ω' β' (σ₀ ⋙ Φ) := by
    rw [reassoc_of% hg]
    exact keepPoints_base ι α hω hβ σ₀ 0
  refine ⟨MarkedPair.restriction p g h, (MarkedPair.descends_iff_isEquivalence h).1 hdesc,
    MarkedPair.sectionsAt_hom_ext ?_⟩
  rw [MarkedPair.restriction_comp, MarkedPair.restriction_family]
  refine Eq.trans ?_ (whiskerLeft_keepSections ι p α hω hβ σ₀).symm
  exact congrArg (fun a => a ▷ _ ≫ _) hg

end

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **Sections at the positions of colours of a tuple are those of the local spaces over its
colours**, through restriction to the colours. -/
theorem exists_isEquivalence_keepColourSections
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0) :
    ∃ F : MarkedPair.sectionsOver (moduleFamilyProj k)
        ((positionRegion (globalOperations χ hχ) σ₀
          (keptPosition HeckeActionOperad.algebraEmbedding σ₀)).ι ≫
          vertexBase (globalOperations χ hχ)
            (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) σ₀) ⟶
        vertexSections
          (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (σ₀ ⋙ HeckeActionOperad.algebraPart),
      InfinityCat.IsEquivalence F ∧
        MarkedPair.restriction (moduleFamilyProj k) (positionRegion (globalOperations χ hχ) σ₀
          (keptPosition HeckeActionOperad.algebraEmbedding σ₀)).ι rfl ≫ F =
          keepSections HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
            (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
            (pullback.lift_snd _ _ _) σ₀ := by
  have := quasicategory_moduleBase k
  exact exists_isEquivalence_keepSections _ _ _ _ σ₀ (isCoCartesianFibration_moduleFamilyProj k).1
    fun a => isEquivalenceOver_keptPointsAt_keptColourDgPoints χ hχ hL _

end LanglandsTheory

end
