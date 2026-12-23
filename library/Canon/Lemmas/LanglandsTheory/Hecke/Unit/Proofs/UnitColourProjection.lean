import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveLifts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourActs
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.SupportedArrows

/-!
# A colour of class one supported on trivial modifications acts as the projection

For a reductive group half-twisted objects have universal lifts and universal edges are initial.
So a colour acts as the projection over the sources when the sheaf of its value on the chains with
trivial modification has the class one, it is acyclic away from them, and pullback along trivial
modifications is bijective on arrows out of sheaves acyclic away from them.

## Main results

* `LanglandsTheory.actsAsProjection_satakeFamily_of_supported`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands CartesianMonoidalCategory
  LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hH : HopfAlgebra.IsReductive k H) (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hH hG hL hA

/-- **A colour of class one supported on trivial modifications acts as the projection**, for a
reductive group. -/
theorem actsAsProjection_satakeFamily_of_supported {n : ℕ}
    (v : (colourFibre (representationFamily.proj X BG) (heckeObject.{u + 1} n)) _⦋0⦌)
    (hclass : ∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} n) v₀),
      (S.app _ v.1).1 = (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex
        (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)) →
      ∀ x : (Prestack.QCoh
          (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌,
        (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀ →
          Prestack.sheafClass x = 1)
    (hzero : ∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} n) v₀),
      (S.app _ v.1).1 = (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex
        (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)) →
      ∀ T y, ClassicalPrestack.classicalPointAt y ∈
          Kashiwara.avoiding _ (trivialLocus χ hχ n hG) → ∀ (j : ℤ) a,
        ((tupleOf ((colourValue χ hχ n hv₀).app _ (colourImage χ hχ n hG T y))).obj a
          ).toDGModule.HomologyVanishes j)
    (hbij : ∀ [Quasicategory
        (QCoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1})]
      {M N : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)},
      (∀ y, ClassicalPrestack.classicalPointAt y ∈
          Kashiwara.avoiding _ (trivialLocus χ hχ n hG) → ∀ (i : ℤ) a,
        ((valueTuple _ M.as.as y).obj a).toDGModule.HomologyVanishes i) →
      ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ n hG)).app M = 𝟙 M →
      ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ n hG)).app N = 𝟙 N →
      Function.Bijective ((sheafPullback
        (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG))).map : (M ⟶ N) → _)) :
    ActsAsProjection (satakeFamily_colours_proj hχ hS) n v := by
  obtain ⟨v₀, hv₀, hv⟩ := exists_colourSection hS v
  have := quasicategory_qcoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham
  exact actsAsProjection_satakeFamily_of_sheafClass hχ hS hG hL hA v hv₀ hv
    (Hecke.exists_halfTwisted_universalGlobalEdge_of_reductive hH χ hχ hG)
    (isInitialGlobalEdge_of_isUniversalGlobalEdge χ hχ hG) (hclass hv₀ hv)
    fun v' hv' _ hc hx T' _ g _ _ ψ hψ hc' hg =>
      existsUnique_supportedArrow χ hχ n hG hv₀ hbij (hzero hv₀ hv) v' hv' hc hx T' g ψ hψ hc' hg

end LanglandsTheory

end
