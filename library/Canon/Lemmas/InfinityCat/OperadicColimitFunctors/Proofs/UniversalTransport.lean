import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Basic
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Square
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.UniversalEdges

/-!
# Transport along coCartesian edges of families is universal

Let `A` be a homotopy between two diagrams of finite families of presentable `∞`-categories, whose
component at every vertex is coCartesian over the multiplication that collects the family into one
member. The products of the families form a coCartesian fibration over either end, and transport
along `A` is a functor `θ` between the two. Restriction along `θ` is an equivalence from the
functors that preserve colimits on every fibre over the second end to those that preserve them
separately in each variable on every fibre over the first
(`InfinityCat.PrLTensor.isEquivalenceBetween_of_transport`).
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat

/-- The edge over `{k} × Δ¹` of a diagram on a cylinder. -/
abbrev liftedCylinderEdge {K : SSet.{u}} (k : K _⦋0⦌) :
    Edge (X := SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1])) ⟨ι₀.app _ k⟩ ⟨ι₁.app _ k⟩ :=
  Edge.mk (ULift.up (cylinderEdgeAt k).edge) (congrArg ULift.up (cylinderEdgeAt k).src_eq)
    (congrArg ULift.up (cylinderEdgeAt k).tgt_eq)

/-- Preservation of colimits separately in each variable only depends on the functor up to natural
equivalence. -/
theorem PreservesColimitsSeparately.congr {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}}
    {E : SSet.{u}} [Quasicategory E] {F G : piSSet X ⟶ E} (hF : PreservesColimitsSeparately.{w} F)
    (h : AreNaturallyEquivalent F G) : PreservesColimitsSeparately.{w} G := fun i x =>
  (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (h.comp_left _)).1
    (hF i x)

namespace PrLTensor

open BarRealization PresentableFamily FurtherTheorems.SmallTensor

variable {K : SSet.{w + 1}} [Quasicategory K]
  (A : SSet.uliftFunctor.{w + 2, w + 1}.obj (K ⊗ Δ[1]) ⟶ PrLTensor.{w, w + 1})

/-- **Transport along coCartesian edges of families is universal.** -/
theorem isEquivalenceBetween_of_transport
    (hA : ∀ k, IsCoCartesianEdge proj.{w, w + 1} ((liftedCylinderEdge k).map A).edge)
    (hf : ∀ k, ∃ n, proj.{w, w + 1}.app _ ((liftedCylinderEdge k).map A).edge =
      (NFin.fold.{w + 2} n).edge)
    (hq : ∀ {s t : (SSet.uliftFunctor.{w + 2, w + 1}.obj K) _⦋0⦌} (e : Edge s t),
      SSet.PreservesSmallColimits.{w} (CatInfty.functor
        (e.map (SSet.uliftFunctor.{w + 2, w + 1}.map ι₁ ≫ A ≫ toCatInfty))).hom)
    {V : catElements (SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A ≫ toCatInfty) ⊗ Δ[1] ⟶
      catElements (A ≫ toCatInfty)}
    {θ : catElements (SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A ≫ toCatInfty) ⟶
      catElements (SSet.uliftFunctor.{w + 2, w + 1}.map ι₁ ≫ A ≫ toCatInfty)}
    (hV : V ≫ catElements.proj (A ≫ toCatInfty) = catElements.proj _ ▷ Δ[1])
    (hV₀ : ι₀ ≫ V = elementsPull CatObj.forget ι₀ (A ≫ toCatInfty))
    (hVc : ∀ x, IsCoCartesianEdge (catElements.proj (A ≫ toCatInfty))
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ V)))
    (hV₁ : θ ≫ elementsPull CatObj.forget ι₁ (A ≫ toCatInfty) = ι₁ ≫ V)
    (hθ : θ ≫ catElements.proj _ = catElements.proj _) {E : SSet.{w + 1}}
    (hE : IsCocompleteCategory.{w} E) :
    IsEquivalenceBetween ((pre θ).app E)
      (cocontinuousOnValues.{w} (SSet.uliftFunctor.{w + 2, w + 1}.map ι₁ ≫ A ≫ toCatInfty) E)
      (multilinearOnValues.{w} (SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A) E) := by
  obtain ⟨_, -⟩ := id hE
  obtain ⟨hc, hv⟩ := areNaturallyEquivalent_of_transport (A ≫ toCatInfty) hV hV₀ hVc hV₁ hθ
  let q₀ := SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A ≫ toCatInfty
  let q₁ := SSet.uliftFunctor.{w + 2, w + 1}.map ι₁ ≫ A ≫ toCatInfty
  let β₀ : ∀ k, piSSet
      (toCatFamily (familyAt (SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A) k)).member ⟶
        (fibre (catElements.proj q₀) k : SSet.{w + 1}) := fun k =>
    elements.fibreInclusion CatObj.forget q₀ k
  let T : ∀ k, Set (((ihom (fibre (catElements.proj q₀) k : SSet.{w + 1})).obj E) _⦋0⦌) := fun k =>
    {G | PreservesColimitsSeparately.{w} (β₀ k ≫ homOfVertex G)}
  have hfib : ∀ k, IsEquivalenceBetween ((pre (fibreMap θ hθ k)).app E)
      (cocontinuousMaps.{w} (fibre (catElements.proj q₁) k : SSet.{w + 1}) E) (T k) := fun k => by
    obtain ⟨n, hn⟩ := hf k
    refine isEquivalenceBetween_pre_of_square (isEquivalence_fibreInclusion q₀ k)
      (isEquivalence_fibreInclusion q₁ k) (hv k)
      (c' := fun F => PreservesColimitsSeparately.{w}
        (X := (toCatFamily (familyAt (SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A) k)).member) F)
      (fun G => Iff.rfl) (fun e h => PreservesColimitsSeparately.congr h e)
      (isEquivalenceBetween_of_isCoCartesianEdge ((liftedCylinderEdge k).map A) (hA k) hn hE)
  have hT : ∀ k, T k = extendedFunctors.{w} E hθ k := fun k =>
    eq_extendedFunctors (fun G G' e h => PreservesColimitsSeparately.congr h (e.comp_left _))
      (hfib k)
  have key := isEquivalenceBetween_pre_of_fibres (E := E) hθ
    (isCoCartesianFibration_catElementsProj q₀) hq hc fun k => hT k ▸ hfib k
  refine cast (congrArg (IsEquivalenceBetween _ _) (Set.ext fun G => ?_)) key
  refine and_congr ((mem_invertingFunctors_iff_homOfVertex _ G).trans
    (forall₂_congr fun a _ => isInvertibleEdge_iff_edge (Edge.mk' ((homOfVertex G).app _ a))))
      (forall_congr' fun k => ?_)
  · rw [← hT]
    change PreservesColimitsSeparately.{w} (β₀ k ≫ homOfVertex _) ↔ _
    rw [homOfVertex_pre]
    exact Iff.rfl

end PrLTensor

end InfinityCat
