/-
The framed Floer cohomology of the product of the two-sphere and the circle.
-/
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology
import Canon.Lemmas.FurtherTheory.SkeinFloer.InfiniteCyclic
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleGroup
import Canon.Lemmas.Manifold3.HeegaardSphereCircle

/-!
# The framed Floer cohomology of the product of the two-sphere and the circle

The framed Lagrangians of a space with infinite cyclic fundamental group meet in a copy of
`SL₂(ℂ)`, so `HP_#` is the cohomology of `SL₂(ℂ)` shifted by three.

## Main results

* `FurtherTheory.SkeinFloer.hasFramedFloerRank_of_infiniteCyclic`
* `FurtherTheory.SkeinFloer.hasFramedFloerRank_sphereCircle`
-/

open FarTopology.SkeinFloer Manifold3 Metric

noncomputable section

namespace FurtherTheory.SkeinFloer

/-- **The framed Floer cohomology of a space with infinite cyclic fundamental group** and a
Heegaard splitting: rank one in the degrees `0` and `-3`, zero in the others. -/
theorem hasFramedFloerRank_of_infiniteCyclic (k : Type) [Field k] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y} (h : IsHeegaardSplitting g U₀ U₁)
    (hY : ∀ y : Y, Nonempty (FundamentalGroup Y y ≃* Multiplicative ℤ)) (i : ℤ) :
    HasFramedFloerRank k Y i (if i = 0 ∨ i = -3 then 1 else 0) := by
  have key : ∀ {g : ℕ} {U₀ U₁ : Set Y} (h : IsHeegaardSplitting g U₀ U₁)
      (μ : SplittingMarking g U₀ U₁), _ := fun h μ =>
    exists_and_rank_of_infiniteCyclic h μ
      (FreeGroup.mulEquivIntOfUnique.trans (hY μ.base.1).some.symm) k
  refine ⟨?_, fun g U₀ U₁ h => ?_⟩
  · obtain ⟨μ⟩ := nonempty_splittingMarking h
    obtain ⟨L, K, hK⟩ := (LagrangianFloer.FramedLagrangians.exists_isPerverseSheafOfPair_iff h k).2
      ⟨μ, (key h μ).1⟩
    exact ⟨g, U₀, U₁, h, L, K, hK⟩
  · refine (LagrangianFloer.FramedLagrangians.forall_rank_hypercohomology_eq_iff h k i _).2
      fun μ K hK => ((key h μ).2 K hK i).trans ?_
    split_ifs <;> simp

/-- **The framed Floer cohomology of `S² × S¹`** is a line in degree `0` and one in degree `-3`. -/
theorem hasFramedFloerRank_sphereCircle (k : Type) [Field k] (i : ℤ) :
    HasFramedFloerRank k (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) i
      (if i = 0 ∨ i = -3 then 1 else 0) :=
  hasFramedFloerRank_of_infiniteCyclic k isHeegaardSplitting_sphereCircle
    nonempty_fundamentalGroup_sphereCircle_mulEquiv i

end FurtherTheory.SkeinFloer

end
