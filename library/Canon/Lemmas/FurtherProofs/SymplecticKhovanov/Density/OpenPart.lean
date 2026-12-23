/-
Discs that are regular in a manifold are regular in its open parts.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenSection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.RestingRegular

/-!
# Regular structures on open parts

A disc of an open part of a manifold that is cut out in the manifold is cut out in this part.  So a
structure on a suspension is regular when it extends to one for which the discs that leave the
region of rest are regular.

## Main results

* `SymplecticKhovanov.exists_isCutOutWithIndex_of_comp`: discs of an open part.
* `SymplecticKhovanov.isRegularFor_of_comp`: regular structures on an open part of a suspension.
-/

open Set Metric HeegaardFloer FloerAnalysis SeidelSmith Function
open EmbeddedKahler (IsCutOutWithIndex)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SymplecticKhovanov

section Disc

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Discs of an open part** that are regular in the manifold are cut out in this part. -/
theorem exists_isCutOutWithIndex_of_comp [T2Space Z]
    (hj : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) (hi : Injective j)
    (hKA : IntertwinesPaths j K A) (hα : j ⁻¹' Tα = Aα) (hβ : j ⁻¹' Tβ = Aβ)
    (hT : IsStraightPair (d := d) Aα Aβ) (hK : IsTamedPath Aα Aβ K)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) Z))
    (hT' : IsStraightPair (d := d) Tα Tβ) (hA : IsTamedPath Tα Tβ A)
    (hI' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hp : 2 < p) (hp' : p ≠ ⊤) {x y : Z} {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : IsDiscBetween Aα Aβ K x y u)
    (h : IsDiscBetween Tα Tβ A (j x) (j y) (j.comp u) →
      IsRegularDisc p A Tα Tβ (j x) (j y) (j.comp u)) :
    ∃ k, IsCutOutWithIndex K (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Aα Aβ x y) u k := by
  subst hα hβ
  have hc := isCrossedSection_of_isLocalDiffeomorph (Tα := Tα) (Tβ := Tβ) hj hi hKA
  have hu' := (⟨hK.1, hu.isWhitneyDisk, rfl, hu.isHolomorphicDisk⟩ : u ∈ moduliSpace
    𝓘(ℝ, Fin d → ℂ) K (j ⁻¹' Tα) (j ⁻¹' Tβ) x y (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩))
  have hju := hc.comp_mem_moduliSpace hA.1 hu'
  obtain ⟨n, r, ⟨m, k, ψ, Q, C⟩, hr, hm, hl, hm₀, -, hb⟩ :=
    hT'.exists_isCutOutWithIndex hA hI' hu.left_mem hu.right_mem hju hp hp'
      (h ⟨hu.left_mem, hu.right_mem, hju.2.1, hju.2.2.2⟩)
  obtain rfl : m = 0 := hm₀
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ :=
    hT.exists_sectionChart hK p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  refine ⟨_, (hT.isCutOutWithIndex_iff hK hI hp hp' hu hΦ hξ _).2 ⟨?_, rfl⟩⟩
  obtain ⟨hr', hlin⟩ := hT.linearisation_eq hK hp hp' hu hΦ hξ
  obtain ⟨hm', hl'⟩ := hT.isLinearization_section hK hp hp' hu hΦ hξ
  set r' := Transverse.chartRep Φ K (CR.rep ξ)
  obtain ⟨hR', hF'⟩ := hT.realises_isFredholm hK hI hp hp' hr' hu.left_mem hu.right_mem
  have hs := surjOn_operator_of_frame hA.1 hr (hc.isOver_crossedRep hr')
    (fun q hq => show j (r'.map q) = r.map q by
      rw [hm' q hq, hm q hq, MaslovTransport.diskExtension_comp]) hl
    (isLinearization_crossedRep_trivialSplitting hj hi hKA hu' hr' hm' hl') fun g hg => by
        obtain ⟨ξ, ⟨hξ, hξg, -⟩, -⟩ := (isFraming_zero_iff.1 hb).2.2.2 g hg 0
        exact ⟨ξ, hξ, hξg⟩
  rw [hlin]
  refine (StripIndex.surjective_iff _ hR' hF').2 fun g hg => ?_
  obtain ⟨η, hη, hηg⟩ := hs hg
  exact ⟨η, hη, (hc.fst_operator_crossedRep r' hη.1.2.1).symm.trans hηg⟩

end Disc

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Z X : Type}
  [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [T2Space Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι : Z → E}
  {F F' : ℝ → Z → Z} {L V : Set Z} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {O : Set (Z × PlanePair)} {K : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (Z × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {Tα Tβ : Set (X × PlanePair)}

/-- **Regular structures on an open part of a suspension.** -/
theorem isRegularFor_of_comp (hK : IsSuspension J O K) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hF : IsExactMotion (d := d) ι F F' V)
    (h₀ : IsRegularFor (J 0) L (F 0 '' V)) (h₁ : IsRegularFor (J 1) L (F 1 '' V))
    {j : C(Z × PlanePair, X × PlanePair)}
    (hj : IsLocalDiffeomorph 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞ j)
    (hi : Injective j) (hjs : ∀ p, (j p).2 = p.2) (hKA : IntertwinesPaths j K A)
    (hα : j ⁻¹' Tα = restingSet L) (hβ : j ⁻¹' Tβ = movingSet F V)
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L) (movingSet F V))
    (hKt : IsTamedPath (restingSet L) (movingSet F V) K)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (complexStructurePath (d := d + (1 + 1)) (Z × PlanePair)))
    (hT' : IsStraightPair (d := d + (1 + 1)) Tα Tβ) (hA : IsTamedPath Tα Tβ A)
    (hI' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (complexStructurePath (d := d + (1 + 1)) (X × PlanePair)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
      IsRegularDisc p A Tα Tβ x y u) :
    IsRegularFor K (restingSet L) (movingSet F V) := by
  rintro x hx y hy φ u ⟨-, hw, rfl, hh⟩
  have hu : IsDiscBetween (restingSet L) (movingSet F V) K x y u := ⟨hx, hy, hw, hh⟩
  by_cases hrest : ∀ z, (u z).2 ∈ restRegion
  · exact hK.exists_isCutOutWithIndex_of_rest hF hO h₀ h₁ hu hrest
  · exact exists_isCutOutWithIndex_of_comp hj hi hKA hα hβ hT hKt hI hT' hA hI' hp hp' hu fun h =>
      hreg _ _ _ h ((not_forall.1 hrest).imp fun z hz => (hjs (u z)).symm ▸ hz)

end SymplecticKhovanov
