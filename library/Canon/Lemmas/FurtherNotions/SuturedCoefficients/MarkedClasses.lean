/-
Lemmas only: classes of disks that avoid all marked points.
-/
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FurtherNotions.SuturedCoefficients.SelfCount

/-!
# Classes that avoid all marked points

Every region of a sutured diagram has a marked point.  So a class of disks with multiplicity zero
at all of them has the domain zero, which has no corners, and joins a generator to itself.  There
disks have no sign, so the signed count over such classes is zero.

## Main results

* `FurtherNotions.SuturedCoefficients.eq_of_avoids_marked`: the two generators agree.
* `FurtherNotions.SuturedCoefficients.signedCount_eq_zero_of_avoids_marked`: the count is zero.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured

namespace FurtherNotions.SuturedCoefficients

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {x y : D.Generator}

/-- **A class that avoids all marked points joins a generator to itself.** -/
theorem eq_of_avoids_marked
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    (h : ∀ p ∈ T.marked, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) p φ 0) : x = y := by
  classical
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hl : ∀ k, IsClosed ((range ∘ D.lower) k) := fun k =>
    (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
  have hu : ∀ k, IsClosed ((range ∘ D.upper) k) := fun k =>
    (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed
  have h₀ : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0 := fun q hq => by
    have hq' := hq
    rw [offCurves_eq] at hq'
    obtain ⟨z, hz, hzc⟩ := T.meetsEveryRegion q hq'
    rw [← offCurves_eq] at hzc
    rw [← hf.eq_of_mem_connectedComponentIn hl hu hq hzc]
    exact ((hf z (connectedComponentIn_subset _ _ hzc) 0).1 (h z hz)).symm
  have hcor := hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  refine Subtype.ext (SymmetricProductSpace.ext (Multiset.ext.2 fun p => ?_))
  by_cases hp : p ∈ (⋃ k, range (D.lower k)) ∩ ⋃ k, range (D.upper k)
  · obtain ⟨Ψ, hΨ, hax, hsum⟩ := hcor p hp
    have hchart := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have hq : ∀ j, f (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := fun j => h₀ _ (by
      rw [offCurves_eq]
      intro hm
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact (hchart.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
        (hk.imp (fun h => mem_iUnion.2 ⟨k, h⟩) fun h => mem_iUnion.2 ⟨k, h⟩))
    simp only [CornerChart.alternatingSum, hq] at hsum
    omega
  · have hmem : ∀ z : D.Generator, (SymmetricProductSpace.points z.1).count p = 0 := fun z => by
      refine Multiset.count_eq_zero.2 fun hz => hp ⟨?_, ?_⟩
      · obtain ⟨q, hq, hqz⟩ := z.2.1
        rw [← hqz, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hz
        obtain ⟨k, rfl⟩ := hz
        exact mem_iUnion.2 ⟨k, hq k⟩
      · obtain ⟨q, hq, hqz⟩ := z.2.2
        rw [← hqz, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hz
        obtain ⟨k, rfl⟩ := hz
        exact mem_iUnion.2 ⟨k, hq k⟩
    rw [hmem x, hmem y]

/-- **No signed disks avoid all marked points.** -/
theorem signedCount_eq_zero_of_avoids_marked [NeZero D.size] (J : T.Path) (or : T.Orientations)
    {P : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y →
      Prop}
    (hP : ∀ φ, P φ → ∀ p ∈ T.marked, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) p φ 0) : or.signedCount J.1 x y P = 0 := by
  by_cases hxy : x = y
  · subst hxy
    exact signedCount_self J or x P
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      hxy (eq_of_avoids_marked (hP φ h))

end FurtherNotions.SuturedCoefficients
