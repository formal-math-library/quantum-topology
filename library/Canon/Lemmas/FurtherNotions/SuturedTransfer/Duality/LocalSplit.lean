/-
Periodic domains near the crossings of a sutured diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.Orientations.FramedTori

/-!
# Periodic domains near the crossings

Near the crossings of a balanced diagram a periodic domain is the difference of two functions, one
constant near every point off the lower circles and one constant near every point off the upper
circles.

## Main results

* `FurtherNotions.SuturedTransfer.exists_eq_sub_near_crossings`: the two functions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Sutured Manifold3 FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- A function that splits locally along two sets with finitely many common points splits near
them. -/
theorem exists_eq_sub_of_isSplit {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}
    {φ : X → ℤ} (hA : IsClosed A) (hB : IsClosed B) (hfin : (A ∩ B).Finite) (h : IsSplit A B φ) :
    ∃ N, IsOpen N ∧ A ∩ B ⊆ N ∧ ∃ f g : X → ℤ,
      (∀ z ∈ N, z ∉ A → ∀ᶠ w in 𝓝 z, f w = f z) ∧ (∀ z ∈ N, z ∉ B → ∀ᶠ w in 𝓝 z, g w = g z) ∧
      ∀ z ∈ N, z ∉ A ∪ B → φ z = f z - g z := by
  choose U hU hpU f g hf hg hfg using h
  obtain ⟨V, hV, hdisj⟩ := hfin.t2_separation
  let N := ⋃ p ∈ A ∩ B, U p ∩ V p
  have hc : ∀ z ∈ N, ∃ p ∈ A ∩ B, z ∈ U p ∩ V p := fun z hz => by
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
    exact ⟨p, hp, hz⟩
  choose! c hcA hcU using hc
  have hnear : ∀ z ∈ N, ∀ᶠ w in 𝓝 z, c w = c z := fun z hz => by
    filter_upwards [((hU _).inter (hV _).2).mem_nhds (hcU z hz)] with w hw
    have hwN : w ∈ N := mem_biUnion (hcA z hz) hw
    exact hdisj.elim_set (hcA w hwN) (hcA z hz) w (hcU w hwN).2 hw.2
  refine ⟨N, isOpen_biUnion fun p _ => (hU p).inter (hV p).2, fun p hp =>
    mem_biUnion hp ⟨hpU p, (hV p).1⟩, fun z => f (c z) z, fun z => -g (c z) z, fun z hz hzA => ?_,
    fun z hz hzB => ?_, fun z hz hzAB => ?_⟩
  · filter_upwards [hnear z hz, ((hf (c z)).continuousAt (((hU _).sdiff hA).mem_nhds
      ⟨(hcU z hz).1, hzA⟩)).eventually_mem (mem_nhds_discrete.2 (mem_singleton _))] with w hw hw'
    rw [hw]
    exact hw'
  · filter_upwards [hnear z hz, ((hg (c z)).continuousAt (((hU _).sdiff hB).mem_nhds
      ⟨(hcU z hz).1, hzB⟩)).eventually_mem (mem_nhds_discrete.2 (mem_singleton _))] with w hw hw'
    rw [hw]
    exact congrArg _ hw'
  · rw [sub_neg_eq_add]
    exact hfg (c z) z ⟨(hcU z hz).1, hzAB⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {b : Set D.Surface} {P : D.Surface → ℤ}

/-- **A periodic domain splits near the crossings.** -/
theorem exists_eq_sub_near_crossings
    (hP : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) b P) :
    ∃ N, IsOpen N ∧ circleSet D.lower ∩ circleSet D.upper ⊆ N ∧ ∃ A B : D.Surface → ℤ,
      (∀ z ∈ N, z ∉ circleSet D.lower → ∀ᶠ w in 𝓝 z, A w = A z) ∧
      (∀ z ∈ N, z ∉ circleSet D.upper → ∀ᶠ w in 𝓝 z, B w = B z) ∧
      ∀ z ∈ N, z ∉ circleSet D.lower ∪ circleSet D.upper → P z = A z - B z := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hac : IsClosed (circleSet D.lower) := isClosed_iUnion_of_finite ha.isClosed_range
  have hbc : IsClosed (circleSet D.upper) := isClosed_iUnion_of_finite hb.isClosed_range
  exact exists_eq_sub_of_isSplit hac hbc (finite_curves_inter ha hb D.crosses)
    (isSplit_of_isPeriodicDomain hac hbc
      (fun p hp => MOV.exists_isCrossingChart_of_crosses ha hb D.crosses hp) hP)

end FurtherNotions.SuturedTransfer

end
