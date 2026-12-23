/-
The domains of the curves of index one are rigid domains.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EndSum
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains

/-!
# The domains of the curves of index one

The domain of a curve is positive and meets each sector at the puncture once for every chord over
it.  So the domain of a curve of index one, read as zero on the curves of the diagram, is a rigid
domain; it is the class of every moduli space the curve lies in.

## Main results

* `FloerTheory.BorderedNice.indicator_mem_rigidDomains`: the domain of a curve of index one.
* `FloerTheory.BorderedNice.curveCount_eq_ncard`: the count is the number of rigid domains.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer

noncomputable section

namespace FloerTheory.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {V : Set H.Surface}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {n : H.Surface → ℤ}

/-- A function with corner jumps keeps them when its values on the curves are changed. -/
theorem hasCornerJumps_congr {n' : H.Surface → ℤ} (h : EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ)
    (hn : IndexAdditivity.HasCornerJumps n x y) : IndexAdditivity.HasCornerJumps n' x y := by
  intro p hp
  obtain ⟨Ψ, hΨ, hax, halt⟩ := hn p hp
  refine ⟨Ψ, hΨ, hax, ?_⟩
  have hu := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hval : ∀ j, n' (quadrantPoint (CornerChart.onUniv Ψ) j) =
      n (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => by
    have h' := hu.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    rw [← compl_eq_univ_sdiff] at h'
    exact (h h').symm
  simpa only [CornerChart.alternatingSum, hval] using halt

/-- **The domain of a curve of index one**, read as zero on the curves, is a rigid domain. -/
theorem indicator_mem_rigidDomains (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hn : H.IsDomain u n) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hi : H.embeddedIndex x y n ρs = 1) :
    (H.alphaSet ∪ H.betaSet)ᶜ.indicator n ∈ BorderedPairing.rigidDomains H x y ρs := by
  classical
  have hpos := Boundedness.isPositiveDomain_of_isCurve hc hJ hn
  have hval : EqOn ((H.alphaSet ∪ H.betaSet)ᶜ.indicator n) n (H.alphaSet ∪ H.betaSet)ᶜ :=
    fun a ha => indicator_of_mem ha n
  refine ⟨fun a ha => indicator_of_notMem (not_not.2 ha) n, ⟨fun a ha b hb => ?_, fun a ha => ?_,
    fun a ha => ?_, hasCornerJumps_congr hval.symm hpos.corners⟩, fun j => ?_, ?_⟩
  · rw [hval ha, hval (connectedComponentIn_subset _ _ hb)]
    exact hpos.eq_on_regions a ha b hb
  · rw [hval ha]
    exact hpos.nonneg a ha
  · rw [indicator_apply]
    split_ifs
    exacts [hpos.baseRay a ha, rfl]
  · rw [hval (H.sectorPoint_notMem j), Strips.Adjunction.domain_sectorPoint
      (Strips.isSimpleCurve_of_isCurve hc) hV (fun s hs a ha b => (hJ.2 s hs).2 a ha b) hn j,
      BorderedPairing.sectorProfile, ← Fin.sum_univ_fun_getElem ρs fun ρ =>
        (ρ.filter fun c => (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2).card, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_boole]
  · rw [embeddedIndex_congr hval]
    exact hi

/-- **The count of rigid domains.**  Where each rigid domain has one point, the count is their
number. -/
theorem curveCount_eq_ncard (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hone : ∀ n ∈ BorderedPairing.rigidDomains H x y ρs,
      ∃ P, H.imageModuliSpace J x y n ρs = {P}) :
    H.curveCount J x y ρs = (BorderedPairing.rigidDomains H x y ρs).ncard := by
  have hmem : ∀ (n) (hn : n ∈ BorderedPairing.rigidDomains H x y ρs),
      (hone n hn).choose ∈ H.imageModuliSpace J x y n ρs := fun n hn =>
    singleton_subset_iff.1 (hone n hn).choose_spec.ge
  rw [AnalyticBorderedDiagram.curveCount_eq_imageCount ⟨V, hV, hJ⟩]
  refine congrArg Nat.cast (Set.ncard_congr (fun n hn => (hone n hn).choose) ?_ ?_ ?_).symm
  · exact fun n hn => ⟨n, hn.2.2.2, hmem n hn⟩
  · intro n n' hn hn' he
    funext a
    by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
    · rw [hn.1 a ha, hn'.1 a ha]
    · exact eqOn_of_mem_moduliSpace (hmem n hn) (he ▸ hmem n' hn') ha
  · rintro P ⟨n, hi, hP⟩
    obtain ⟨Γ, ⟨X, _, _, Pm, Pp, E, u, v, hc, hdom, rfl⟩, rfl⟩ := hP
    have hrigid := indicator_mem_rigidDomains hc hdom hV hJ hi
    refine ⟨_, hrigid, (eq_of_mem_singleton ((hone _ hrigid).choose_spec.subset ?_)).symm⟩
    exact moduliSpace_congr hrigid.2.1.eq_on_regions (fun a ha => (indicator_of_mem ha n).symm)
      ⟨_, ⟨X, _, _, Pm, Pp, E, u, v, hc, hdom, rfl⟩, rfl⟩

end FloerTheory.BorderedNice
