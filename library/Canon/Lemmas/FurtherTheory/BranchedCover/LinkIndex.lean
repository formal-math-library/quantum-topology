import Canon.Lemmas.FurtherTheory.BranchedCover.LocalModel
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Topology.BranchedCover.TubeMeridian

/-!
# Every point over a link has a branching index

* `FurtherTheory.hasBranchingIndex_of_isOpenEmbedding`: the branching index from open copies of
  `ℂ × F`.
* `FurtherTheory.exists_hasBranchingIndex`: a branched covering of a compact space has a branching
  index at every point over a flat part of the branch set.
* `FurtherTheory.exists_linkChart`: a link of the 3-sphere is flat at each of its points.
* `FurtherTheory.exists_hasBranchingIndex_of_link`: in a branched covering of the 3-sphere
  over a smooth link every point over the link has a branching index.
* `FurtherTheory.hasIndexOfBranching_iff_of_link`: there the number of sheets over small
  neighbourhoods is the branching index.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace FurtherTheory

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M X : Type*} [TopologicalSpace M]
  [TopologicalSpace X] {p : M → X} {B : Set X} {c : ℂ × F → X}

/-- Open copies of `ℂ × F` in which the branch set is the axis and the map is `(z, t) ↦ (z ^ m, t)`
give the branching index `m` at the points over the axis. -/
theorem hasBranchingIndex_of_isOpenEmbedding (hc : IsOpenEmbedding c) (hB : ∀ q, c q ∈ B ↔ q.1 = 0)
    {m : ℕ} (hm : 0 < m) {G : ℂ × F → M} (hG : IsOpenEmbedding G)
    (hpG : ∀ q, p (G q) = c (q.1 ^ m, q.2)) {a : ℂ × F} (ha : p (G a) ∈ B) :
    HasBranchingIndex F p B (G a) m := by
  refine HasBranchingIndex.of_charts (e := (hG.toOpenPartialHomeomorph G).symm)
    (e' := (hc.toOpenPartialHomeomorph c).symm) hm ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : a.1 ^ m = 0 := by
      rw [hpG, hB] at ha
      exact ha
    simpa [hG.toOpenPartialHomeomorph_left_inv] using (pow_eq_zero_iff hm.ne').1 h1
  · rintro y hy
    obtain ⟨q, rfl⟩ : y ∈ range G := by simpa using hy
    simp [hpG]
  · intro y hy
    obtain ⟨q, rfl⟩ : y ∈ range G := by simpa using hy
    rw [hpG, hG.toOpenPartialHomeomorph_left_inv, hc.toOpenPartialHomeomorph_left_inv]
  · intro y hy
    obtain ⟨q, rfl⟩ : y ∈ range c := by simpa using hy
    rw [hB, hc.toOpenPartialHomeomorph_left_inv]

/-- A branched covering of a compact space has a branching index at every point over a flat part
of the branch set. -/
theorem exists_hasBranchingIndex [ProperSpace F] [T2Space M] [CompactSpace M] [T2Space X]
    (hcont : Continuous p)
    (hcov : IsCoveringMapOn p Bᶜ)
    (hloc : ∀ x ∈ p ⁻¹' B, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B))
    (hspread : ∀ x, (𝓝 x).HasBasis (fun U : Set X => IsOpen U ∧ p x ∈ U)
      fun U => connectedComponentIn (p ⁻¹' U) x)
    (hc : IsOpenEmbedding c) (hB : ∀ q, c q ∈ B ↔ q.1 = 0) {x : M}
    (hx : p x ∈ range c) (hxB : p x ∈ B) : ∃ m, HasBranchingIndex F p B x m := by
  obtain ⟨m, hm, G, hG, hpG, a, rfl⟩ :=
    exists_power_chart hcont hcov hloc hspread hc hB hx hxB
  exact ⟨m, hasBranchingIndex_of_isOpenEmbedding hc hB hm hG hpG hxB⟩

end

/-- Around each of its points a link with a tubular neighbourhood is the axis of an open copy of
`ℂ × ℝ`. -/
theorem exists_linkChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {y : M} (hy : y ∈ L.carrier) :
    ∃ c : ℂ × ℝ → M, IsOpenEmbedding c ∧ (∀ q, c q ∈ L.carrier ↔ q.1 = 0) ∧ y ∈ range c := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  have hinj : Function.Injective fun q : ℂ × ℝ => T i (t + 2 * Real.arctan q.2, q.1) := by
    intro a b hab
    obtain ⟨-, hw, k, hk⟩ := T.injective hab
    refine Prod.ext hw (Real.arctan_injective ?_)
    have ha := Real.arctan_mem_Ioo a.2
    have hb := Real.arctan_mem_Ioo b.2
    have hπ := Real.pi_pos
    have h0 : k = 0 := by
      by_contra hk0
      rcases Int.lt_or_gt_of_ne hk0 with h | h
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [ha.1, ha.2, hb.1, hb.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith [ha.1, ha.2, hb.1, hb.2]
    rw [h0] at hk
    push_cast at hk
    linarith
  refine ⟨_, IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((T.contMDiff i).continuous.comp ((continuous_const.add (continuous_const.mul
      (Real.continuous_arctan.comp continuous_snd))).prodMk continuous_fst)) hinj
    ((T.isOpenMap i).comp (((isOpenMap_add_two_mul_arctan t).prodMap IsOpenMap.id).comp
      (Homeomorph.prodComm ℂ ℝ).isOpenMap)), fun q => ⟨fun hq => ?_, fun hq => ?_⟩,
    (0, 0), by simpa using T.core i t⟩
  · obtain ⟨j, x, hx⟩ := mem_iUnion.1 hq
    exact (T.injective (hx.symm.trans (T.core j x).symm)).2.1
  · refine mem_iUnion.2 ⟨i, t + 2 * Real.arctan q.2, ?_⟩
    rw [← T.core, ← hq]
    rfl

section

variable {M : Type*} [TopologicalSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- In a branched covering of the 3-sphere over a smooth link every point over the link has a
branching index. -/
theorem exists_hasBranchingIndex_of_link (hp : IsBranchedCoveringOverLink L.carrier p) {x : M}
    (hx : p x ∈ L.carrier) : ∃ m, HasBranchingIndex ℝ p L.carrier x m := by
  have := hp.compactSpace
  have := hp.t2Space
  obtain ⟨c, hc, hB, hxc⟩ := exists_linkChart (Knot.Tube.nonempty_sphere L).some hx
  refine exists_hasBranchingIndex hp.continuous hp.isCoveringMapOn
    (fun y hy N hN => ?_) hp.spread hc hB hxc hx
  obtain ⟨V, ⟨hV, hyV, hVc⟩, hVN⟩ := (hp.hasBasis_nhds y hy).mem_iff.1 hN
  exact ⟨V, hVN, hV, hyV, hVc⟩

/-- In a branched covering of the 3-sphere over a smooth link the number of sheets over small
neighbourhoods of a point of the link is the branching index. -/
theorem hasIndexOfBranching_iff_of_link (hp : IsBranchedCoveringOverLink L.carrier p) {x : M}
    (m : ℕ) :
    HasIndexOfBranching p L.carrier x m ↔ HasBranchingIndex ℝ p L.carrier x m := by
  have := hp.t2Space
  refine ⟨fun h => ?_, fun h => h.hasIndexOfBranching⟩
  obtain ⟨k, hk⟩ := exists_hasBranchingIndex_of_link hp h.2.1
  exact h.unique hk.hasIndexOfBranching ▸ hk

end

end FurtherTheory
