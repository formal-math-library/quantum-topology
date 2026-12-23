/-
Every bifold bundle has a marking by a submanifold of codimension two.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.Marking.FrameLift
import Canon.Lemmas.GaugeAnalysis.Marking.GenericFrame
import Canon.Lemmas.GaugeAnalysis.Marking.PairZero

/-!
# Every bifold bundle has a marking

The second Stiefel-Whitney class of a bundle of rank three is dual to the set on which two generic
sections are dependent.  Off this submanifold of codimension two the sections give a frame, and so a
lift of the bundle to `SU(2)`; around it the frame makes a full turn, so that the lift has monodromy
`-1` there.

## Main results

* `GaugeAnalysis.Marking.exists_isMarking`: the submanifold and the lift.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.Marking

/-- Rotations keep pairs independent. -/
theorem linearIndependent_rotate {T : End3} (hT : IsRotation T)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ ![(Prod.map T T p).1, (Prod.map T T p).2] ↔
      LinearIndependent ℝ ![p.1, p.2] := by
  have h0 : ∀ v, T v = 0 ↔ v = 0 := fun v => by rw [← norm_eq_zero, norm_rotate hT, norm_eq_zero]
  rw [linearIndependent_iff_normalPart, linearIndependent_iff_normalPart,
    show normalPart (Prod.map T T p) = T (normalPart p) from normalPart_rotate hT, ne_eq, ne_eq, h0,
    show (Prod.map T T p).2 = T p.2 from rfl, h0]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas n I M S}

/-- **Every bifold bundle has a marking** over each open set off the singular set, by a submanifold
of codimension two, if the dimension is at most five. -/
theorem exists_isMarking (P : BifoldBundle A) (hn : n < 6) {U : Set M} (hU : IsOpen (U \ S)) :
    ∃ (w : Set M) (L : SpinLift P (U \ (S ∪ w))), L.IsMarking U w := by
  obtain ⟨s, hs, hT, hgen⟩ := exists_genericSections P hn (O := ⟨U \ S, hU⟩) disjoint_sdiff_left
  let w : Set M := {m | ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = m ∧ m ∈ U \ S ∧
    ¬ LinearIndependent ℝ ![(s i x).1, (s i x).2]}
  have hw : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ U \ S →
      (A.chart i x ∈ w ↔ ¬ LinearIndependent ℝ ![(s i x).1, (s i x).2]) := fun i x hx hm => by
    refine ⟨?_, fun h => ⟨i, x, hx, rfl, hm, h⟩⟩
    rintro ⟨j, y, hy, e, -, h⟩
    rwa [hT i j x y hx hy e.symm hm,
      linearIndependent_rotate (P.isRotation _ _ _ _ hx hy e.symm)] at h
  have hopen := fun i => isOpen_setOf_isRegularPoint A i hU
  have hsx : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ U \ S → ContDiffAt ℝ ∞ (s i) x :=
    fun i x hx hm => (hs i).contDiffAt ((hopen i).mem_nhds ⟨hx, hm⟩)
  have hR : IsOpen (U \ (S ∪ w)) := isOpen_iff_mem_nhds.2 fun m hm => by
    obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A fun h => hm.2 (Or.inl h)
    have hxU : A.chart i x ∈ U \ S := ⟨hm.1, fun h => hm.2 (Or.inl h)⟩
    refine mem_of_superset ((A.isOpen_image i _ ((hs i).continuousOn.isOpen_inter_preimage (hopen i)
      isOpen_setOf_linearIndependent_pair) fun y hy => hy.1.1.1).mem_nhds ⟨x, ⟨⟨hx, hxU⟩,
        not_not.1 fun h => hm.2 (Or.inr ((hw i x hx hxU).2 h))⟩, rfl⟩) ?_
    rintro _ ⟨y, ⟨hy, hyl⟩, rfl⟩
    exact ⟨hy.2.1, fun h => h.elim hy.2.2 fun h => (hw i y hy.1 hy.2).1 h hyl⟩
  have hli : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ U \ (S ∪ w) →
      LinearIndependent ℝ ![(s i x).1, (s i x).2] := fun i x hx hm => not_not.1 fun h =>
    hm.2 (Or.inr ((hw i x hx ⟨hm.1, fun h => hm.2 (Or.inl h)⟩).2 h))
  have hRU : U \ (S ∪ w) ⊆ U \ S := sdiff_subset_sdiff_right subset_union_left
  have he : IsFrameOver P (U \ (S ∪ w)) fun i x => pairFrame (s i x) :=
    { continuousOn := fun i => continuousOn_pairFrame.comp ((hs i).continuousOn.mono fun x hx =>
        ⟨hx.1, hRU hx.2⟩) fun x hx => hli i x hx.1 hx.2
      isRotation := fun i x hx hm => isRotation_pairFrame (hli i x hx hm)
      transition_mul := fun i j x y hx hy e hm => by
        rw [hT i j x y hx hy e (hRU hm)]
        exact (pairFrame_rotate (P.isRotation _ _ _ _ hx hy e) (hli i x hx hm)).symm }
  refine ⟨w, frameLift he hR fun m hm h => hm.2 (Or.inl h), rfl, fun m hm => ⟨?_,
    fun N hN hmN hNU L' hL' => ?_⟩⟩
  · obtain ⟨i, x, hx, rfl, hg⟩ := hgen m ⟨hm.1.2, hm.2⟩
    obtain ⟨f, f', hf, hf', h⟩ := exists_submersion (hsx i x hx ⟨hm.1.2, hm.2⟩) hg
      ((hw i x hx ⟨hm.1.2, hm.2⟩).1 hm.1.1)
    refine isCodimTwoAt_chart_of_submersion Complex.finrank_real_complex hx hf hf' ?_
      (hU.mem_nhds ⟨hm.1.2, hm.2⟩)
    filter_upwards [h, (hopen i).mem_nhds ⟨hx, hm.1.2, hm.2⟩] with y hy hyU
    rw [hw i y hyU.1 hyU.2, hy]
  · have hNR : N \ w ⊆ U \ (S ∪ w) := fun z hz =>
      ⟨(hNU hz.1).1, fun h => h.elim (hNU hz.1).2 hz.2⟩
    -- there is no lift across a point of `w` at which the second section is not zero
    have key : ∀ j y, A.IsRegularPoint j y → A.chart j y ∈ N → (s j y).2 ≠ 0 →
        LinearIndependent ℝ ![(s j y).1, (s j y).2] := fun j y hy hyN h2 => by
      by_contra hyl
      obtain ⟨i, x, hx, hxy, hg⟩ := hgen _ (hNU hyN)
      have hR := P.isRotation _ _ _ _ hx hy hxy
      have hxN : A.chart i x ∈ N := hxy ▸ hyN
      rw [hT i j x y hx hy hxy (hNU hxN)] at hyl h2
      rw [linearIndependent_rotate hR] at hyl
      obtain ⟨V, hV, g, hgc, hgl⟩ := exists_quaternion_nhds hNR hL' hx hxN
      refine not_forall_liftsRotation_pairFrame (hsx i x hx (hNU hxN)) hg
        (fun h => h2 (by simp [h])) hyl (inter_mem hV ((isOpen_setOf_isRegularPoint A i hN).mem_nhds
          ⟨hx, hxN⟩)) (hgc.mono fun z hz => ⟨hz.1.1, hz.1.2.2, fun h => ?_⟩)
        fun z hz hzl => hgl z ⟨hz.1, hz.2.2, fun h => ?_⟩
      · exact (hw i z hz.1.2.1 (hNU hz.1.2.2)).1 h hz.2
      · exact (hw i z hz.2.1 (hNU hz.2.2)).1 h hzl
    obtain ⟨i, x, hx, rfl, hg⟩ := hgen m ⟨hm.1.2, hm.2⟩
    have hxl := (hw i x hx ⟨hm.1.2, hm.2⟩).1 hm.1.1
    by_cases h2 : (s i x).2 = 0
    · obtain ⟨y, hy, hy2, hyl⟩ := exists_mem_ne_zero (hsx i x hx ⟨hm.1.2, hm.2⟩) hg h2
        ((isOpen_setOf_isRegularPoint A i hN).mem_nhds ⟨hx, hmN⟩)
      exact hyl (key i y hy.1 hy.2 hy2)
    · exact hxl (key i x hx hmN h2)

end GaugeAnalysis.Marking
