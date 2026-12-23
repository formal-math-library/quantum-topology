/-
Regions away from a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RisenRegions

/-!
# Regions away from a finger

The chart of a finger meets only the region that the finger crosses, the one behind the pushed edge
and the one beyond the crossed edge.  The other regions do not grow.

## Main results

* `FurtherProofs.BorderedSlides.eq_dartRegion_of_mem_source`: the regions that the chart meets.
* `FurtherProofs.BorderedSlides.regionSet_old_subset_of_disjoint`: the other regions do not grow.
* `FurtherProofs.BorderedSlides.regionSet_old_tip_subset`: the tip of a finger that is pushed on.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Sutured.Nice (cut_union_tip_subset)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H H' : CurveSystem S m k} {F : H.CurveFrame o} {c : H.FingerChart o}
  {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool} {t a : H.Dart}

/-- The chart of a finger meets only the regions at its two edges. -/
theorem eq_dartRegion_of_mem_source (h0 : c.chart.symm !₂[0, 0] = F.core false i u₁)
    (h1 : c.chart.symm !₂[0, 1] = F.core true j u₂) (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hst : dartRegion F.isTransverse t = c.stripRegion)
    (hsa : dartRegion F.isTransverse a = c.stripRegion) {z : S} (hz : z ∈ c.chart.source)
    {R : H.Region} (hR : z ∈ H.regionSet R) :
    c.chart z 1 < 1 ∧ (R = dartRegion F.isTransverse t ∨
        R = dartRegion F.isTransverse (H.flipDart false t)) ∨
      1 < c.chart z 1 ∧ R = dartRegion F.isTransverse (H.flipDart true a) := by
  obtain ⟨hz0, hz1⟩ := (c.mem_complement_iff' hz).1 (regionSet_subset_complement R hR)
  have hzz := c.chart.left_inv hz
  rcases hz1.lt_or_gt with h | h
  · refine .inl ⟨h, ?_⟩
    rcases hz0.lt_or_gt with h' | h'
    · exact .inr (eq_of_mem_regionSet hR (hzz ▸ symm_mem_behind ht hst h0 h'))
    · exact .inl (hst ▸ eq_of_mem_regionSet hR (hzz ▸ c.symm_mem_stripRegion ⟨h', h⟩))
  · exact .inr ⟨h, eq_of_mem_regionSet hR (hzz ▸ symm_mem_beyond ha hsa h1 h)⟩

/-- A region of a later system lies in a region of an earlier one that it meets, if no curve at the
end of the earlier region has been moved away. -/
theorem regionSet_subset_of_closure (F : H.CurveFrame o) {R : H.Region} {R' : H'.Region}
    (hne : (H'.regionSet R' ∩ H.regionSet R).Nonempty)
    (h : ∀ y ∈ closure (H.regionSet R), y ∈ H'.complement → y ∈ H.complement) :
    H'.regionSet R' ⊆ H.regionSet R := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨z, hz', hz⟩ := hne
  rw [regionSet_eq_connectedComponentIn hz']
  exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (regionSet_eq_connectedComponentIn hz ▸ F.isOpen_complement.connectedComponentIn)
    ⟨z, mem_connectedComponentIn (regionSet_subset_complement _ hz'), hz⟩ fun y ⟨hy, hy'⟩ =>
      F.mem_regionSet_of_mem_closure (h y hy (connectedComponentIn_subset _ _ hy')) hy

/-- **A region off the chart of a finger does not grow.** -/
theorem regionSet_old_subset_of_disjoint (hf : c.IsFingered H')
    (FF : c.FingerFrame F H' i j u₁ u₂ v v') {d : H.Dart}
    (hd : Disjoint (H.regionSet (dartRegion F.isTransverse d)) c.chart.source) :
    H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ⊆
      H.regionSet (dartRegion F.isTransverse d) := by
  obtain ⟨z, hz, hz'⟩ := (FF.frequently_region d).exists
  exact regionSet_subset_of_closure F ⟨z, hz', hz⟩ fun y hy hy' =>
    (hf.mem_complement_iff_of_notMem fun h =>
      Set.disjoint_left.1 (hd.closure_left c.chart.open_source) hy h).1 hy'

/-- **The inside of the tip of a finger stays in the region beyond the crossed edge** when the tip
is pushed on. -/
theorem regionSet_old_tip_subset {H'' : CurveSystem S m k} (hf : c.IsFingered H')
    (FF : c.FingerFrame F H' i j u₁ u₂ v v') (h0 : c.chart.symm !₂[0, 0] = F.core false i u₁)
    (h1 : c.chart.symm !₂[0, 1] = F.core true j u₂) (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hst : dartRegion F.isTransverse t = c.stripRegion)
    (hsa : dartRegion F.isTransverse a = c.stripRegion)
    (hat : dartRegion F.isTransverse (H.flipDart true a) ≠ dartRegion F.isTransverse t)
    (hat' : dartRegion F.isTransverse (H.flipDart true a) ≠
      dartRegion F.isTransverse (H.flipDart false t))
    {r : Bool} {c' : H'.FingerChart o} (hf' : c'.IsFingered H'') {i' j' : Fin m} {u₁' u₂' : ℝ}
    {x x' : Bool} (FF' : c'.FingerFrame FF.frame H'' i' j' u₁' u₂' x x')
    (h0' : c'.chart.symm !₂[0, 0] = FF.frame.core false i' u₁')
    (ht' : FF.frame.OnEdge false i' u₁' x (FF.new (r, true, false)))
    (hst' : dartRegion FF.frame.isTransverse (FF.new (r, true, false)) = c'.stripRegion) :
    H''.regionSet (dartRegion FF'.frame.isTransverse (FF'.old (FF.new (r, true, true)))) ⊆
      H.regionSet (dartRegion F.isTransverse (H.flipDart true a)) := by
  have htip : H'.regionSet (dartRegion FF.frame.isTransverse (FF.new (r, true, true))) ⊆ c.tip := by
    obtain ⟨z, hzt, hz⟩ := FF.exists_mem_tip r
    exact hf.regionSet_subset_tip F.isOpen_complement FF.frame.isOpen_complement hz hzt
  have hbeyond : c.tip ⊆ H.regionSet (dartRegion F.isTransverse (H.flipDart true a)) := by
    rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
    exact symm_mem_beyond ha hsa h1 hw
  obtain ⟨z, hz, hz'⟩ := (FF'.frequently_region (FF.new (r, true, true))).exists
  refine regionSet_subset_of_closure F ⟨z, hz', hbeyond (htip hz)⟩ fun y hy hy' => ?_
  have hα : y ∉ H.alphaUnion := fun h =>
    hy' (.inl (by rwa [hf'.alphaUnion_eq, hf.alphaUnion_eq]))
  by_cases hys : y ∈ c.chart.source
  · have hle : 1 ≤ c.chart y 1 := by
      by_contra hlt
      obtain ⟨z, ⟨hzs, hz1⟩, hzR⟩ := mem_closure_iff.1 hy _
        (c.chart.isOpen_inter_preimage (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1)))
        ⟨hys, not_le.1 hlt⟩
      rcases eq_dartRegion_of_mem_source h0 h1 ht ha hst hsa hzs hzR with ⟨-, h | h⟩ | ⟨h, -⟩
      exacts [hat h, hat' h, lt_asymm h hz1]
    exact (c.mem_complement_iff' hys).2
      ⟨(one_pos.trans_le hle).ne', fun h => hα ((c.alpha_iff y hys).2 h)⟩
  rw [← hf.mem_complement_iff_of_notMem hys]
  by_cases hys' : y ∈ c'.chart.source
  · refine (c'.mem_complement_iff' hys').2 ⟨fun h => hys ?_, fun h => hα ?_⟩
    · have hcl : y ∈ closure c.tip := by
        rw [← c'.chart.left_inv hys', show c'.chart y = !₂[c'.chart y 0, 0] by
          ext i; fin_cases i <;> simp [h]]
        refine map_mem_closure (f := fun r : ℝ => c'.chart.symm !₂[c'.chart y 0, r]) (s := Iio 0)
          (c'.continuous_symm.comp (by fun_prop)) (by simp) fun r hr => htip ?_
        have := symm_mem_behind ht' hst' h0' (x := !₂[c'.chart y 0, r]) (by simpa using hr)
        rwa [FF.flipDart_false_new] at this
      obtain ⟨w, -, hw⟩ := closure_minimal (subset_union_right.trans (cut_union_tip_subset c))
        ((isCompact_closedBall _ _).image c.continuous_symm).isClosed hcl
      exact hw ▸ c.symm_mem_source w
    · exact hf.alphaUnion_eq ▸ (c'.alpha_iff y hys').2 h
  · exact (hf'.mem_complement_iff_of_notMem hys').1 hy'

end FurtherProofs.BorderedSlides
