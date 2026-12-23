/-
Polygons carried back along a partial homeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel
import Canon.Lemmas.Sutured.Decomposition.FrameTransport

/-!
# Polygons carried back along a partial homeomorphism

Let a partial homeomorphism into a surface with a pair of curves carry a function on a surface
with another pair to a function there, both zero off a compact part of the domain and its image,
and let the values at the crossings in the part agree, every corner below coming from one of
them.  Then a polygon disc below gives one above, with as many corners.

## Main results

* `FarFloer.Sutured.isPolygonDisc_transfer`: the polygon above.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d d' : ℕ}
  {P : CurvePair S d} {P' : CurvePair S' d'}

/-- A function constant on regions that vanishes near a crossing off a closed set has no value
there. -/
theorem dartValue_eq_zero_of_notMem {f' : S' → ℤ} (hf' : P'.IsRegionConstant f') {K : Set S'}
    (hK : IsClosed K) (hzero : ∀ q ∈ P'.off, q ∉ K → f' q = 0) (p : P'.Crossing)
    (hp : (p : S') ∉ K) (j : ZMod 4) : P'.dartValue f' (p, j) = 0 := by
  set F := P'.frame p
  have h0 : (0 : ℂ) ∈ F.chart.target := by rw [F.target_eq]; exact mem_ball_self one_pos
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 ((F.chart.continuousAt_symm h0).preimage_mem_nhds
    (hK.isOpen_compl.mem_nhds (by rw [F.symm_zero]; exact hp)))
  obtain ⟨z, hz, hzε⟩ := Manifold3.exists_mem_sector_inter_ball j hε
  rw [F.dartValue_eq hf' j, ← F.apply_eq_middle hf' hz]
  exact hzero _ (F.sector_subset_off j ⟨z, hz, rfl⟩) (hεs hzε)

variable {h : OpenPartialHomeomorph S' S} {K : Set S'} {f : S → ℤ} {f' : S' → ℤ}
  (hK : IsCompact K) (hKh : K ⊆ h.source) (hf' : P'.IsRegionConstant f') (hoff : ∀ q ∈ h.source, h q ∈ P.off → q ∈ P'.off)
  (hval : ∀ q ∈ h.source, h q ∈ P.off → f' q = f (h q))
  (hzero' : ∀ q ∈ P'.off, q ∉ K → f' q = 0) (hzero : ∀ q ∈ P.off, q ∉ h '' K → f q = 0)
include hK hKh hf' hoff hval hzero' hzero

/-- **The polygons correspond**: on the domain a point is in the polygon above exactly when its
image is in the polygon below, and the two polygons lie in the compact part and its image. -/
theorem isImage_polygonSet :
    P'.polygonSet f' ⊆ K ∧ P.polygonSet f ⊆ h '' K ∧
      h.IsImage (P'.polygonSet f') (P.polygonSet f) := by
  have hK'' : IsClosed (h '' K) :=
    (hK.image_of_continuousOn (h.continuousOn.mono hKh)).isClosed
  have h1 : P'.polygonSet f' ⊆ K := closure_minimal (fun q ⟨hq, hq1⟩ => by_contra fun hqK => by
    rw [hzero' q hq hqK] at hq1
    exact zero_ne_one hq1) hK.isClosed
  have h2 : P.polygonSet f ⊆ h '' K := closure_minimal (fun q ⟨hq, hq1⟩ => by_contra fun hqK => by
    rw [hzero q hq hqK] at hq1
    exact zero_ne_one hq1) hK''
  refine ⟨h1, h2, fun q hq => ⟨fun hqp => ?_, fun hqp => ?_⟩⟩
  · obtain ⟨k, hk, hkq⟩ := h2 hqp
    obtain rfl := h.injOn (hKh hk) hq hkq
    refine mem_closure_iff.2 fun V hV hkV => ?_
    obtain ⟨s, ⟨hst, hsV⟩, hs, hs1⟩ := mem_closure_iff.1 hqp _
      (h.continuousOn_symm.isOpen_inter_preimage h.open_target hV)
      ⟨h.map_source hq, by rwa [mem_preimage, h.left_inv hq]⟩
    refine ⟨h.symm s, hsV, hoff _ (h.map_target hst) (by rwa [h.right_inv hst]), ?_⟩
    rw [hval _ (h.map_target hst) (by rwa [h.right_inv hst]), h.right_inv hst, hs1]
  · refine mem_closure_iff.2 fun V hV hqV => ?_
    obtain ⟨r, ⟨hrs, hrV⟩, hr, hr1⟩ := mem_closure_iff.1 hqp _
      (h.continuousOn.isOpen_inter_preimage h.open_source hV) ⟨hq, hqV⟩
    obtain ⟨_, hs, w, ⟨⟨hws, hwr⟩, hwV⟩, rfl⟩ : ∃ s ∈ P.off,
        s ∈ h '' (h.source ∩ P'.regionOf r ∩ h ⁻¹' V) := by
      have ho : IsOpen (h.source ∩ P'.regionOf r ∩ h ⁻¹' V) :=
        (h.continuousOn.mono inter_subset_left).isOpen_inter_preimage
          (h.open_source.inter (P'.isOpen_regionOf r)) hV
      obtain ⟨s, hs1, hs2⟩ := P.dense_off.inter_open_nonempty _
        (h.isOpen_image_of_subset_source ho fun w hw => hw.1.1)
        ⟨h r, mem_image_of_mem h ⟨⟨hrs, mem_connectedComponentIn hr⟩, hrV⟩⟩
      exact ⟨s, hs2, hs1⟩
    exact ⟨h w, hwV, hs, by rw [← hval w hws hs, hf' r hr w hwr, hr1]⟩

variable (hd : ∀ p' : P'.Crossing, (p' : S') ∈ K → ∃ p : P.Crossing,
    h (p' : S') = (p : S) ∧ ∀ j, P'.dartValue f' (p', j) = P.dartValue f (p, j))
  (hcor : ∀ p : P.Crossing, P.IsCorner f p →
    ∃ p' : P'.Crossing, (p' : S') ∈ K ∧ h (p' : S') = (p : S))
include hd hcor

/-- **The polygon above.** -/
theorem isPolygonDisc_transfer {e : ℂ → S} (he : P.IsPolygonDisc f e) :
    P'.IsPolygonDisc f' (h.symm ∘ e) ∧
      {p : P'.Crossing | P'.IsCorner f' p}.ncard = {p : P.Crossing | P.IsCorner f p}.ncard := by
  obtain ⟨h1, h2, himg⟩ := isImage_polygonSet hK hKh hf' hoff hval hzero' hzero
  have htgt : P.polygonSet f ⊆ h.target := h2.trans (image_subset_iff.2 fun q hq =>
    h.map_source (hKh hq))
  have hsymm : ∀ {X' : Set S'} {X : Set S}, h.IsImage X' X → X ⊆ h.target → X' ⊆ h.source →
      h.symm '' X = X' := fun {X'} {X} hX hXt hX's => by
    ext q
    refine ⟨?_, fun hq => ⟨h q, (hX (hX's hq)).2 hq, h.left_inv (hX's hq)⟩⟩
    rintro ⟨s, hs, rfl⟩
    refine (hX (h.map_target (hXt hs))).1 ?_
    rwa [h.right_inv (hXt hs)]
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ P.polygonSet f := fun z hz =>
    he.image_closedBall ▸ mem_image_of_mem e hz
  refine ⟨⟨hf', fun q hq => ?_, fun p' => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_cases hqK : q ∈ K
    swap
    · exact Or.inl (hzero' q hq hqK)
    obtain ⟨_, hs, w, ⟨hws, hwr⟩, rfl⟩ : ∃ s ∈ P.off, s ∈ h '' (h.source ∩ P'.regionOf q) := by
      obtain ⟨s, hs1, hs2⟩ := P.dense_off.inter_open_nonempty _
        (h.isOpen_image_of_subset_source (h.open_source.inter (P'.isOpen_regionOf q))
          inter_subset_left)
        ⟨h q, mem_image_of_mem h ⟨hKh hqK, mem_connectedComponentIn hq⟩⟩
      exact ⟨s, hs2, hs1⟩
    rw [← hf' q hq w hwr, hval w hws hs]
    exact he.zero_or_one _ hs
  · rintro ⟨j, hj, hother⟩
    by_cases hp : (p' : S') ∈ K
    · obtain ⟨p, -, hv⟩ := hd p' hp
      exact he.no_three p ⟨j, hv j ▸ hj, fun k hk => hv k ▸ hother k hk⟩
    · have hne : j + 1 ≠ j := (by decide : ∀ i : ZMod 4, i + 1 ≠ i) j
      exact zero_ne_one ((dartValue_eq_zero_of_notMem hf' hK.isClosed hzero' p' hp _).symm.trans
        (hother _ hne))
  · exact h.continuousOn_symm.comp he.continuousOn fun z hz => htgt (hin z hz)
  · exact fun z hz w hw hzw => he.injOn hz hw (h.symm.injOn (htgt (hin z hz)) (htgt (hin w hw)) hzw)
  · rw [image_comp, he.image_closedBall, hsymm himg htgt (h1.trans hKh)]
  · rw [image_comp, he.image_sphere, hsymm himg.frontier
      (isClosed_closure.frontier_subset.trans htgt)
      (isClosed_closure.frontier_subset.trans (h1.trans hKh))]
  · have hmem : ∀ p', P'.IsCorner f' p' → (p' : S') ∈ K := fun p' ⟨j, hj, _⟩ => by_contra fun hp =>
      zero_ne_one ((dartValue_eq_zero_of_notMem hf' hK.isClosed hzero' p' hp j).symm.trans hj)
    choose g hg hgv using hd
    refine ncard_congr (fun p' hp' => g p' (hmem p' hp')) (fun p' hp' => ?_)
      (fun p' q' hp' hq' he' => Subtype.ext (h.injOn (hKh (hmem p' hp')) (hKh (hmem q' hq')) ?_))
      fun p hp => ?_
    · obtain ⟨j, hj, hother⟩ := hp'
      exact ⟨j, (hgv p' (hmem p' ⟨j, hj, hother⟩) j).symm.trans hj,
        fun k hk => hgv p' (hmem p' ⟨j, hj, hother⟩) k ▸ hother k hk⟩
    · rw [hg p' (hmem p' hp'), hg q' (hmem q' hq'), he']
    · obtain ⟨p', hp'K, hp'⟩ := hcor p hp
      obtain rfl : g p' hp'K = p := Subtype.ext ((hg p' hp'K).symm.trans hp')
      obtain ⟨j, hj, hother⟩ := hp
      exact ⟨p', ⟨j, (hgv p' hp'K j).trans hj, fun k hk => hgv p' hp'K k ▸ hother k hk⟩, rfl⟩

end FarFloer.Sutured
