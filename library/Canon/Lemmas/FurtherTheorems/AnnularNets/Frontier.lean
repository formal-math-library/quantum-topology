import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# Agreement on the frontier of a piece

When two graphs agree outside a piece and have the same legs on it, they agree outside its interior.

## Main results

* `FurtherTheorems.AnnularNets.agreeOutside_interior`: the agreement.
* `FurtherTheorems.AnnularNets.support_sdiff_interior_subset`: the points of the graphs.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S} {Q : Set ℂ} {L L' : List (Leg C)}

omit [TopologicalSpace S] [T2Space S] in
/-- A point of a piece outside the image of the interior is the image of a frontier point. -/
theorem exists_mem_frontier {x : S} (hx : x ∈ h '' Q) (hn : x ∉ h '' interior Q) :
    ∃ z ∈ frontier Q, h z = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, ⟨subset_closure hz, fun hi => hn (mem_image_of_mem h hi)⟩, rfl⟩

omit [T2Space S] in
/-- An edge that touches the frontier of a piece enters the interior there. -/
theorem notMem_of_notMem_interior (G : ColouredGraph C σ U) (H : HasLegs G.toGraphData h Q L)
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hn : ∀ t ∈ Ioo a b, G.edge e t ∉ h '' interior Q) {t : ℝ} (ht : t ∈ Ioo a b) :
    G.edge e t ∉ h '' Q := by
  intro htQ
  have hI : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
  obtain ⟨z, hz, hzt⟩ := exists_mem_frontier htQ (hn t ht)
  obtain ⟨x, hx, rfl⟩ := H.exists_leg z hz
    (hzt ▸ edge_mem_support _ e (Ioo_subset_Icc_self (hI ht)))
  obtain ⟨e', τ, hτ, he, -, hev⟩ := H.isLegAt x hx
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G (hI ht) (Ioo_subset_Icc_self hτ) (hzt.symm.trans he.symm)
  -- on one side it is in the piece, so on its frontier at infinitely many times
  have hT : {s ∈ Ioo a b | G.edge e' s ∈ h '' Q} ⊆ breaks G.toGraphData h Q e' := fun s hs =>
    have ⟨w, hw, hws⟩ := exists_mem_frontier hs.2 (hn s hs.1)
    .inr ⟨hI hs.1, w, hw, hws⟩
  refine Set.not_infinite.2 ((finite_breaks H e').subset hT) ?_
  cases hc : x.colour.2
  · have : {s ∈ Ioo a b | G.edge e' s ∈ h '' Q} ∈ 𝓝[>] τ := by
      filter_upwards [hev.filter_mono (nhdsGT_le_nhdsNE τ), Ioo_mem_nhdsGT ht.2,
        self_mem_nhdsWithin] with s hs hs' hs''
      exact ⟨⟨ht.1.trans hs'.1, hs'.2⟩, hs.2 (by simp [hc, le_of_lt (mem_Ioi.1 hs'')])⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 this
    exact (Ioo_infinite hu).mono hsub
  · have : {s ∈ Ioo a b | G.edge e' s ∈ h '' Q} ∈ 𝓝[<] τ := by
      filter_upwards [hev.filter_mono (nhdsLT_le_nhdsNE τ), Ioo_mem_nhdsLT ht.1,
        self_mem_nhdsWithin] with s hs hs' hs''
      exact ⟨⟨hs'.1, hs'.2.trans ht.2⟩, hs.2 (by simp [hc, mem_Iio.1 hs''])⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 this
    exact (Ioo_infinite hu).mono hsub

/-- One direction of `agreeOutside_interior`. -/
theorem occursOutside_interior (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (H : HasLegs G.toGraphData h Q L) (ha : G.AgreeOutside G'.toGraphData (h '' Q)) :
    G.OccursOutside G'.toGraphData (h '' interior Q) := by
  refine ⟨fun e a ha' b hb hab hn => ?_, fun v hv => ha.1.2 v fun hvQ => ?_⟩
  · have hout : ∀ t ∈ Ioo a b, G.edge e t ∉ h '' Q := fun t ht =>
      notMem_of_notMem_interior G H ha'.1 hb.2 (fun t ht => hn t (Ioo_subset_Icc_self ht)) ht
    refine isTraced_of_interior G G' ha'.1 hb.2 hab (fun t ht ⟨w, hw⟩ => ?_)
      fun s u has hsu hub => ha.1.1 e s ⟨ha'.1.trans has.le, (hsu.trans hub).le.trans hb.2⟩ u
        ⟨ha'.1.trans (has.trans hsu).le, hub.le.trans hb.2⟩ hsu fun t ht =>
          hout t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩
    obtain ⟨w', hw', -⟩ := ha.2.2 w (hw.symm ▸ hout t ht)
    exact (G.edge_mem e t ⟨ha'.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2 ⟨w', hw'.trans hw⟩
  · obtain ⟨z, hz, hzv⟩ := exists_mem_frontier hvQ hv
    exact H.vertex_ne z hz v hzv.symm

/-- **Graphs that agree outside a piece agree outside its interior** if they have legs on it. -/
theorem agreeOutside_interior (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (H : HasLegs G.toGraphData h Q L) (H' : HasLegs G'.toGraphData h Q L')
    (ha : G.AgreeOutside G'.toGraphData (h '' Q)) :
    G.AgreeOutside G'.toGraphData (h '' interior Q) :=
  ⟨occursOutside_interior G G' H ha, occursOutside_interior G' G H' ⟨ha.2, ha.1⟩⟩

omit [T2Space S] in
/-- The points of a graph outside the interior of a piece are on the other graph if the two have
the same legs. -/
theorem support_sdiff_interior_subset (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hQ : IsClosed (h '' Q)) (H : HasLegs G.toGraphData h Q L) (H' : HasLegs G'.toGraphData h Q L)
    (ha : G.AgreeOutside G'.toGraphData (h '' Q)) :
    G.support \ h '' interior Q ⊆ G'.support := by
  rintro x ⟨hx, hn⟩
  by_cases hxQ : x ∈ h '' Q
  · obtain ⟨z, hz, rfl⟩ := exists_mem_frontier hxQ hn
    obtain ⟨y, hy, rfl⟩ := H.exists_leg z hz hx
    exact mem_support_of_isLegAt (H'.isLegAt y hy)
  · exact support_sdiff_subset hQ ha.1 ⟨hx, hxQ⟩

end FurtherTheorems.AnnularNets
