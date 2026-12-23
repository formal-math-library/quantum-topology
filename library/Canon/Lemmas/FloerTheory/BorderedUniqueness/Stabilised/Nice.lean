/-
Stabilised nice diagrams are nice.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Corners

/-!
# Nice diagrams after a stabilisation

A stabilisation in the region of the basepoint carries every other region, with its corners and
its coordinates at the puncture, so it keeps a nice diagram nice.

## Main results

* `isNiceBordered_of_baseStabilisation`: stabilisations keep nice diagrams nice.
-/

open Set Metric Filter Topology HeegaardFloer BorderedFloer BorderedFloer.Gluing
open scoped Manifold

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A region that misses the direction of the basepoint misses its region. -/
theorem disjoint_baseRegion {H : AnalyticBorderedDiagram Z} {a : H.Surface}
    (h : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) H.baseRay) :
    Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) H.baseRegion := by
  rw [Set.disjoint_left]
  intro z hz hzb
  obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 hzb
  refine disjoint_left.1 h ?_ hr
  rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hzr]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hzr⟩)

/-- **A stabilisation in the region of the basepoint keeps a nice diagram nice.** -/
theorem isNiceBordered_of_baseStabilisation {H K : AnalyticBorderedDiagram Z}
    (e : BaseStabilisation H K) (h : IsNiceBordered H) : IsNiceBordered K := by
  refine ⟨fun p hp => K.exists_isCrossingChart hp, fun y hy hray => ?_⟩
  obtain ⟨a, ⟨ha, has⟩, rfl⟩ := e.compl_curves_eq.subset hy
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a with hR
  have hRray : Disjoint R H.baseRay := by
    rw [Set.disjoint_left]
    intro b hb hbr
    refine disjoint_left.1 hray ?_ (e.image_baseRay ▸ mem_image_of_mem e.map hbr)
    rw [e.component_eq ha has]
    exact mem_image_of_mem _ ⟨hb, e.source_endChart (DomainFiniteness.baseRay_subset H hbr).1⟩
  have hcl : closure R ⊆ e.map.source :=
    (closure_minimal (fun z hz => disjoint_left.1 (disjoint_baseRegion hRray) hz)
      (Strips.isOpen_baseRegion H).isClosed_compl).trans fun z hz => e.mem_source hz
  have hRs : R ⊆ e.map.source := subset_closure.trans hcl
  have himage : connectedComponentIn (K.alphaSet ∪ K.betaSet)ᶜ (e.map a) = e.map '' R := by
    rw [e.component_eq ha has, inter_eq_left.2 hRs]
  have hcorners : ∀ {n}, HasCorners H.alphaSet H.betaSet n R →
      HasCorners K.alphaSet K.betaSet n
        (connectedComponentIn (K.alphaSet ∪ K.betaSet)ᶜ (e.map a)) :=
    fun {n} hn => hasCorners_image (f := e.map) (fun x hx => e.map_mem_alphaSet_iff hx)
      (fun x hx => e.map_mem_betaSet_iff hx) ha (Gluing.isOpen_region H a) hcl
      (fun x hx => e.mem_source_of_mem (Or.inl hx.1)) hn
  rcases h.2 a ha hRray with ⟨hdisj, ⟨φ⟩, hc⟩ | ⟨q, q', hqq, ⟨F, hF, hFi, hFR, hpol⟩, hc⟩
  · refine .inl ⟨?_, ⟨(Homeomorph.setCongr himage).trans
      ((e.map.homeomorphOfImageSubsetSource hRs rfl).symm.trans φ)⟩, hc.imp hcorners hcorners⟩
    rw [himage, ← e.chart_image, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact disjoint_left.1 hdisj hz
      (e.map.injOn (e.source_endChart hz') (hRs hz) he ▸ hz')
  · have hFs : MapsTo F (Ioo 0 1 ×ˢ Ioo 0 1) e.map.source := fun z hz =>
      hRs (hFR.subset (mem_image_of_mem F hz))
    refine .inr ⟨q, q', hqq, ⟨e.map ∘ F, e.map.continuousOn.comp hF hFs,
      e.map.injOn.comp hFi hFs, by rw [image_comp, hFR, himage], fun s hs t ht => ⟨?_, ?_⟩⟩,
      hcorners hc⟩
    · intro htt
      rw [Function.comp_apply, (hpol s hs t ht).1 htt, endPoint, endPoint, e.angle_eq]
      exact e.map_endChart_symm (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2)
    · rintro htt ⟨z, hz, he⟩
      have hz1 : z ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))
      rw [Function.comp_apply, ← e.map_endChart_symm hz1] at he
      exact (hpol s hs t ht).2 htt ⟨z, hz, e.map.injOn
        (e.source_endChart (H.endChart.map_target (H.endChart_spec.2.2.1 ▸ hz1)))
        (hFs (mk_mem_prod hs ht)) he⟩

end FloerTheory.BorderedUniqueness.Stabilised

end
