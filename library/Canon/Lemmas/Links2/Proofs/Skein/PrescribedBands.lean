/-
A ribbon graph of a 3-manifold as the picture of a graph whose bands are given on a compact set.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SideField

/-!
# Graphs with prescribed bands and a given picture

A ribbon graph of an oriented 3-manifold (`RibbonGraphB.InManifold`) is the picture of a closed
graph given by framed curves and squares (`Canon.ClosedEmbeddedRibbonGraph`).  The bands of this
graph can be prescribed on a compact set without coupons.

## Main results

* `Published2.Links.RibbonSkein.exists_isPictureOf_band`
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open RibbonGraphB (det3 level dirParam outward)
open _root_.RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A field of vectors moved from one chart of space to another. -/
def moveField (α ψ : SpaceChart o) (w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ψ.pull (ψ.chart p) (α.push (α.inv (ψ.chart p)) (w (α.inv (ψ.chart p))))

/-- The places in the second chart of points of both charts are an open set. -/
theorem isOpen_overlap (α ψ : SpaceChart o) : IsOpen (ψ.nhd ∩ ψ.chart ⁻¹' α.image) :=
  ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.isOpen_nhd α.isOpen_image

/-- A smooth field of vectors moved to another chart is smooth. -/
theorem contDiffOn_moveField {α ψ : SpaceChart o} {w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hw : ContDiffOn ℝ ∞ w α.nhd) :
    ContDiffOn ℝ ∞ (moveField α ψ w) (ψ.nhd ∩ ψ.chart ⁻¹' α.image) := by
  intro p hp
  set κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := α.inv ∘ ψ.chart
  set τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := ψ.inv ∘ α.chart
  have hκm : ∀ q ∈ ψ.nhd ∩ ψ.chart ⁻¹' α.image, κ q ∈ α.nhd ∧ α.chart (κ q) = ψ.chart q :=
    fun q hq => ⟨α.inv_mem hq.2, α.chart_inv hq.2⟩
  have hκ : ContDiffAt ℝ ∞ κ p := contMDiffAt_iff_contDiffAt.1
    ((α.contMDiffOn_inv.contMDiffAt (α.isOpen_image.mem_nhds hp.2)).comp p
      (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_nhd.mem_nhds hp.1)))
  have hτ : ∀ q ∈ ψ.nhd ∩ ψ.chart ⁻¹' α.image,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ τ (κ q) := fun q hq => by
    have h1 : ψ.chart q ∈ ψ.image := ⟨q, hq.1, rfl⟩
    refine ContMDiffAt.comp (κ q) ?_
      (α.contMDiffOn.contMDiffAt (α.isOpen_nhd.mem_nhds (hκm q hq).1))
    rw [(hκm q hq).2]
    exact ψ.contMDiffOn_inv.contMDiffAt (ψ.isOpen_image.mem_nhds h1)
  have he : ∀ q ∈ ψ.nhd ∩ ψ.chart ⁻¹' α.image, moveField α ψ w q = fderiv ℝ τ (κ q) (w (κ q)) := by
    intro q hq
    have h1 : ψ.chart q ∈ ψ.image := ⟨q, hq.1, rfl⟩
    have h2 := mfderiv_comp (κ q) (g := ψ.inv) (f := α.chart)
      (by rw [(hκm q hq).2]; exact ψ.mdifferentiableAt_inv h1)
      (α.mdifferentiableAt_chart (hκm q hq).1)
    rw [mfderiv_eq_fderiv] at h2
    have h3 := DFunLike.congr_fun h2 (w (κ q))
    refine Eq.trans ?_ h3.symm
    show ψ.pull (ψ.chart q) (α.push (κ q) (w (κ q))) = ψ.pull (α.chart (κ q)) _
    rw [(hκm q hq).2]
    rfl
  refine ContDiffWithinAt.congr ?_ he (he p hp)
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ τ) (κ p) :=
    (contMDiffAt_iff_contDiffAt.1 (hτ p hp)).fderiv_right (by simp)
  exact ((h1.comp p hκ).clm_apply
    ((hw.contDiffAt (α.isOpen_nhd.mem_nhds (hκm p hp).1)).comp p hκ)).contDiffWithinAt

/-- **A graph with prescribed bands and a given picture.**  Let `w` be a field of vectors in a chart
of space that completes the directions and normals of a ribbon graph to positive frames at its
points in the compact set `K`, and let the coupons of the graph be off `K`.  Then the ribbon graph
is the picture of a closed graph whose band vectors in `K` are those of the field. -/
theorem exists_isPictureOf_band [T2Space M] (T' : RibbonGraphB.InManifold V o) (α : SpaceChart o)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKα : K ⊆ α.nhd) {w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hw : ContDiffOn ℝ ∞ w α.nhd)
    (hpos : ∀ z ∈ T'.strands, ∀ q ∈ K, α.chart q = z.1 →
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 (α.push q (w q)) z.2.2.1))
    (hcoupon : ∀ c ∈ T'.coupons, Disjoint (range c.1) (α.chart '' K)) :
    ∃ T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M, IsPictureOf T T' ∧
      ∀ e, ∀ t ∈ T.1.domain e, ∀ q ∈ K, α.chart q = T.1.curve e t →
        ((T.1.band e t).2 : EuclideanSpace ℝ (Fin 3)) = α.push q (w q) := by
  obtain rfl | ⟨P, rfl⟩ := T'.eq_void_or_exists_graph_eq
  · obtain ⟨T, hT⟩ := exists_graph_isPictureOf (RibbonGraphB.InManifold.void o (C := V))
    exact ⟨T, hT, fun e t ht => (hT.carrier_eq.symm.subset (curve_mem_image e ht)).elim⟩
  let ψ : SpaceChart o := ⟨P.nhd, P.chart, P.isOpen_nhd, P.contMDiffOn_chart, P.injOn_chart,
    P.preservesAt_chart⟩
  have hαK : IsCompact (α.chart '' K) :=
    hK.image_of_continuousOn (α.contMDiffOn.continuousOn.mono hKα)
  set K' : Set (ℝ × ℝ × ℝ) := P.diagram.support ∩ P.chart ⁻¹' (α.chart '' K)
  have hK' : IsCompact K' := P.diagram.isCompact_support.of_isClosed_subset
    ((P.continuousOn_chart.mono P.support_subset_nhd).preimage_isClosed_of_isClosed
      P.diagram.isCompact_support.isClosed hαK.isClosed) inter_subset_left
  have hfield : ∀ p ∈ K', ∀ q ∈ K, α.chart q = P.chart p →
      ψ.push p (moveField α ψ w p) = α.push q (w q) := by
    intro p hp q hq he
    have hp1 : p ∈ ψ.nhd := P.support_subset_nhd hp.1
    have hx : ψ.chart p ∈ ψ.image := ⟨p, hp1, rfl⟩
    have h1 := ψ.push_pull hx (α.push (α.inv (ψ.chart p)) (w (α.inv (ψ.chart p))))
    rw [ψ.inv_chart hp1] at h1
    have h2 : α.inv (ψ.chart p) = q := by
      rw [show ψ.chart p = α.chart q from he.symm]
      exact α.inv_chart (hKα hq)
    exact h1.trans (by rw [h2])
  have hside : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P.diagram.strand r s ∈ K' →
      0 < det3 (P.diagram.dirVel r s) (moveField α ψ w (P.diagram.strand r s))
        (P.diagram.framing r s) := by
    intro r s hs hp
    obtain ⟨q, hq, he⟩ := hp.2
    have hp1 : P.diagram.strand r s ∈ ψ.nhd := P.support_subset_nhd hp.1
    rw [← ψ.isPositiveFrame_push_iff hp1, hfield _ hp q hq he]
    have h := hpos _ ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩ q hq he
    simp only [one_mul, one_smul, zero_smul, add_zero] at h
    exact h
  have hleg : ∀ ℓ : P.diagram.graph.Leg, P.diagram.strand (P.diagram.graph.legEnd ℓ).1
      (level (P.diagram.graph.legEnd ℓ).2) ∉ K' := by
    intro ℓ hp
    refine disjoint_left.1 (hcoupon
      (P.chart ∘ RibbonGraphB.unitSquare.domRestrict (P.diagram.plaque ℓ.coupon),
        Arrow.mk (P.diagram.colouring.coupon ℓ.coupon))
      ⟨_, ⟨ℓ.coupon, rfl⟩, rfl, .refl _⟩) ?_ hp.2
    exact ⟨⟨_, P.diagram.legBase_mem_unitSquare ℓ⟩,
      congrArg P.chart (P.diagram.strand_legEnd ℓ).symm⟩
  obtain ⟨R⟩ := P.diagram.exists_realisation
  obtain ⟨R', -, hR', -⟩ := RibbonGraph.exists_realisation_side R hK' (isOpen_overlap α ψ)
    (fun p hp => ⟨P.support_subset_nhd hp.1, image_mono hKα hp.2⟩) (contDiffOn_moveField hw)
    hside hleg
  have hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) P.chart P.nhd :=
    ⟨P.isOpen_nhd, P.contMDiffOn_chart, P.injOn_chart, fun p hp => (ψ.bijective_push hp).1⟩
  refine ⟨_, isPictureOf_embedded P R' hψ, ?_⟩
  have key : ∀ r u, (P.diagram.graph.annular r = true ∨ u ∈ Icc (0 : ℝ) 1) → ∀ q ∈ K,
      α.chart q = P.chart (P.diagram.strand r u) →
      ψ.push (P.diagram.strand r u) (R'.side r u) = α.push q (w q) := fun r u hu q hq he => by
    have hp : P.diagram.strand r u ∈ K' :=
      ⟨P.diagram.strand_mem_support_or r hu, q, hq, he⟩
    rw [hR' r u hp]
    exact hfield _ hp q hq he
  rintro (i | i) t ht q hq he
  · exact key _ _ (.inl (RibbonGraphB.Diagram.Realisation.loopIndex P.diagram i).2) q hq he
  · exact key _ _ (.inr (RibbonGraphB.dirParam_mem_Icc ht)) q hq he

end Published2.Links.RibbonSkein
