/-
Twisted curves avoid the region of the basepoint off the support of the twist.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving

/-!
# The ray of the basepoint

A twisted curve misses the ray of the basepoint.  Off the support of the twist its surface
projection is open, so it misses a whole neighbourhood of the ray that is the same for all curves.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.baseComponent`: the neighbourhood.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.notMem_baseComponent`: the curves miss it.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {V : Set H.Surface}

variable (H) in
/-- The region of the basepoint off the curves and the support of the twist. -/
def TwistedDiagram.baseComponent : Set H.Surface :=
  connectedComponentIn (H.alphaSet ∪ H.betaSet ∪ H.twist.support)ᶜ
    (H.endChart.symm ((1 / 2 : ℝ) : ℂ))

variable (H) in
/-- It is open. -/
theorem TwistedDiagram.isOpen_baseComponent : IsOpen H.baseComponent :=
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  (((DomainFiniteness.isClosed_alphaSet H.1).union
    (DomainFiniteness.isClosed_betaSet H.1)).union
      H.twist.isClosed_support).isOpen_compl.connectedComponentIn

variable (H) in
/-- It contains the ray of the basepoint. -/
theorem TwistedDiagram.baseRay_subset : H.baseRay ⊆ H.baseComponent := by
  refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Ioo.image _
    (H.endChart.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn fun r hr => ?_))
    ⟨1 / 2, by norm_num, rfl⟩ fun a ha => ?_
  · rw [H.endChart_spec.2.2.1]
    simp [abs_lt, hr.2, show (-1 : ℝ) < r by linarith [hr.1]]
  · obtain ⟨hsrc, hα⟩ := DomainFiniteness.baseRay_subset H.1 ha
    rintro ((h | h) | h)
    · exact hα h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
    · exact disjoint_left.1 H.twist.disjoint_support h hsrc

/-- **A twisted curve avoids it.**  Off the support the surface projection is open, so it covers a
connected set of points off the curves and the support or misses it. -/
theorem IsCurveData.notMem_baseComponent {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (q : X) :
    u q ∉ H.baseComponent := by
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hI := h.isInsideCurve hJ
  set m := H.moving Pm Pp u v
  have hsub : H.baseComponent ⊆ (H.alphaSet ∪ H.betaSet ∪ H.twist.support)ᶜ :=
    connectedComponentIn_subset _ _
  have hm : ∀ r, (m r ∉ H.twist.support ∨ u r ∉ H.twist.support) → m r = u r := fun r hr => by
    by_cases hP : r ∈ Pm ∪ Pp
    · exact TwistedDiagram.moving_of_mem hP
    · rw [show m r = _ from TwistedDiagram.moving_of_notMem hP] at hr ⊢
      exact H.twist.toFun_of_notMem _ _ fun hs =>
        hr.elim (fun h' => h' (H.twist.apply_mem_support _ hs)) fun h' => h' hs
  intro hq
  have hmq : m q = u q := hm q (.inr fun hs => hsub hq (.inr hs))
  have hopen : ∀ a ∈ H.baseComponent, a ∈ range m → a ∈ interior (range m) := by
    rintro _ ha ⟨r, rfl⟩
    have hr : m r ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support := hsub ha
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset (((hI.local_cases
      (hI.notMem_boundary hr)).resolve_left (hI.not_eventually_eq hr)).2.1 univ univ_mem)
        (image_subset_range _ _))
  have hcov : H.baseComponent ⊆ interior (range m) :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      (isCompact_range hI.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
      (fun a ha => (em (a ∈ range m)).imp (hopen a ha) id)
      ⟨u q, hq, hopen _ hq ⟨q, hmq⟩⟩
  have hray : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
  have h0 := H.baseRay_subset hray
  obtain ⟨r, hr⟩ := interior_subset (hcov h0)
  exact h.avoids r (hm r (.inl fun hs => hsub h0 (.inr (hr ▸ hs))) ▸ hr ▸ hray)

end BorderedFloer.Isotopy
