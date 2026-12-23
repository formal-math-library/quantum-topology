/-
The genus of the fibre of a fibred zero surgery is at least that of the knot.
-/
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.Separating
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound
import Canon.Topology.FiberBundle.Classical

/-!
# The genus of the fibre of a fibred zero surgery

A fibre of a bundle over the circle whose fibre is a closed surface is a surface in the 3-manifold
that does not separate it. So a fibre of the zero surgery on a knot bounds the genus of the knot.

## Main results

* `FurtherTheorems.ZeroSurgery.isProperSubmanifold_fibre`
* `FurtherTheorems.ZeroSurgery.isConnected_preimage_of_isFiberBundle`
* `FurtherTheorems.ZeroSurgery.genus_le_of_isFiberBundle`
-/

open Metric Set Topology TopManifold
open scoped Manifold

noncomputable section

namespace FurtherTheorems.ZeroSurgery

section Bundle

variable {F Z B : Type*} [TopologicalSpace F] [TopologicalSpace Z] [TopologicalSpace B] {p : Z → B}

/-- A bundle map is open. -/
theorem isOpenMap_of_isFiberBundle (h : Bundle.IsFiberBundle F p) : IsOpenMap p :=
  .of_nhds_le fun x => by
    obtain ⟨e, he⟩ := h (p x)
    exact (e.map_proj_nhds (e.mem_source.2 he)).ge

/-- A bundle map is continuous. -/
theorem continuous_of_isFiberBundle (h : Bundle.IsFiberBundle F p) : Continuous p :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, he⟩ := h (p x)
    exact e.continuousAt_proj (e.mem_source.2 he)

/-- If the fibre is connected, so is the part of the total space over a connected set. -/
theorem isConnected_preimage_of_isFiberBundle [ConnectedSpace F] (h : Bundle.IsFiberBundle F p)
    {U : Set B} (hc : IsConnected U) : IsConnected (p ⁻¹' U) := by
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hc
  have hfib (b : B) : IsConnected (p ⁻¹' {b}) := by
    obtain ⟨e, he⟩ := h b
    exact isConnected_iff_connectedSpace.2 ((e.preimageSingletonHomeomorph he).symm.surjective
      |>.connectedSpace (Homeomorph.continuous _))
  have hq : IsCoinducing (U.restrictPreimage p) :=
    (((isOpenMap_of_isFiberBundle h).restrictPreimage U).isQuotientMap
      ((continuous_of_isFiberBundle h).restrictPreimage)
      (Function.Surjective.restrictPreimage U fun b => (hfib b).nonempty)).isCoinducing
  refine isConnected_iff_connectedSpace.2 (connectedSpace_iff_univ.2
    (hq.isConnected_preimage_of_isClosed (t := univ) (fun b => ?_) isClosed_univ isConnected_univ))
  have hb : Subtype.val '' (U.restrictPreimage p ⁻¹' {b}) = p ⁻¹' {(b : B)} := by
    ext x
    simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists, exists_and_right,
      exists_eq_right, Subtype.ext_iff, restrictPreimage_coe]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ b.2, h⟩⟩
  have := hb ▸ hfib b
  exact ⟨this.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 this.isPreconnected⟩

/-- **The fibres of a bundle of manifolds are proper submanifolds.** -/
theorem isProperSubmanifold_fibre {k m : ℕ} [NeZero (k + m)] [T1Space B]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) F] [ChartedSpace (EuclideanSpace ℝ (Fin m)) B]
    (h : Bundle.IsFiberBundle F p) (b : B) : IsProperSubmanifold (k + m) k (p ⁻¹' {b}) := by
  refine ⟨Nat.le_add_right k m, isClosed_singleton.preimage (continuous_of_isFiberBundle h),
    fun x hx => .inl ?_⟩
  obtain ⟨e, he⟩ := h b
  obtain rfl : p x = b := hx
  obtain ⟨φ, hφ, h0⟩ := exists_chart_eq_zero (chartAt (EuclideanSpace ℝ (Fin m)) (p x))
    (mem_chart_source _ (p x))
  have hx' : x ∈ e.source := e.mem_source.2 he
  refine .of_openPartialHomeomorph (S' := univ ×ˢ {p x}) (e.toOpenPartialHomeomorph.trans
    (Homeomorph.prodComm B F).toOpenPartialHomeomorph) (by simpa using hx') (fun y hy => ?_) ?_
  · have hy' : y ∈ e.source := hy.1
    simp [e.coe_fst hy']
  · change HasFlatChartAt (k + m) k _ ((e x).2, (e x).1)
    rw [e.coe_fst hx']
    exact hasFlatChartAt_prod_singleton (chartAt _ (e x).2) φ (mem_chart_source _ _) hφ h0

end Bundle

/-- **The genus of a knot is at most that of the fibre** of a bundle from the zero surgery on it to
the circle whose fibre is a closed surface. -/
theorem genus_le_of_isFiberBundle {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} (hz : T.IsZeroFramed) {W F : Type*} [TopologicalSpace W] [TopologicalSpace F]
    {g : ℕ} (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (hF : Surface.IsOfType F g 0 0) {p : C(W, Circle)} (hp : Bundle.IsFiberBundle F p) :
    Knot.genus K ≤ g := by
  obtain ⟨f⟩ := FurtherTheory.nonempty_homeomorph_standard hF
  have hp' : Bundle.IsFiberBundle (Surface.standard g) p := fun b =>
    let ⟨e, he⟩ := hp b
    ⟨e.transFiberHomeomorph f, he⟩
  have : ConnectedSpace F := hF.connectedSpace
  obtain ⟨e, he⟩ := hp 1
  exact Knot.genus_le_of_isDehnSurgery_of_isConnected_compl_proved K T hz W hW g (p ⁻¹' {1})
    (isProperSubmanifold_fibre (k := 2) (m := 1) hp' 1)
    (hF.of_homeomorph (e.preimageSingletonHomeomorph he).symm)
    (isConnected_preimage_of_isFiberBundle hp
      (Circle.isPathConnected_compl_singleton 1).isConnected)

end FurtherTheorems.ZeroSurgery
