/-
Nice bordered diagrams by isotopies, for a sphere as boundary.
-/
import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.CornerCount
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.Domains
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.NiceIsotopy

/-!
# Nice diagrams of manifolds with sphere boundary

A diagram with sphere boundary is nice and admissible as soon as its pointed diagram is nice.  The
β-circles of every such diagram are isotopic to those of a nice one.

## Main results

* `FurtherProofs.BorderedSphere.isNiceBordered_of_isNice`, `isAdmissible_of_isNice`.
* `FurtherProofs.BorderedSphere.exists_betaCurves_isNice`: the circles.
* `FurtherProofs.BorderedSphere.exists_isBetaIsotopy_isNice`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Nice
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FurtherProofs.BorderedSphere

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] surfaceFrame pointed

variable {Z : PointedMatchedCircle 0} {H : AnalyticBorderedDiagram Z}

/-- **A diagram with a nice pointed diagram is nice.** -/
theorem isNiceBordered_of_isNice (hn : (pointed H).IsNice) : IsNiceBordered H := by
  classical
  refine ⟨fun p hp => H.exists_isCrossingChart hp, fun x hx hbase => Or.inl ?_⟩
  obtain ⟨hc₀, hc₁, hoff⟩ := endChart_source_spec H
  set C := (pointed H).curves
  let f : OpenPartialHomeomorph H.Surface (pointed H).surface :=
    .ofSet {H.puncture}ᶜ isOpen_compl_singleton
  have hA : ∀ y ∈ f.source, f y ∈ C.alphaUnion ↔ y ∈ H.alphaSet := fun y hy => by
    rw [mem_alphaSet_iff H hy]
    exact iff_of_eq (congrArg (y ∈ ·) (alphaUnion_system H H.beta))
  have hB : ∀ y ∈ f.source, f y ∈ C.betaUnion ↔ y ∈ H.betaSet := fun y _ => Iff.rfl
  have hne : ∀ {y : H.Surface}, y ∉ H.alphaSet ∪ H.betaSet → y ≠ H.puncture := fun hy e =>
    hy (.inl ((alphaSet_eq H).symm ▸ .inl e))
  have hcompl : ∀ {y : H.Surface}, y ≠ H.puncture →
      ((y : (pointed H).surface) ∈ C.complement ↔ y ∈ (H.alphaSet ∪ H.betaSet)ᶜ) := fun {y} hy =>
    not_congr (or_congr (hA y hy) (hB y hy))
  have hsrc : H.endChart.source ⊆ C.complement := fun y hy h => hoff hy (h.imp_left
    (iff_of_eq (congrArg (y ∈ ·) (alphaUnion_system H H.beta))).1)
  set R : C.Region := ConnectedComponents.mk ⟨x, (hcompl (hne hx)).2 hx⟩
  have hxR : (x : (pointed H).surface) ∈ C.regionSet R := mem_regionSet.2 ⟨_, rfl⟩
  have hconn : IsPreconnected (C.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hxR]
    exact isPreconnected_connectedComponentIn
  -- the region is not that of the puncture, which contains the ray of the basepoint
  have hpR : (H.puncture : (pointed H).surface) ∉ C.regionSet R := fun hpR => by
    have hsub : H.endChart.source ⊆ C.regionSet R :=
      subset_regionSet_of_isPreconnected hc₀ hsrc H.endChart_spec.1 hpR
    have hray : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
    have hoff' := DomainFiniteness.baseRay_subset H hray
    have hU := Surface.isPreconnected_diff_singleton_of_isOpen (M := H.Surface) hconn
      H.endChart.open_source H.endChart_spec.1 hsub hc₁
    refine Set.disjoint_left.1 hbase (hU.subset_connectedComponentIn ⟨hxR, hne hx⟩
      (fun y hy => (hcompl hy.2).1 (regionSet_subset_complement R hy.1))
      ⟨hsub hoff'.1, fun e => hoff'.2 ?_⟩) hray
    exact (alphaSet_eq H).symm ▸ .inl e
  have hcomp : connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x = C.regionSet R := by
    refine subset_antisymm (subset_regionSet_of_isPreconnected
      isPreconnected_connectedComponentIn (fun y hy => ?_) (mem_connectedComponentIn hx) hxR)
      (hconn.subset_connectedComponentIn hxR fun y hy =>
        (hcompl fun e => hpR (e ▸ hy)).1 (regionSet_subset_complement R hy))
    have h := connectedComponentIn_subset _ _ hy
    exact (hcompl (hne h)).2 h
  obtain ⟨-, -, -, ⟨G⟩⟩ := finite_and_dense (pointed H).isCurveChange_self
  have := (pointed H).finite_crossings.fintype
  obtain ⟨n, hn2, hP⟩ : ∃ n : ℕ, (n = 1 ∨ n = 2) ∧ C.IsPolygonRegion (pointed H).orientation n R :=
    (hn R fun _ => hpR).elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨2, .inr rfl, h⟩
  have hcor : HasCorners H.alphaSet H.betaSet (2 * n)
      (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
    refine hasCorners_of_darts G.isTransverse (f := f) hA hB
      (fun y hy e => (puncture_notMem H).2 (e ▸ hy.2))
      (fun y _ => iff_of_eq (congrArg (y ∈ ·) hcomp)) ?_
    rw [← G.card_dartRegion_eq hP, ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_filter_univ]
    congr 1
    ext d
    exact and_iff_left fun e => (puncture_notMem H).2 (e ▸ d.1.2.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp]
    exact Set.disjoint_left.2 fun y hy hy' => hpR
      (subset_regionSet_of_isPreconnected hc₀ hsrc hy' hy H.endChart_spec.1)
  · rw [hcomp]
    exact ⟨hP.1.some.trans ((Homeomorph.unitBall.symm.trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans Homeomorph.unitBall)⟩
  · rcases hn2 with rfl | rfl
    exacts [.inl hcor, .inr hcor]

/-- Circles that form a transverse system with the α-circles cross them. -/
theorem crosses_of_isTransverse {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (B : BetaCurves H r)
    (h : (system H B.beta).IsTransverse (surfaceFrame H).orientation) :
    ((AlphaCurves.self H).shrink hr.1 hr.2).Crosses B := by
  refine ⟨fun i j x y hxy => ?_, fun i => i.elim0⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
  obtain ⟨η, rfl⟩ := Circle.exp_surjective y
  change H.alpha i (Circle.exp θ) = B.beta j (Circle.exp η) at hxy
  have hA : ∀ v : ℝ, H.alpha i (Circle.exp v) ∈ (system H B.beta).alphaUnion := fun v => by
    rw [alphaUnion_system]
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩
  have hB : ∀ v : ℝ, B.beta j (Circle.exp v) ∈ (system H B.beta).betaUnion := fun v =>
    mem_iUnion.2 ⟨j, mem_range_self _⟩
  obtain ⟨⟨c, hpos, hsrc, -, -, hax, hbx⟩⟩ := h _ ⟨hxy ▸ hA θ, hB η⟩
  have hca : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => H.alpha i (Circle.exp v) :=
    ((H.circle_spec.2.1 i).1.comp_circleExp (by simp)).1.of_le (by simp)
  have hcb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => B.beta j (Circle.exp v) :=
    ((B.circle_spec.1 j).1.comp_circleExp (by simp)).1.of_le (by simp)
  have hsrc' : H.alpha i (Circle.exp θ) ∈ c.source := hxy ▸ hsrc
  have hne := Sutured.Nice.velocity_independent_of_axes (F := surfaceFrame H) hca hcb hxy
    (DomainFiniteness.velocity_ne_zero (H.circle_spec.2.1 i).1 _)
    (DomainFiniteness.velocity_ne_zero (B.circle_spec.1 j).1 _) hpos.1 hsrc'
    ((hca.continuous.continuousAt.eventually_mem (c.open_source.mem_nhds hsrc')).mono
      fun v hv => (hax _ hv).1 (hA v))
    ((hcb.continuous.continuousAt.eventually_mem (c.open_source.mem_nhds hsrc)).mono
      fun v hv => (hbx _ hv).1 (hB v))
  intro him
  refine hne ?_
  simp only [AlphaCurves.shrink, AlphaCurves.self, Complex.mul_im, Complex.conj_re,
    Complex.conj_im] at him ⊢
  linarith!

/-- **A diagram with a nice pointed diagram is admissible.** -/
theorem isAdmissible_of_isNice (hn : (pointed H).IsNice) : H.IsAdmissible := by
  have h := isAdmissibleDiagram_of_isAdmissible (H := (pointed H).curves) Topology.IsEmbedding.id
    (pointed H).isTransverse ((pointed H).isAdmissible_of_isNice hn) (n := H.genus)
    (α := alphaCircle H) (β := H.beta) (b := {H.puncture}) (image_id _).symm (image_id _).symm
    (by rw [image_id]; rintro _ ⟨i, rfl⟩; rfl)
  rw [range_id] at h
  exact isAdmissible_iff.2 h

/-- Small closed discs at the puncture lie in any neighbourhood of it. -/
theorem exists_closure_endDisc_subset {N : Set H.Surface} (hN : N ∈ 𝓝 H.puncture) {r : ℝ}
    (hr : 0 < r) : ∃ s, 0 < s ∧ s ≤ r ∧ closure (endDisc H s) ⊆ N := by
  obtain ⟨hp, hp0, htgt, -⟩ := H.endChart_spec
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hp]
  have hc : ContinuousAt H.endChart.symm 0 :=
    H.endChart.continuousAt_symm (htgt ▸ mem_ball_self one_pos)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (hc (h0.symm ▸ hN))
  obtain ⟨s, hs, hsm⟩ := exists_between (lt_min hr (lt_min hε one_pos))
  obtain ⟨hsr, hsε, hs1⟩ := (lt_min_iff.1 hsm).imp_right lt_min_iff.1
  refine ⟨s, hs, hsr.le, (closure_minimal (image_mono ball_subset_closedBall)
    (H.isClosed_image_closedBall hs1)).trans (image_subset_iff.2 fun z hz => hεN ?_)⟩
  exact closedBall_subset_ball hsε hz

/-- **Nice circles by isotopies.**  An isotopy off a disc at the puncture moves the β-circles to
those of a nice diagram. -/
theorem exists_betaCurves_isNice (H : AnalyticBorderedDiagram Z) :
    ∃ N ∈ 𝓝 H.puncture, ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) N) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1)
      (B : BetaCurves H r) (hx : ((AlphaCurves.self H).shrink hr.1 hr.2).Crosses B),
      closure (endDisc H r) ⊆ N ∧ (∀ j, range (B.beta j) = A.map 1 '' range (H.beta j)) ∧
        (pointed (((AlphaCurves.self H).shrink hr.1 hr.2).diagram B hr hx)).IsNice := by
  obtain ⟨c, ⟨⟨P, hP⟩, ha, hb, N, hN, A, hA⟩, hn⟩ := exists_isotopy_isNice H
  obtain ⟨r, hr, B, hB⟩ := (surfaceMatchOfIsotopy H hN A).exists_betaCurves rfl
  obtain ⟨s, hs, hsr, hsN⟩ := exists_closure_endDisc_subset hN hr.1
  have hBr : ∀ j, range ((B.shrink hsr).beta j) = A.map 1 '' range (H.beta j) := fun j => by
    show range (B.beta j) = _
    rw [hB, range_comp]
    rfl
  obtain rfl : c = system H (B.shrink hsr).beta := by
    obtain ⟨cα, cβ, cw⟩ := c
    obtain rfl : cα = _ := ha
    obtain rfl : cw = _ := hb
    obtain rfl : cβ = fun j => range ((B.shrink hsr).beta j) :=
      funext fun j => (hA j).trans (hBr j).symm
    rfl
  exact ⟨N, hN, A, s, ⟨hs, hsr.trans hr.2⟩, B.shrink hsr,
    crosses_of_isTransverse ⟨hs, hsr.trans hr.2⟩ _ hP.2.2.2.2.1, hsN, hBr, hn⟩

/-- **Nice diagrams by isotopies.**  An isotopy of the β-circles leads from a nice admissible
diagram to the given one. -/
theorem exists_isBetaIsotopy_isNice (H : AnalyticBorderedDiagram Z) :
    ∃ H' : AnalyticBorderedDiagram Z, IsBetaIsotopy H' H ∧ H'.IsAdmissible ∧
      (pointed H').IsNice ∧ IsNiceBordered H' := by
  obtain ⟨N, hN, A, r, hr, B, hx, -, hBr, hn⟩ := exists_betaCurves_isNice H
  refine ⟨_, IsBetaIsotopy.symm ⟨surfaceMatchOfSelf hr hx, ⟨Equiv.refl _, fun i => image_id _⟩,
    fun i => i.elim0, N, hN, A, Equiv.refl _, fun j => ?_⟩, isAdmissible_of_isNice hn, hn,
    isNiceBordered_of_isNice hn⟩
  show A.map 1 '' (id '' range (H.beta j)) = range (B.beta j)
  rw [image_id, hBr]

end FurtherProofs.BorderedSphere

end
