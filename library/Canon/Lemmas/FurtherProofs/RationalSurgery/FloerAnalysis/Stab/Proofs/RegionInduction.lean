/-
Invariance under stabilisation passes from the regions of the basepoints to all regions.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.PointInvariance

/-!
# From the regions of the basepoints to all regions

A region is joined to that of a basepoint by a path that crosses only upper circles, as every
component of the complement of the lower circles holds a basepoint.  So it is enough to know
invariance at the regions of the basepoints and that it passes across an upper circle.

## Main results

* `FloerAnalysis.Stab.forall_of_crossing`: a property of the regions at every point.
* `FloerAnalysis.Stab.isInvariantAt_of_crossing`: invariance at every point.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open PointedDiagram

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- The points at which a stabilisation may be made are dense. -/
theorem dense_compl_avoided : Dense (avoided D z)ᶜ := by
  have hne : ∀ x : D.Surface, (𝓝[≠] x).NeBot := fun x => by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun t ht => ?_)
    obtain ⟨N, -, -, hN, -, y, hy⟩ := exists_punctured_preconnected ht
    exact ⟨y, hN hy.1, hy.2⟩
  have h : Dense ((⋃ i, range (D.lower i))ᶜ ∩ (⋃ j, range (D.upper j))ᶜ) :=
    (dense_compl_iUnion_range D.isCurveFamily_lower).inter_of_isOpen_left
      (dense_compl_iUnion_range D.isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).isOpen_compl
  refine (h.sdiff_finite ((finite_range D.w).union z.finite_toSet)).mono ?_
  rintro x ⟨⟨h1, h2⟩, h3⟩
  simp only [avoided, mem_compl_iff, mem_union, not_or] at h1 h2 h3 ⊢
  exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩

/-- Near a point off the lower circles a property that depends on the region only is constant,
when it passes across the upper circles. -/
theorem exists_nhds_iff_of_crossing {I : D.Surface → Prop}
    (hregion : ∀ a b, I a → b ∈ connectedComponentIn (avoided D z)ᶜ a → I b)
    (hcross : ∀ j, ∀ q ∈ range (D.upper j), q ∉ ⋃ i, range (D.lower i) →
      ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D z → b ∉ avoided D z → I a → I b)
    {x : D.Surface} (hx : x ∉ ⋃ i, range (D.lower i)) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D z → b ∉ avoided D z → I a → I b := by
  by_cases hu : x ∈ ⋃ j, range (D.upper j)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    exact hcross j x hj hx
  set O : Set D.Surface :=
    ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)))ᶜ \ ((range D.w ∪ ↑z) \ {x}) with hOdef
  have hO : IsOpen O :=
    (((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).isOpen_compl).sdiff
      ((((finite_range D.w).union z.finite_toSet).sdiff).isClosed)
  have hxO : x ∈ O := ⟨fun h => h.elim hx hu, fun h => h.2 rfl⟩
  obtain ⟨N, hN, hxN, hNO, hNc, -⟩ := exists_punctured_preconnected (hO.mem_nhds hxO)
  have hsub : N \ {x} ⊆ (avoided D z)ᶜ := by
    rintro y ⟨hyN, hyx⟩ hy
    obtain ⟨hy1, hy2⟩ := hNO hyN
    rcases hy with ((hy | hy) | hy) | hy
    exacts [hy1 (Or.inl hy), hy1 (Or.inr hy), hy2 ⟨Or.inl hy, hyx⟩, hy2 ⟨Or.inr hy, hyx⟩]
  refine ⟨N, hN.mem_nhds hxN, fun a ha b hb haA hbA hInv => ?_⟩
  refine hregion a b hInv ?_
  by_cases hxA : x ∈ avoided D z
  · exact hNc.subset_connectedComponentIn ⟨ha, fun h => haA (h ▸ hxA)⟩ hsub
      ⟨hb, fun h => hbA (h ▸ hxA)⟩
  · have hNsub : N ⊆ (avoided D z)ᶜ := fun y hy hyA =>
      (eq_or_ne y x).elim (fun h => hxA (h ▸ hyA)) fun h => hsub ⟨hy, h⟩ hyA
    exact (hNc.subset_closure sdiff_subset (fun y hy => by
      rcases eq_or_ne y x with rfl | h
      · refine mem_closure_iff_nhds.2 fun t ht => ?_
        obtain ⟨N', -, -, hN', -, w, hw⟩ :=
          exists_punctured_preconnected (inter_mem ht (hN.mem_nhds hxN))
        exact ⟨w, (hN' hw.1).1, (hN' hw.1).2, hw.2⟩
      · exact subset_closure ⟨hy, h⟩)).subset_connectedComponentIn ha hNsub hb

/-- **From the regions of the basepoints to every point.**  A property that depends on the
region only holds at every point if it holds in the regions of the basepoints and passes across
the upper circles. -/
theorem forall_of_crossing {I : D.Surface → Prop}
    (hregion : ∀ a b, I a → b ∈ connectedComponentIn (avoided D z)ᶜ a → I b)
    (hbase : ∀ m, ∀ p ∉ avoided D z,
      p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) → I p)
    (hcross : ∀ j, ∀ q ∈ range (D.upper j), q ∉ ⋃ i, range (D.lower i) →
      ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D z → b ∉ avoided D z → I a → I b)
    {p : D.Surface} (hp : p ∉ avoided D z) : I p := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hpl : p ∉ ⋃ i, range (D.lower i) := fun h => hp (Or.inl (Or.inl (Or.inl h)))
  obtain ⟨m, hm, -⟩ := D.lower_component p hpl
  set W := connectedComponentIn (⋃ i, range (D.lower i))ᶜ p
  set T := {x | ∀ᶠ a in 𝓝 x, a ∉ avoided D z → I a}
  set F := {x | ∀ᶠ a in 𝓝 x, a ∉ avoided D z → ¬ I a}
  have hTo : IsOpen T := isOpen_setOfPred_eventually_nhds
  have hFo : IsOpen F := isOpen_setOfPred_eventually_nhds
  have hcov : W ⊆ T ∪ F := by
    intro x hxW
    obtain ⟨U, hU, hUi⟩ := exists_nhds_iff_of_crossing hregion hcross
      (connectedComponentIn_subset _ _ hxW)
    by_cases h : ∃ a ∈ U, a ∉ avoided D z ∧ I a
    · obtain ⟨a, ha, haA, hInv⟩ := h
      exact Or.inl (mem_of_superset hU fun b hb hbA => hUi a ha b hb haA hbA hInv)
    · exact Or.inr (mem_of_superset hU fun b hb hbA hInv => h ⟨b, hb, hbA, hInv⟩)
  have hwT : D.w m ∈ T := by
    have hw : D.w m ∈ (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ := fun h => by
      obtain ⟨j, hj | hj⟩ := mem_iUnion.1 h
      exacts [(D.w_notMem m) (Or.inl (mem_iUnion.2 ⟨j, hj⟩)),
        (D.w_notMem m) (Or.inr (mem_iUnion.2 ⟨j, hj⟩))]
    have hR : IsOpen (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ :=
      (isClosed_iUnion_of_finite fun j =>
        (D.isClosed_circles j).1.union (D.isClosed_circles j).2).isOpen_compl
    exact mem_of_superset (hR.connectedComponentIn.mem_nhds (mem_connectedComponentIn hw))
      fun a ha haA => hbase m a haA ha
  have hWT : W ⊆ T :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hTo hFo
      (Set.disjoint_left.2 fun x hxT hxF => ?_) hcov ⟨D.w m, hm, hwT⟩
  · exact (hWT (mem_connectedComponentIn hpl)).self_of_nhds hp
  · obtain ⟨U, hUs, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (Filter.Eventually.and hxT hxF)
    obtain ⟨a, haA, haU⟩ := dense_compl_avoided.exists_mem_open hUo ⟨x, hxU⟩
    exact (hUs haU).2 haA ((hUs haU).1 haA)

/-- **Invariance at every point.**  Invariance under stabilisation holds at every point if it
holds in the regions of the basepoints and passes across the upper circles. -/
theorem isInvariantAt_of_crossing (hdiffeo : HasDiffeomorphismInvariance)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    (hbase : ∀ m, ∀ p ∉ avoided D z,
      p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) →
        IsInvariantAt D z p)
    (hcross : ∀ j, ∀ q ∈ range (D.upper j), q ∉ ⋃ i, range (D.lower i) →
      ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D z → b ∉ avoided D z →
        IsInvariantAt D z a → IsInvariantAt D z b)
    {p : D.Surface} (hp : p ∉ avoided D z) : IsInvariantAt D z p :=
  forall_of_crossing (fun _ _ ha hb => isInvariantAt_of_mem hdiffeo hz hD ha hb) hbase hcross hp

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
