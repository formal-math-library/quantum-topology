/-
Circle codes of analytic diagrams of the torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.AxisCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.AxisChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.StructureEquation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Transfer

/-!
# Circle codes of analytic diagrams

The curves of an analytic diagram are straight in charts away from the crossings and both
complements are connected.  So a nice code of it that is also the code of a bordered diagram is a
circle code, and its structure matrix squares to zero.

## Main statements

* `FloerTheory.BorderedUniqueness.isCircleCode_of_analytic`: the code is a circle code.
* `FloerTheory.BorderedUniqueness.exists_typeD_of_analytic`: it has a type D structure.
-/

open scoped Topology Manifold ContDiff
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.AnalyticDiagramTest

noncomputable section

namespace FloerTheory.BorderedUniqueness

open CodeSquare

variable (H : AnalyticBorderedDiagram torusCircle) {γ : Fin 2 → Circle → H.Surface}
  (hγ : IsLoopPair H γ) {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)

include hγ h in
/-- The puncture is the extra crossing and lies on no upper circle. -/
theorem puncture_notMem_betaSet : H.puncture ∈ range pt ∧ H.puncture ∉ H.betaSet := by
  obtain ⟨-, h0, hB, -⟩ := h.1
  rw [(hγ 0).2.2.1] at h0
  rw [h0, iUnion_range_upperCircles] at hB
  exact ⟨⟨p₀, h0⟩, hB⟩

include hγ h in
/-- An analytic diagram is straight off the crossings of its code. -/
theorem exists_chart_of_notMem_range (x : H.Surface) (hx : x ∈ H.alphaSet ∪ H.betaSet)
    (hxp : x ∉ range pt) : ∃ e : OpenPartialHomeomorph H.Surface ℂ, x ∈ e.source ∧
      e.target = Metric.ball 0 1 ∧
        ∀ y ∈ e.source, y ∈ H.alphaSet ∪ H.betaSet ↔ (e y).im = 0 := by
  have hpar : ∀ y, y ∈ H.alphaSet → y ∈ H.betaSet → y ∈ range pt := fun y hA hB => by
    refine (h.1.2.2.2 y).2 (Or.inr ⟨?_, ?_⟩)
    · show y ∈ (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)
      rwa [hγ.union_eq H]
    · show y ∈ ⋃ j, range (upperCircles H j)
      rwa [iUnion_range_upperCircles]
  have hne : x ≠ H.puncture := fun e => hxp (e ▸ (puncture_notMem_betaSet H hγ h).1)
  obtain ⟨hbeta, halpha, hbb, haa⟩ := H.circle_spec
  obtain ⟨harc, hcc⟩ := H.arc_spec
  have hCb : ∀ j, IsClosed (range (H.beta j)) := fun j =>
    (isCompact_range (hbeta j).1.isEmbedding.continuous).isClosed
  have hCa : ∀ i, IsClosed (range (H.alpha i)) := fun i =>
    (isCompact_range (halpha i).1.isEmbedding.continuous).isClosed
  have hCc : ∀ i, IsClosed (range (H.arc i)) := fun i =>
    (isCompact_range (harc i).1.continuous).isClosed
  have hB : IsClosed H.betaSet := isClosed_iUnion_of_finite hCb
  have hA₁ : IsClosed (⋃ i, range (H.arc i)) := isClosed_iUnion_of_finite hCc
  have hA₀ : IsClosed (⋃ i, range (H.alpha i)) := isClosed_iUnion_of_finite hCa
  have hrest : ∀ {ι : Type} [Finite ι] (F : ι → Set H.Surface), (∀ i, IsClosed (F i)) → ∀ i₀ : ι,
      IsClosed (⋃ i ∈ ({i₀}ᶜ : Set ι), F i) ∧
        (⋃ i, F i) = F i₀ ∪ ⋃ i ∈ ({i₀}ᶜ : Set ι), F i := fun F hF i₀ =>
    ⟨(Set.toFinite _).isClosed_biUnion fun i _ => hF i, by
      rw [← biUnion_univ, ← union_compl_self {i₀}, biUnion_union, biUnion_singleton]⟩
  rcases hx with ((hxq | hxa) | hxc) | hxb
  · exact absurd hxq hne
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxa
    obtain ⟨hcl, hsplit⟩ := hrest (fun i => range (H.alpha i)) hCa i
    have hT : H.alpha i u ∉ ({H.puncture} ∪ ⋃ s, range (H.arc s)) ∪ H.betaSet ∪
        ⋃ k ∈ ({i}ᶜ : Set (Fin H.alphaCount)), range (H.alpha k) := by
      rintro (((hq | hq) | hq) | hq)
      · exact hne hq
      · obtain ⟨s, hs⟩ := mem_iUnion.1 hq
        exact disjoint_left.1 ((harc s).2.2.2 i) hs (mem_range_self u)
      · exact hxp (hpar _ (Or.inl (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩))) hq)
      · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
        exact disjoint_left.1 (haa hk) hq (mem_range_self u)
    obtain ⟨e, he, ht, haxis⟩ := exists_axisChart (halpha i).1.isEmbedding isOpen_univ (mem_univ u)
      (fun v _ => (halpha i).1.contMDiff v) (velocity_ne_zero (halpha i).1 u)
      (((isClosed_singleton.union hA₁).union hB).union hcl) hT
    refine ⟨e, he, ht, fun y hy => Iff.trans ?_ (haxis y hy)⟩
    simp only [AnalyticBorderedDiagram.alphaSet, hsplit, mem_union]
    tauto
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxc
    obtain ⟨hcl, hsplit⟩ := hrest (fun i => range (H.arc i)) hCc i
    have hu : u ≠ 1 := fun e => hne (e ▸ (harc i).2.1)
    have hT : H.arc i u ∉ ({H.puncture} ∪ ⋃ k, range (H.alpha k)) ∪ H.betaSet ∪
        ⋃ k ∈ ({i}ᶜ : Set (Fin (2 * 1))), range (H.arc k) := by
      rintro (((hq | hq) | hq) | hq)
      · exact hne hq
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
        exact disjoint_left.1 ((harc i).2.2.2 k) (mem_range_self u) hk
      · exact hxp (hpar _ (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)) hq)
      · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
        exact hne ((hcc k i hk).subset ⟨hq, mem_range_self u⟩)
    obtain ⟨e, he, ht, haxis⟩ := exists_axisChart (harc i).1
      (isOpen_compl_singleton (x := (1 : Circle)))
      hu (fun v hv => ((harc i).2.2.1 v hv).1) ((harc i).2.2.1 u hu).2
      (((isClosed_singleton.union hA₀).union hB).union hcl) hT
    refine ⟨e, he, ht, fun y hy => Iff.trans ?_ (haxis y hy)⟩
    simp only [AnalyticBorderedDiagram.alphaSet, hsplit, mem_union]
    tauto
  · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hxb
    obtain ⟨hcl, hsplit⟩ := hrest (fun j => range (H.beta j)) hCb j
    have hT : H.beta j u ∉
        H.alphaSet ∪ ⋃ k ∈ ({j}ᶜ : Set (Fin (1 + H.alphaCount))), range (H.beta k) := by
      rintro (hq | hq)
      · exact hxp (hpar _ hq (mem_iUnion.2 ⟨j, u, rfl⟩))
      · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
        exact disjoint_left.1 (hbb hk) hq (mem_range_self u)
    obtain ⟨e, he, ht, haxis⟩ := exists_axisChart (hbeta j).1.isEmbedding isOpen_univ (mem_univ u)
      (fun v _ => (hbeta j).1.contMDiff v) (velocity_ne_zero (hbeta j).1 u)
      (T := H.alphaSet ∪ ⋃ k ∈ ({j}ᶜ : Set (Fin (1 + H.alphaCount))), range (H.beta k))
      (((isClosed_singleton.union hA₀).union hA₁).union hcl) hT
    refine ⟨e, he, ht, fun y hy => Iff.trans ?_ (haxis y hy)⟩
    simp only [AnalyticBorderedDiagram.betaSet, hsplit, mem_union]
    tauto

include hγ h in
/-- The complement of the upper circles is connected also with the puncture. -/
theorem isPreconnected_compl_betaSet : IsPreconnected ((univ : Set H.Surface) \ H.betaSet) := by
  have hB : IsClosed H.betaSet := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
  have hq := (puncture_notMem_betaSet H hγ h).2
  obtain ⟨hs, he, ht, -⟩ := H.endChart_spec
  refine H.connected.2.isPreconnected.subset_closure
    (fun y hy => ⟨trivial, fun hb => hy (Or.inr hb)⟩) fun y hy => ?_
  by_cases hyp : y = H.puncture
  swap
  · exact subset_closure fun hb => hb.elim hyp hy.2
  subst hyp
  have hsmall : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 (H.endChart H.puncture)) :=
    (Complex.continuous_ofReal.tendsto' 0 _ (by simp [he])).mono_left nhdsWithin_le_nhds
  have hlim := (H.endChart.continuousAt_symm (H.endChart.map_source hs)).tendsto.comp hsmall
  rw [H.endChart.left_inv hs] at hlim
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hsmall.eventually (H.endChart.open_target.mem_nhds (H.endChart.map_source hs)),
    hlim.eventually (hB.isOpen_compl.eventually_mem hq), self_mem_nhdsWithin] with r hr hrB hr0
  rintro (e | e)
  · have := congrArg H.endChart (show H.endChart.symm (r : ℂ) = H.puncture from e)
    rw [H.endChart.right_inv hr, he] at this
    exact (show (0 : ℝ) < r from hr0).ne' (by exact_mod_cast this)
  · exact hrB e

variable {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
  {a : Fin H.alphaCount → Circle → M} {b : Fin (H.alphaCount + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {e₀ : OpenPartialHomeomorph S ℂ} {z₀ : M}

include hγ h in
/-- **A nice code of an analytic diagram of a bordered manifold is a circle code.** -/
theorem isCircleCode_of_analytic (hd : IsBorderedDiagram S a b l e₀ z₀)
    (hM : IsBorderedCode S a b l p₀ edge low up P) (hs : HasSmallFaces p₀ edge P)
    (hdisc : ∀ y ∈ univ \ (H.alphaSet ∪ H.betaSet),
      w ∉ region univ (H.alphaSet ∪ H.betaSet) y →
        Nonempty (region univ (H.alphaSet ∪ H.betaSet) y ≃ₜ Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y)
    (hface : ∀ y (d d' : Fin m × ZMod 4),
      Nonempty (region univ (H.alphaSet ∪ H.betaSet) y ≃ₜ Metric.ball (0 : ℂ) 1) →
        cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
          cornerSet (c d'.1) d'.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
            d' ∈ faceOf edge d) :
    IsCircleCode p₀ edge low up P := by
  obtain ⟨ptM, cM, wM, hM⟩ := hM
  have eA : alphaCurves H.alpha γ = H.alphaSet := hγ.union_eq H
  have eB : betaCurves (upperCircles H) = H.betaSet := iUnion_range_upperCircles H
  have hclA : IsClosed H.alphaSet :=
    ((isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed)).union
        (isClosed_iUnion_of_finite fun i =>
          (isCompact_range (H.arc_spec.1 i).1.continuous).isClosed))
  have hclB : IsClosed H.betaSet := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have hI : IsCellular univ H.alpha (upperCircles H) γ edge P pt c w := by
    refine
      { isCompact := isCompact_univ
        locallyConnected :=
          (Homeomorph.Set.univ H.Surface).isOpenEmbedding.locallyConnectedSpace
        isClosed_alpha := eA ▸ hclA
        isClosed_beta := eB ▸ hclB
        flat := fun x hx hxp => ?_
        disc := fun y hy hwy => ?_
        face := fun d d' hdP y hd hd' => ?_ }
    · rw [eA, eB] at hx ⊢
      obtain ⟨e, he, ht, haxis⟩ := exists_chart_of_notMem_range H hγ h x hx hxp
      refine ⟨(Homeomorph.Set.univ H.Surface).transOpenPartialHomeomorph e, ?_, ?_, fun y hy => ?_⟩
      · simpa using he
      · simpa using ht
      · exact haxis y (by simpa using hy)
    · have e : alphaCurves H.alpha γ ∪ betaCurves (upperCircles H) = H.alphaSet ∪ H.betaSet := by
        rw [eA, eB]
      exact e.symm ▸ hdisc y (e ▸ hy) (e ▸ hwy)
    · rw [eA, eB] at hd hd'
      obtain ⟨u, -, hu⟩ := mem_closure_cornerSet h d
      obtain ⟨z, hz⟩ : (Subtype.val ⁻¹' cornerSet (c d.1) d.2).Nonempty :=
        closure_nonempty_iff.1 ⟨_, hu⟩
      have hy := connectedComponentIn_nonempty_iff.1 ⟨_, hd hz⟩
      refine hface y d d' (hdisc y hy fun hw => hdP ?_).1 hd hd'
      refine (h.2.2.2.2.2.2.2 d).2 ?_
      show cornerSet (c d.1) d.2 ⊆
        region univ (alphaCurves H.alpha γ ∪ betaCurves (upperCircles H)) w
      rw [eA, eB]
      exact hd.trans (connectedComponentIn_eq hw).subset
  refine isCircleCode_of_isBorderedCodeAt hd hM hs h hI ?_ ?_
  · rw [eA, ← compl_eq_univ_sdiff]
    exact H.connected.1.isPreconnected
  · rw [eB]
    exact isPreconnected_compl_betaSet H hγ h

include hγ h in
/-- **A nice code of an analytic diagram of a bordered manifold has a type D structure.** -/
theorem exists_typeD_of_analytic (hd : IsBorderedDiagram S a b l e₀ z₀)
    (hM : IsBorderedCode S a b l p₀ edge low up P) (hs : HasSmallFaces p₀ edge P)
    (hdisc : ∀ y ∈ univ \ (H.alphaSet ∪ H.betaSet),
      w ∉ region univ (H.alphaSet ∪ H.betaSet) y →
        Nonempty (region univ (H.alphaSet ∪ H.betaSet) y ≃ₜ Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y)
    (hface : ∀ y (d d' : Fin m × ZMod 4),
      Nonempty (region univ (H.alphaSet ∪ H.betaSet) y ≃ₜ Metric.ball (0 : ℂ) 1) →
        cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
          cornerSet (c d'.1) d'.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
            d' ∈ faceOf edge d) :
    ∃ N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x},
      (∀ x, N.idem x = generatorIdem low x.1) ∧ N.δ = typeDMatrix p₀ edge low up P :=
  exists_typeD_of_isCircleCode (isCircleCode_of_analytic H hγ h hd hM hs hdisc hface)

end FloerTheory.BorderedUniqueness

end
