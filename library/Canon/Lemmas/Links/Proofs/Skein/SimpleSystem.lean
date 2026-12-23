import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Lemmas.Links.Proofs.Skein.ParallelArc
import Canon.Lemmas.Skein.MullerBasisProof.Corners.PlusSystem
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.ArcMove
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Lemmas.Surface.SmoothCurveTopology

/-!
# Simple diagrams of curves and arcs

A system of disjoint simple curves and arcs on a surface is a simple diagram when no curve bounds a
disc and no arc cuts off a half-disc.  When no boundary component is compact, this is the same as
asking that no curve bounds a disc and no arc moves to the boundary, with fixed ends, without
meeting the others.

## Main results

* `isSimpleDiagram_iff`: the simple diagrams among the systems of curves and arcs.
* `IsProperArc.isTrivialArc`: an arc that moves to the boundary cuts off a half-disc.
* `exists_isTrivialArc`: a half-disc gives an arc that moves to the boundary, or a disc.
-/

open Set Function Topology
open Canon.Skein (endTime endTime_mem)
open Skein Skein.HalfPlaneBoundary Skein.MullerSmoothing
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published.Links.MullerDiagram

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {n m : ℕ} {c : Fin n → ℝ → M} {γ : Fin m → ℝ → M}

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- A homotopy with fixed ends keeps the ends. -/
theorem apply_endTime_of_homotopicRelEnds {g k : ℝ → M} (h : HomotopicRelEnds g k) (b : Bool) :
    k (endTime b) = g (endTime b) := by
  obtain ⟨H, -, -, h₁, hs⟩ := h
  rw [← h₁ _ (endTime_mem b)]
  cases b
  exacts [(hs 1).1, (hs 1).2]

/-- A proper arc is parallel to the paths homotopic to it with fixed ends. -/
theorem IsProperArc.areParallel_of_homotopicRelEnds {g k : ℝ → M} (hg : IsProperArc g)
    (h : HomotopicRelEnds g k) : AreParallel g k := by
  obtain ⟨H, hH, h₀, h₁, hs⟩ := h
  refine ⟨false, H, hH.mono (prod_mono_left (subset_univ _)), h₀, h₁, fun b s _ => ?_⟩
  have e : H (s, endTime b) = g (endTime b) := by
    cases b
    exacts [(hs s).1, (hs s).2]
  rw [e]
  exact (hg.mem_boundary_iff _ (endTime_mem b)).2 (by cases b <;> simp [endTime])

/-- The arcs of a system of curves and arcs are proper arcs. -/
theorem isProperArc_of_isLoopArcSystem (h : IsLoopArcSystem c γ) (j : Fin m) :
    IsProperArc (γ j) :=
  ⟨(h.contMDiffOn j).continuousOn, fun t ht t' ht' e => (h.eq_imp j j t ht t' ht' e).2,
    h.mem_boundary_iff j⟩

/-- The components of the union of a system of curves and arcs are its curves and arcs. -/
theorem connectedComponentIn_of_isLoopArcSystem [T2Space M] (h : IsLoopArcSystem c γ) :
    (∀ i, ∀ x ∈ range (c i),
      connectedComponentIn ((⋃ i, range (c i)) ∪ ⋃ j, γ j '' Icc 0 1) x = range (c i)) ∧
    ∀ j, ∀ x ∈ γ j '' Icc 0 1,
      connectedComponentIn ((⋃ i, range (c i)) ∪ ⋃ j, γ j '' Icc 0 1) x = γ j '' Icc 0 1 := by
  set K : Fin n ⊕ Fin m → Set M := Sum.elim (fun i => range (c i)) fun k => γ k '' Icc 0 1
  have hC : (⋃ i, range (c i)) ∪ ⋃ j, γ j '' Icc 0 1 = ⋃ q, K q := by
    rw [iUnion_sum]
    rfl
  have hs := h.isCurveSystem
  have hconn : ∀ q, IsPreconnected (K q) := by
    rintro (i | k)
    · exact isPreconnected_range (hs.contMDiff i).continuous
    · exact isPreconnected_Icc.image _ (h.contMDiffOn k).continuousOn
  have hcl : ∀ q, IsClosed (K q) := by
    rintro (i | k)
    · exact (Function.Periodic.compact_of_continuous (hs.periodic i) one_ne_zero
        (hs.contMDiff i).continuous).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (h.contMDiffOn k).continuousOn).isClosed
  have hdis : Pairwise (Disjoint on K) := by
    rintro (i | k) (i' | k') hne <;> refine disjoint_left.2 ?_
    · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hne (congrArg _ (hs.eq_imp i i' s t ht.symm).1)
    · rintro _ ⟨s, rfl⟩ ⟨t, ht, he⟩
      exact h.ne_curve k' i s t ht he
    · rintro _ ⟨t, ht, rfl⟩ ⟨s, he⟩
      exact h.ne_curve k i' s t ht he.symm
    · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      exact hne (congrArg _ (h.eq_imp k k' s hs t ht he.symm).1)
  rw [hC]
  exact ⟨fun i x hx => connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn
      (k := .inl i) hx,
    fun j x hx => connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn (k := .inr j) hx⟩

/-- **Simple diagrams.**  The union of a system of curves and arcs is a simple diagram exactly when
no curve bounds a disc and no arc cuts off a half-disc. -/
theorem isSimpleDiagram_iff [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] (h : IsLoopArcSystem c γ) :
    IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ j, γ j '' Icc 0 1) ↔
      (∀ i, ¬ Surface.BoundsDisk (range (c i))) ∧
        ∀ j, ¬ IsTrivialArc (𝓡∂ 2) (γ j '' Icc 0 1) := by
  obtain ⟨hcc, hcγ⟩ := connectedComponentIn_of_isLoopArcSystem h
  have hs := h.isCurveSystem
  have hint : ∀ i, Disjoint (range (c i)) ((𝓡∂ 2).boundary M) := fun i =>
    disjoint_left.2 fun z ⟨x, hx⟩ hz =>
      ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (hs.isInteriorPoint i x) (hx ▸ hz)
  have hrange : ∀ k, range (fun x : I => γ k x) = γ k '' Icc 0 1 := fun k => by
    rw [← image_univ, ← Subtype.coe_image_univ (Icc (0 : ℝ) 1), image_image]
  constructor
  · rintro ⟨⟨n', m', c', γ', hc', hγ', hcd, hγd, hcγd, hD, -⟩, hnt⟩
    refine ⟨fun i hi => ?_, fun j hj => hnt (γ j 0) ?_⟩
    · set K : Fin n' ⊕ Fin m' → Set M := Sum.elim c' fun k => range (γ' k)
      have hC : (⋃ i, c' i) ∪ ⋃ k, range (γ' k) = ⋃ q, K q := by
        rw [iUnion_sum]
        rfl
      have hcpt : ∀ i, IsCompact (c' i) ∧ IsPreconnected (c' i) := fun i => by
        obtain ⟨g, hg, hgr⟩ := (hc' i).1
        exact hgr ▸ ⟨isCompact_range hg.continuous, isPreconnected_range hg.continuous⟩
      have hcl : ∀ q, IsClosed (K q) := by
        rintro (i | k)
        exacts [(hcpt i).1.isClosed, (isCompact_range (hγ' k).1.continuous).isClosed]
      have hconn : ∀ q, IsPreconnected (K q) := by
        rintro (i | k)
        exacts [(hcpt i).2, isPreconnected_range (hγ' k).1.continuous]
      have hdis : Pairwise (Disjoint on K) := by
        rintro (i | k) (i' | k') hne
        exacts [hcd fun e => hne (congrArg _ e), hcγd i k', (hcγd i' k).symm,
          hγd fun e => hne (congrArg _ e)]
      have hmem : c i 0 ∈ ⋃ q, K q := by
        rw [← hC, ← hD]
        exact .inl (mem_iUnion.2 ⟨i, mem_range_self 0⟩)
      obtain ⟨q, hq⟩ := mem_iUnion.1 hmem
      have e := hcc i _ (mem_range_self 0)
      rw [hD, hC, connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hq] at e
      rcases q with i' | k'
      · have e' : c' i' = range (c i) := e
        exact (hc' i').2.1 (e' ▸ hi)
      · exact disjoint_left.1 (hint i) (e.subset (mem_range_self 0))
          (((hγ' k').2 0).2 (.inl rfl))
    · rw [hcγ j _ ⟨0, by simp, rfl⟩]
      exact hj
  · rintro ⟨hnc, hnt⟩
    refine ⟨⟨n, m, fun i => range (c i), fun k x => γ k x, fun i =>
        ⟨(hs.isSmoothSimpleClosedCurve i).isSimpleClosedCurve, hnc i, hint i⟩,
      fun k => ⟨?_, fun x => ?_⟩, fun i i' hii => ?_, fun k k' hkk => ?_, fun i k => ?_, ?_, ?_⟩,
      fun z => ?_⟩
    · exact ((h.contMDiffOn k).continuousOn.domRestrict.isClosedEmbedding fun x y e' =>
        Subtype.ext (h.eq_imp k k x x.2 y y.2 e').2).isEmbedding
    · rw [h.mem_boundary_iff k x x.2, Subtype.ext_iff, Subtype.ext_iff]
      rfl
    · exact disjoint_left.2 fun z ⟨x, hx⟩ ⟨x', hx'⟩ =>
        hii (hs.eq_imp i i' x x' (hx.trans hx'.symm)).1
    · exact disjoint_left.2 fun z ⟨x, hx⟩ ⟨x', hx'⟩ =>
        hkk (h.eq_imp k k' x x.2 x' x'.2 (hx.trans hx'.symm)).1
    · exact disjoint_left.2 fun z ⟨x, hx⟩ ⟨x', hx'⟩ =>
        h.ne_curve k i x x' x'.2 (hx'.trans hx.symm)
    · simp only [hrange]
    · ext z
      constructor
      · rintro ⟨hz | hz, hzb⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
          exact absurd hzb (disjoint_left.1 (hint i) hi)
        · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
          rcases (h.mem_boundary_iff k x hx).1 hzb with rfl | rfl
          · exact ⟨k, .inl rfl⟩
          · exact ⟨k, .inr rfl⟩
      · rintro ⟨k, hk | hk⟩ <;> rw [← hk]
        · exact ⟨.inr (mem_iUnion.2 ⟨k, 0, by simp, rfl⟩),
            (h.mem_boundary_iff k 0 (by simp)).2 (.inl rfl)⟩
        · exact ⟨.inr (mem_iUnion.2 ⟨k, 1, by simp, rfl⟩),
            (h.mem_boundary_iff k 1 (by simp)).2 (.inr rfl)⟩
    · intro htriv
      by_cases hz : z ∈ (⋃ i, range (c i)) ∪ ⋃ j, γ j '' Icc 0 1
      · obtain hz | hz := hz
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
          rw [hcc i z hi] at htriv
          obtain ⟨ψ, -, -, hb, hψ⟩ := htriv
          exact disjoint_left.1 (hint i) (hψ.subset (mem_image_of_mem ψ (x := bpt 1) (by
            show 4 * (bpt 1).1 0 = 1 - (bpt 1).1 1 ^ 2
            simp [bpt_val_zero, bpt_val_one]))) ((hb _).2 (bpt_val_zero 1))
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
          rw [hcγ k z hk] at htriv
          exact hnt k htriv
      · rw [connectedComponentIn_eq_empty hz] at htriv
        obtain ⟨ψ, -, -, -, hψ⟩ := htriv
        exact notMem_empty _ (hψ.subset (mem_image_of_mem ψ (x := bpt 1) (by
          show 4 * (bpt 1).1 0 = 1 - (bpt 1).1 1 ^ 2
          simp [bpt_val_zero, bpt_val_one])))

end

section Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SecondCountableTopology F] {T : Canon.Skein.Tangle F}

/-- A proper arc that moves into the boundary with fixed ends cuts off a half-disc, when no boundary
component is compact. -/
theorem IsProperArc.isTrivialArc (o : Manifold.Orientation (𝓡∂ 2) F)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary F, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    {g k : ℝ → F} (hg : IsProperArc g) (h : HomotopicRelEnds g k)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ (𝓡∂ 2).boundary F) :
    IsTrivialArc (𝓡∂ 2) (g '' Icc 0 1) := by
  obtain ⟨H, hH, h₀, h₁, hs⟩ := h
  have hx : g 0 ∈ (𝓡∂ 2).boundary F := (hg.mem_boundary_iff 0 (by simp)).2 (.inl rfl)
  obtain ⟨β, hβ, hβb, hβr⟩ := Export.exists_boundaryLine o hx (hnc _ hx)
  have hHI : Continuous fun p : I × I => H ((p.1 : ℝ), (p.2 : ℝ)) :=
    hH.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
  let γ : Path (g 0) (g 1) :=
    ⟨⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hg.continuousOn⟩, by simp, by simp⟩
  let ρ : Path (g 0) (g 1) :=
    ⟨⟨fun t => H (1, (t : ℝ)), hHI.comp (Continuous.prodMk_right (1 : I))⟩,
      by simpa using (hs 1).1, by simpa using (hs 1).2⟩
  have hr : range γ = g '' Icc 0 1 := by
    ext y
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
  rw [← hr]
  refine isTrivialArc_of_homotopic_boundary (γ := γ) (ρ := ρ)
    (fun s t e => Subtype.ext (hg.injOn s.2 t.2 e))
    (fun t => (hg.mem_boundary_iff t t.2).trans (by simp)) hβ hβb ?_ ?_
  · rw [hβr]
    exact (isPreconnected_range ρ.continuous).subset_connectedComponentIn ⟨0, ρ.source⟩
      (range_subset_iff.2 fun t => by
        show H (1, (t : ℝ)) ∈ (𝓡∂ 2).boundary F
        exact h₁ t t.2 ▸ hk t t.2)
  · refine ⟨⟨⟨⟨fun p => H ((p.1 : ℝ), (p.2 : ℝ)), hHI⟩, fun t => h₀ t t.2, fun t => rfl⟩,
      fun s t ht => ?_⟩⟩
    rcases ht with rfl | rfl
    exacts [(hs s).1.trans γ.source.symm, (hs s).2.trans γ.target.symm]

omit [T2Space F] [SecondCountableTopology F] in
/-- A trivial arc of a diagram moves into the boundary with fixed ends. -/
theorem exists_homotopicRelEnds {j : Fin T.numArcs} (h : T.IsTrivialArc j) :
    ∃ k, HomotopicRelEnds (Export.arcShadow T j) k ∧
      ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ (𝓡∂ 2).boundary F := by
  obtain ⟨H, hH, h₀, h₁, hs, -⟩ := h
  exact ⟨fun t => H (1, t), ⟨fun p => H (projIcc 0 1 zero_le_one p.1, p.2),
    hH.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨Subtype.coe_prop _, hp.2⟩,
    fun t ht => by simpa [Export.arcShadow] using h₀ t ht, fun t _ => by simp,
    fun u => hs _ (Subtype.coe_prop _)⟩, h₁⟩

/-- When some arc of a diagram cuts off a half-disc, an arc of the diagram moves to the boundary
without meeting the others, or a closed curve bounds a disc. -/
theorem exists_isTrivialArc (hT : T.IsEmbeddedDiagram) {j : Fin T.numArcs}
    (h : IsTrivialArc (𝓡∂ 2) (Export.arcShadow T j '' Icc 0 1)) :
    (∃ i, T.IsTrivialArc i) ∨ ∃ i, T.IsTrivialLoop i := by
  have hS := Export.isLoopArcSystem_shadow hT
  have hP := isProperArc_of_isLoopArcSystem hS
  have hr : ∀ k, range (fun t : I => Export.arcShadow T k t) = Export.arcShadow T k '' Icc 0 1 :=
    fun k => by
      ext y
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
  obtain ⟨ψ, hψ, hψj⟩ := isTrivialArc_iff.1 h
  obtain ⟨i, φ, hφ, hφi, hφd⟩ := IsHalfDisc.exists_innermost
    (g := fun k (t : I) => Export.arcShadow T k t)
    (fun k => continuousOn_iff_continuous_domRestrict.1 (hP k).continuousOn)
    (fun k s t e => Subtype.ext ((hP k).injOn s.2 t.2 e))
    (fun k t => ((hP k).mem_boundary_iff t t.2).trans (by simp))
    (fun k l hkl => disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
      hkl (hS.eq_imp k l s s.2 t t.2 (hs.trans ht.symm)).1) hψ (hψj.trans (hr j).symm)
  by_cases hl : ∃ l, range (Export.loopShadow T l) ⊆ φ '' underCurve
  · obtain ⟨l, hl⟩ := hl
    exact .inr ⟨l, hφ.boundsDisk
      (hS.isCurveSystem.isSmoothSimpleClosedCurve l).isSimpleClosedCurve hl⟩
  push Not at hl
  obtain ⟨G, hG, hG0, hG1, hGb, hGm⟩ := hφ.exists_homotopy (hP i).continuousOn
    fun t ht => hφi.symm.subset ⟨⟨t, ht⟩, rfl⟩
  have hend : ∀ b : Bool, Export.arcShadow T i (Canon.Skein.endTime b) ∈ (𝓡∂ 2).boundary F :=
    fun b => ((hP i).mem_boundary_iff _ (Canon.Skein.endTime_mem b)).2
      (by cases b <;> simp [Canon.Skein.endTime])
  refine .inl ⟨i, G, hG, hG0, hG1, fun s hs => ⟨hGb s hs 0 (by simp) (hend false),
    hGb s hs 1 (by simp) (hend true)⟩, fun q hq => ⟨fun l u e => ?_, fun k hk u hu e => ?_⟩⟩
  · have e' : G q = Export.loopShadow T l u := e
    refine disjoint_left.1 ((hφ.subset_or_disjoint (isPreconnected_range
      (hS.isCurveSystem.contMDiff l).continuous) ?_).resolve_left (hl l)) ⟨u, rfl⟩
        (e' ▸ hGm hq)
    rw [hφi]
    exact disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => hS.ne_curve i l s t t.2 (ht.trans hs.symm)
  · have e' : G q = Export.arcShadow T k u := e
    have hm : Export.arcShadow T k u ∈ φ '' closedUnderCurve := e' ▸ hGm hq
    exact disjoint_left.1 (hφd k hk) ⟨⟨u, hu⟩, rfl⟩ hm

end Tangle

end Published.Links.MullerDiagram

end
