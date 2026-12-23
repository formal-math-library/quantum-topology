/-
Nice bordered diagrams are admissible.
-/
import Canon.Lemmas.BorderedFloer.BaseRegion
import Canon.Lemmas.FurtherTheory.BorderedFloer.DiagramCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.ModelCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.NiceJumps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.AnalyticSurface

/-!
# Nice bordered diagrams are admissible

In a bordered diagram the corners of a region that is a disc form one face of every code.  So a
nice diagram is cut into small faces, and a periodic domain that avoids the region of the base point
and has no negative multiplicity is zero.

## Main results

* `FurtherTheory.BorderedCode.mem_faceOf_iff_cornerSet_subset`: the faces are the regions.
* `FurtherTheory.BorderedCode.eq_zero_of_isNiceBorderedDiagram`: **nice diagrams are admissible**.
-/

open Set Topology Metric HeegaardFloer BorderedFloer
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Stabilised
open BorderedFloer.CodeGluing (cornerSet_subset_diff)

noncomputable section

namespace FurtherTheory.BorderedCode

variable {M : Type*} [TopologicalSpace M] {S : Set M} {g m : ℕ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {e₀ : OpenPartialHomeomorph S ℂ} {z₀ : M} (hd : IsBorderedDiagram S a b l e₀ z₀)

section Code

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
  (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w)

include hd h

/-- The curves are straight in charts off the crossings, and the corners in a region that is a
disc form one face. -/
theorem exists_chart_and_mem_faceOf :
    (∀ x : ↥S, (x : M) ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) →
      (x : M) ∉ range pt → ∃ e : OpenPartialHomeomorph ↥S ℂ, x ∈ e.source ∧
        e.target = ball 0 1 ∧ ∀ y ∈ e.source,
          (y : M) ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) ↔ (e y).im = 0) ∧
    ∀ y, Nonempty (↥(region S
      (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y) ≃ₜ ball (0 : ℂ) 1) →
      ∀ d d' : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S
        (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y →
        cornerSet (c d'.1) d'.2 ⊆ region S
          (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y → d' ∈ faceOf edge d := by
  obtain ⟨H, hg, Φ, ρ, hM⟩ := exists_analyticDiagram hd.nonempty_homeomorph
    hd.lower_isEmbedding.1 hd.upper_isEmbedding hd.lower_isEmbedding.2 hd.upper.2
    hd.lower_disjoint.1 hd.lower_disjoint.2.1 hd.lower_disjoint.2.2 hd.isConnected_lower
    hd.isConnected_upper h
  subst hg
  have hlS : ∀ s v, l s v ∈ S := fun s v => (hd.lower_isEmbedding.2 s).2 ⟨v, rfl⟩
  have hγ := hM.isLoopPair (fun s => (hd.lower_isEmbedding.2 s).1) hd.lower_disjoint.2.2.2 hlS h
  obtain ⟨pt', w', hpt, -, h'⟩ := isBorderedCodeAt_pullback (a' := H.alpha)
    (b' := upperCircles H) (l' := pulledLoop Φ l hlS) Φ hM.mem_alpha hM.mem_beta
    (coe_pulledLoop Φ hlS) (curves_subset hd) h
  set T : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
  have hT : H.alphaSet ∪ H.betaSet = {x | (Φ x : M) ∈ T} := by
    rw [← curves_eq_of_isLoopPair hγ,
      lowerSet_pullback (a' := H.alpha) Φ hM.mem_alpha (coe_pulledLoop Φ hlS),
      upperSet_pullback (b' := upperCircles H) Φ hM.mem_beta]
    rfl
  refine ⟨fun x hx hxp => ?_, fun y ⟨θ⟩ d d' hdy hd' => ?_⟩
  · obtain ⟨e, he, ht, haxis⟩ := exists_chart_of_notMem_range H hγ h' (Φ.symm x)
      (hT.ge (by simpa using hx)) fun ⟨p, hp⟩ => hxp ⟨p, by rw [← hpt, hp]; simp⟩
    refine ⟨Φ.symm.transOpenPartialHomeomorph e, by simpa using he, by simpa using ht,
      fun y hy => ?_⟩
    refine Iff.trans ?_ (haxis (Φ.symm y) (by simpa using hy))
    rw [hT]
    simp
  have hyS : y ∈ S \ T := connectedComponentIn_nonempty_iff.1
    ⟨θ.symm ⟨0, mem_ball_self one_pos⟩, Subtype.prop _⟩
  obtain ⟨x, hx⟩ : ∃ x, (Φ x : M) = y := ⟨Φ.symm ⟨y, hyS.1⟩, by simp⟩
  have hreg : ∀ z, z ∈ region univ (H.alphaSet ∪ H.betaSet) x ↔
      (Φ z : M) ∈ region S T y := fun z => by
    rw [hT, mem_region_pullback Φ T, hx]
  have hsub : ∀ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S T y →
      cornerSet (pullbackChart Φ (c d.1)) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) x :=
    fun d hd z hz => (hreg z).2 (hd ((mem_cornerSet_pullbackChart Φ _ _ z).1 hz))
  refine mem_faceOf_of_analytic hγ h' (y := x) ⟨?_⟩ (hsub d hdy) (hsub d' hd')
  have hj : IsEmbedding fun x => (Φ x : M) := IsEmbedding.subtypeVal.comp Φ.isEmbedding
  refine ((hj.homeomorphImage _).trans (Homeomorph.setCongr ?_)).trans θ
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (hreg z).1 hz
  · have hzS := (connectedComponentIn_subset _ _ hz).1
    exact ⟨Φ.symm ⟨z, hzS⟩, (hreg _).2 (by simpa using hz), by simp⟩

/-- **The faces of a code are the regions**: the corners in a region that is a disc are those of
each face there. -/
theorem mem_faceOf_iff_cornerSet_subset {y : M}
    (hy : Nonempty (↥(region S
      (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y) ≃ₜ ball (0 : ℂ) 1))
    {d d' : Fin m × ZMod 4} (hdy : cornerSet (c d.1) d.2 ⊆ region S
      (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y) :
    d' ∈ faceOf edge d ↔ cornerSet (c d'.1) d'.2 ⊆ region S
      (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y :=
  ⟨cornerSet_subset_region_of_mem_faceOf h hdy,
    (exists_chart_and_mem_faceOf hd h).2 y hy d d' hdy⟩

/-- The surface of a nice diagram is cut into cells away from the base point. -/
theorem isCellular [T2Space M] (hdisc : ∀ y ∈ S \
      (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)), w ∉ region S
        (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y →
      Nonempty (region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y ≃ₜ
        ball (0 : ℂ) 1) ∧ ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S
          (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y) :
    CodeSquare.IsCellular S a b l edge P pt c w where
  isCompact := by
    obtain ⟨f⟩ := hd.nonempty_homeomorph
    have : CompactSpace (frontier (Manifold3.handlebody (g + 1))) :=
      isCompact_iff_compactSpace.1 ((Manifold3.isCompact_handlebody _).of_isClosed_subset
        isClosed_frontier (Manifold3.isCompact_handlebody _).isClosed.frontier_subset)
    exact isCompact_iff_compactSpace.2 f.symm.compactSpace
  locallyConnected := by
    obtain ⟨f⟩ := hd.nonempty_homeomorph
    obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (g + 1)
    obtain ⟨θ⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard (g + 1)
    have := ChartedSpace.locallyConnectedSpace ℂ (FloerAnalysis.Diag.Hyperelliptic.Curve (g + 1))
    exact ((f.trans ψ).trans θ).isOpenEmbedding.locallyConnectedSpace
  isClosed_alpha := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hd.lower_isEmbedding.1 i).1.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun s =>
      (isCompact_range (hd.lower_isEmbedding.2 s).1.continuous).isClosed)
  isClosed_beta := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hd.upper_isEmbedding j).1.continuous).isClosed
  flat := (exists_chart_and_mem_faceOf hd h).1
  disc := hdisc
  face d d' hdP y hdy hdy' := by
    obtain ⟨u, -, hu⟩ := CodeSquare.mem_closure_cornerSet h d
    obtain ⟨z, hz⟩ : (Subtype.val ⁻¹' cornerSet (c d.1) d.2).Nonempty :=
      closure_nonempty_iff.1 ⟨_, hu⟩
    refine (exists_chart_and_mem_faceOf hd h).2 y (hdisc y
      (connectedComponentIn_nonempty_iff.1 ⟨_, hdy hz⟩) fun hw => hdP ?_).1 d d' hdy hdy'
    exact (h.2.2.2.2.2.2.2 d).2 (hdy.trans (connectedComponentIn_eq hw).subset)

end Code

include hd in
/-- **A nice diagram is admissible**: a periodic domain that avoids the region of the base point
and has no negative multiplicity is zero. -/
theorem eq_zero_of_isNiceBorderedDiagram [T2Space M] (hn : IsNiceBorderedDiagram S a b l)
    {n : M → ℤ} (hper : Manifold3.IsPeriodicDomain S ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
      (⋃ j, range (b j)) {z₀} n)
    (hpos : ∀ y ∈ S \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)), 0 ≤ n y) :
    ∀ y ∈ S \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)), n y = 0 := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, h, hdisc, hs⟩ := hn
  have hI := isCellular hd h hdisc
  obtain ⟨hconst, hbase, halt⟩ := hper
  set T : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) with hT
  -- a point in each corner
  have hne : ∀ d : Fin m × ZMod 4, (cornerSet (c d.1) d.2).Nonempty := fun d => by
    obtain ⟨u, -, hu⟩ := CodeSquare.mem_closure_cornerSet h d
    obtain ⟨z, hz⟩ : (Subtype.val ⁻¹' cornerSet (c d.1) d.2).Nonempty :=
      closure_nonempty_iff.1 ⟨_, hu⟩
    exact ⟨_, hz⟩
  choose q hq using hne
  have hqT : ∀ d, q d ∈ S \ T := fun d => cornerSet_subset_diff h d (hq d)
  have hval : ∀ d y z, cornerSet (c (d : Fin m × ZMod 4).1) d.2 ⊆ region S T y →
      z ∈ region S T y → n z = n (q d) := fun d y z hdy hz => by
    rw [region, connectedComponentIn_eq (hdy (hq d))] at hz
    exact hconst _ (hqT d) z hz
  have hwT : w ∈ S \ T :=
    connectedComponentIn_nonempty_iff.1 ⟨_, h.2.2.2.2.2.2.1 (hq (p₀, 0))⟩
  have hw : n w = 0 := (hconst w hwT z₀ (hd.mem_region h)).symm.trans (hbase z₀ rfl)
  have hloop := CodeGluing.isLoopCode_of_isBorderedCodeAt h hd hs
  have hf : (fun d => n (q d)) = 0 := by
    refine eq_zero_of_hasSmallFaces hloop.edge_edge hloop.isAlphaEnd_edge hloop.faceNext_mem hs
      (fun f hf hf0 he => CodeSquare.alpha_complement_of_isPreconnected h hI
        hd.isConnected_lower.isPreconnected hf hf0 he)
      (fun f hf hf0 he => CodeSquare.beta_complement_of_isPreconnected h hI
        hd.isConnected_upper.isPreconnected hf hf0 he)
      (fun d => ?_) (fun d hd => ?_) (fun p hp => ?_) fun d => hpos _ (hqT d)
    · have hd : cornerSet (c d.1) d.2 ⊆ region S T (q d) :=
        cornerSet_subset_region h d (hq d) (mem_connectedComponentIn (hqT d))
      exact hconst _ (hqT d) _ (cornerSet_faceNext_subset_region h d hd (hq _))
    · exact (hval d w w ((h.2.2.2.2.2.2.2 d).1 hd) (mem_connectedComponentIn hwT)).symm.trans hw
    · obtain ⟨ht, h0, hax⟩ := h.2.2.1 p
      have hp' := ((h.1.2.2.2 _).1 ⟨p, rfl⟩).resolve_left fun e =>
        hp (h.1.1 (e.trans h.1.2.1.symm))
      have hcr := halt (pt p) hp' (c p) ⟨ht, h0, fun z hz => by
        simpa [hp] using And.intro (hax z hz).1 (hax z hz).2.1⟩ (fun j => q (p, j))
        fun j => hq (p, j)
      rw [FloerAnalysis.CodeDarts.sum_zmod_four] at hcr
      simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at hcr
      linarith
  intro y hy
  by_cases hwy : w ∈ region S T y
  · exact (hconst y hy w hwy).symm.trans hw
  · obtain ⟨-, d, hdy⟩ := hdisc y hy hwy
    exact (hval d y y hdy (mem_connectedComponentIn hy)).trans (congrFun hf d)

end FurtherTheory.BorderedCode
