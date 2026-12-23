/-
Bends off a page are followed by stabilisations.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.PageBends
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.Pushed
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.StabilisedPage
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.SplitRegular

/-!
# Following a page along bends

A bend off a free page is moved into the region of the basepoint.  There it stabilises the diagram
with long necks, and the page stays a free page.  So the page is followed along bends and moves of
the surface off it.

## Main results

* `FurtherProofs.ContactClass.FollowsPage.exists_of_isBendOff`: a bend is followed.
-/

open Set Filter Function Metric Topology FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} {Q : Set X.carrier}
  {G : κ → ℂ → X.carrier} {n : FloerVertex X Flavour.hat s} {A : MOV.Stage X.toClosed}
  {R : FloerVertex X Flavour.hat s → FloerVertex X Flavour.hat s → Prop}

/-- **Bends off the page are followed.** -/
theorem FollowsPage.exists_of_isBendOff (hR : FollowsPage Q G R) (h : IsPageStage Q G n A)
    {V : Set X.carrier} (hV : HandleCalculus.IsBendOff (closure Q) A.side V) :
    ∃ (n' : FloerVertex X Flavour.hat s) (B : MOV.Stage X.toClosed), IsPageStage Q G n' B ∧
      B.side = V ∧ R n n' := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hA, hadm, hn⟩ := h
  obtain ⟨-, hfree⟩ := hasFreePage_iff.1 hn
  let w : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw : ∀ m, A.map (A.diagram.w m) = n.diagram.inclusion n.diagram.basepoint := fun m =>
    mem_singleton_iff.1 (hA.basepoint_eq.le (mem_image_of_mem _ (mem_range_self m)))
  have hwA : A.IsAtPoint X.basepoint := hA.basepoint_eq.trans (by rw [n.inclusion_basepoint])
  rw [range_inclusion_of_isOver hA, hA.lower_eq, hA.upper_eq, ← hw w] at hfree
  obtain ⟨V', ψ, H, hψ, hψC, hH, h0, hHQ, rfl⟩ := hfree.exists_clearBend hadm.1 isClosed_closure hV
  -- the chart is off the circles and the basepoint
  have hL : ∀ a, A.map a ∈ ψ.source →
      a ∉ ⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j) := fun a ha =>
    connectedComponentIn_subset _ _ (hψC a ha)
  have hlow : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)) := fun i => by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨t, rfl⟩
    exact hL _ hx (mem_iUnion.2 ⟨i, Or.inl (mem_range_self t)⟩)
  have hupp : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.upper i)) := fun i => by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨t, rfl⟩
    exact hL _ hx (mem_iUnion.2 ⟨i, Or.inr (mem_range_self t)⟩)
  have hbase : Disjoint ψ.source (range (A.map ∘ A.diagram.w)) := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨m, rfl⟩
    refine disjoint_left.1 hψ.2.2.2.2 hx ?_
    rw [comp_apply, hw]
    exact subset_closure hn.basepoint_mem
  have hψ' : MOV.IsBendChart (M := X.toClosed) ∅ A.side V' ψ :=
    ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, disjoint_empty _⟩
  obtain ⟨N, hN⟩ := id hadm.1
  obtain ⟨N', -, hN'⟩ := Bridge.Stable.IsBend.exists_node hN
    ⟨ψ, hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1⟩
  have hopen : IsOpen V' := BP.isOpen_of_isSide (M := X.toClosed) ⟨N', hN'.symm⟩
  -- the stabilised stage
  obtain ⟨P, e, q, g, hq, hk, hP, hst, hmap, hPw, hfix, hoval⟩ :=
    MOV.exists_stabilisation hN hψ' A.placed hlow hupp (z := ∅)
      (by rwa [union_empty, ← range_comp])
  rw [image_empty] at hst
  let B : MOV.Stage X.toClosed :=
    ⟨P, hk.trans A.k_eq_one, V', hopen, e, hP⟩
  have hreg : ∃ m, q ∈ connectedComponentIn
      (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m) :=
    ⟨w, hψC q (hq ▸ ψ.map_target (hψ.2.1 (mem_closedBall_self (by norm_num))))⟩
  have hB : B.IsStronglyAdmissibleFor X.orientation s :=
    MOV.Stage.IsBendStep.isStronglyAdmissibleFor
      ⟨_, q, g, hψ', hq, hlow, hupp, hbase, hreg, hst, hmap, hPw, hfix, hoval⟩ hadm
  have hwB : B.IsAtPoint X.basepoint := by
    refine Eq.trans ?_ hwA
    show e '' range P.w = _
    rw [hPw, image_image]
    exact image_congr fun x hx => (hfix x fun hs =>
      absurd hs (disjoint_right.1 hbase (range_comp A.map _ ▸ mem_image_of_mem _ hx))).2
  -- the edge
  obtain ⟨n₁, hn₁, -⟩ := B.exists_vertex_over hB hwB Flavour.hat
    FloerTheory.GenericPaths.nonempty_genericPaths
  obtain ⟨m, z, hm, hz, -⟩ := exists_hasLongNecks_of_isBendChart (hasGoodNecks X) hA hn₁
    ((hA.isDiagramOverStage.isAdmissibleFor_iff hadm.1).2 (hadm.isAdmissibleFor .minus))
    hψ' hq hlow hupp hbase hreg hmap hPw fun x hx => (hfix x hx).2
  have hgm := hm.isDiagramOverStage.genus_pos
  have hpm : HasFreePage m.diagram Q G := hn.of_isOver hA.isDiagramOverStage.genus_pos hgm hA hm
  have hpm' : ∀ m' : FloerVertex X Flavour.hat s, B.IsOver m'.diagram →
      HasFreePage m'.diagram Q G := fun m' hm' => hpm.of_isStabilisationMap hgm
    hm'.isDiagramOverStage.genus_pos hm hm'
    (m'.inclusion_basepoint.trans m.inclusion_basepoint.symm) hψ hlow hupp hmap hfix
  obtain ⟨m', hm', h₁⟩ := hR.stabilisation hpm hpm' hz
  obtain ⟨n', B', hB', hside, h₂⟩ := hR.exists_of_family ⟨hm', hB, hpm' m' hm'⟩ hH h0 hHQ
  exact ⟨n', B', hB', hside, hR.trans
    (hR.surface hn hpm (hm.lowerBody_eq.trans hA.lowerBody_eq.symm)) (hR.trans h₁ h₂)⟩

end FurtherProofs.ContactClass

end
