/-
A free page on a surface has a strongly admissible vertex.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.CircleStep
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.CommonBends
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.WindingPosition

/-!
# Strong admissibility off a page

The upper circles of a vertex with a free page are wound off the page until the diagram is strongly
admissible.  The page stays a free page.  So two vertices with one free page are related by every
relation that follows the page, when their surfaces have common bends off it.

## Main results

* `FurtherProofs.ContactClass.IsFreeOff.exists_systemPair`: the wound circles.
* `FurtherProofs.ContactClass.HasFreePage.exists_isPageStage`: the vertex.
* `FurtherProofs.ContactClass.FollowsPage.of_hasFreePage`: vertices with one free page.
-/

open Set Filter Function Topology FloerAnalysis MOV HeegaardFloer SpinAdmissible
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Stage

variable {M : Canon.ClosedOrientedManifold 3} {A : MOV.Stage M} {K : Set M.carrier}

/-- **Strong admissibility off a closed set**, when there is room off this set. -/
theorem IsFreeOff.exists_systemPair (hside : IsSide A.side)
    (o : Manifold.Orientation (𝓡 3) M.carrier) (s : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (hK : IsClosed K) {m : Fin A.diagram.k} (h : IsFreeOff K (range A.map)
      (range fun i => range (A.map ∘ A.diagram.lower i))
      (range fun i => range (A.map ∘ A.diagram.upper i)) (A.map (A.diagram.w m))) :
    ∃ (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (A.map ⁻¹' K))
      (g : A.IsSystemPair A.diagram.lower fun i => D.map 1 ∘ A.diagram.upper i),
      g.stage.IsStronglyAdmissibleFor o s := by
  have he := A.placed.isEmbedding
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  have hw : range A.diagram.w = {A.diagram.w m} :=
    Subset.antisymm (range_subset_iff.2 fun i => congrArg A.diagram.w (hs.elim i _))
      (singleton_subset_iff.2 (mem_range_self _))
  obtain ⟨-, hF, -, hcut, hx⟩ := (isFreeOff_range_iff he).1 h
  have hwK : A.diagram.w m ∈ A.map ⁻¹' K := let ⟨_, _, hj⟩ := hx; hj.source_mem.1
  have g₀ := A.isSystemPair_self
  obtain ⟨F, hFc⟩ := Isotopy.exists_cutFamily_of_circles g₀.upper.isSmoothEmbedding
    g₀.upper.disjoint
  obtain ⟨G, hG⟩ := Isotopy.exists_cutFamily_of_circles g₀.lower.isSmoothEmbedding
    g₀.lower.disjoint
  have hS : closure A.side ∩ A.sideᶜ = range A.map := by
    rw [A.placed.range_eq, A.isOpen_side.frontier_eq]
    rfl
  obtain ⟨c, hc⟩ := exists_forall_abs_chernPairing_le (liftsFromSurface_of_isHeegaardSplitting
    (A.isComplexHeegaardDiagram hside).isPointed.isHeegaardSplitting he hS.symm) F o s
  obtain ⟨D, F', Q, hcr, hF', hcombo, hQ, hwit⟩ := exists_winding_fixing g₀.lower g₀.upper
    g₀.crosses (hK.preimage he.continuous) hF hcut hx hFc hG (c * A.diagram.d + 1)
  -- the wound circles are a system
  have hfix : ∀ t, D.map t '' range A.diagram.w = range A.diagram.w := fun t => by
    rw [hw, image_singleton, D.map_eq_self t _ hwK]
  have hb : IsSystem (range A.diagram.w) fun i => D.map 1 ∘ A.diagram.upper i :=
    hfix 1 ▸ g₀.upper.map (D.map 1)
  have hiso : IsSmoothCircleIsotopy (range A.diagram.w) A.diagram.upper
      fun i => D.map 1 ∘ A.diagram.upper i := by
    refine ⟨fun i p => D.map p.1 (A.diagram.upper i p.2), fun i => D.contMDiff_map.comp
      (contMDiff_fst.prodMk ((g₀.upper.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)), ?_, rfl,
      fun t _ => ?_⟩
    · simp only [D.map_zero]
      rfl
    · have ht : IsSystem (range A.diagram.w) fun i => D.map t ∘ A.diagram.upper i :=
        hfix t ▸ g₀.upper.map (D.map t)
      exact ⟨fun i => ⟨ht.isSmoothEmbedding i, ht.disjoint_avoid i⟩, ht.disjoint⟩
  have g : A.IsSystemPair A.diagram.lower fun i => D.map 1 ∘ A.diagram.upper i :=
    ⟨rfl, g₀.lower, hb, hcr, g₀.lower_bounds,
      g₀.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hiso⟩
  refine ⟨D, g, hside, ?_, fun m' => ?_⟩
  · have h1 := (isAdmissibleDiagram_of_isWindingWitness g₀.lower hb (mem_range_self m) hcr hG hF'
      hQ hwit (Nat.succ_pos _)).1
    rw [← hw] at h1
    exact h1
  · obtain rfl : m' = m := hs.elim _ _
    exact (isStronglyAdmissible_of_isWindingWitness he hS g₀.lower hb (mem_range_self m') hcr hG hF'
      hcombo hc hQ (Nat.lt_succ_self _) hwit).1

end Stage

/-- Circles have the traces of others when they are circles with the same traces. -/
theorem hasTracesOf_of_eq {M : Type} {K : Set M} {n n' m : ℕ} {c : Fin n → Circle → M}
    {c' : Fin n' → Circle → M} {a a' : Fin m → Circle → M}
    (hc : (range fun i => range (c i)) = range fun i => range (a i))
    (hc' : (range fun i => range (c' i)) = range fun i => range (a' i))
    (h : ∀ i, range (a' i) ∩ K = range (a i) ∩ K) : HasTracesOf K c c' := by
  refine ⟨fun i => ?_, fun i' => Or.inl ?_⟩
  · obtain ⟨j, hj⟩ := hc.le (mem_range_self i)
    obtain ⟨i', hi'⟩ := hc'.ge (mem_range_self j)
    exact ⟨i', (congrArg (· ∩ K) hi').trans ((h j).trans (congrArg (· ∩ K) hj))⟩
  · obtain ⟨j, hj⟩ := hc'.le (mem_range_self i')
    obtain ⟨i, hi⟩ := hc.ge (mem_range_self j)
    exact ⟨i, (congrArg (· ∩ K) hj.symm).trans ((h j).trans (congrArg (· ∩ K) hi.symm))⟩

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {κ : Type*} {Q : Set X.carrier}
  {G : κ → ℂ → X.carrier}

/-- **A strongly admissible vertex** on the surface of a vertex with a free page, which it keeps. -/
theorem HasFreePage.exists_isPageStage {n : FloerVertex X f s} (hg : 0 < n.diagram.genus)
    (h : HasFreePage n.diagram Q G) : ∃ (n' : FloerVertex X f s) (A : MOV.Stage X.toClosed),
      IsPageStage Q G n' A ∧ n'.diagram.lowerBody = n.diagram.lowerBody := by
  let A := n.stage hg
  have hA : A.IsOver n.diagram := n.isOver_stage hg
  obtain ⟨hp, hfree⟩ := hasFreePage_iff.1 h
  let w : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw : A.map (A.diagram.w w) = n.diagram.inclusion n.diagram.basepoint :=
    mem_singleton_iff.1 (hA.basepoint_eq.le (mem_image_of_mem _ (mem_range_self w)))
  rw [range_inclusion_of_isOver hA, hA.lower_eq, hA.upper_eq, ← hw] at hfree
  obtain ⟨D, g, hadm⟩ := hfree.exists_systemPair hA.isSide X.orientation s isClosed_closure
  have hfix : ∀ x, A.map x ∈ closure Q → D.map 1 x = x := fun x hx => D.map_eq_self 1 x hx
  obtain ⟨n', hn', -⟩ := g.stage.exists_vertex_over hadm
    (hA.basepoint_eq.trans (by rw [n.inclusion_basepoint])) f
    FloerTheory.GenericPaths.nonempty_genericPaths
  have hz : n'.diagram.inclusion n'.diagram.basepoint = n.diagram.inclusion n.diagram.basepoint :=
    n'.inclusion_basepoint.trans n.inclusion_basepoint.symm
  refine ⟨n', g.stage, ⟨hn', hadm, hasFreePage_iff.2 ⟨hp.of_agreeNear hg
    hn'.isDiagramOverStage.genus_pos ⟨Eventually.of_forall fun x => ?_, ?_, ?_, hz⟩, ?_⟩⟩,
    hn'.lowerBody_eq.trans hA.lowerBody_eq.symm⟩
  · rw [hn'.upperBody_eq, hA.upperBody_eq]
    rfl
  · exact hasTracesOf_of_eq hA.lower_eq hn'.lower_eq fun _ => rfl
  · exact hasTracesOf_of_eq hA.upper_eq hn'.upper_eq fun i =>
      range_comp_inter_eq (φ := (D.map 1).toEquiv) hfix _
  · have hm := hfree.moved A.placed.isEmbedding (D.map 1).toHomeomorph hfix
    rw [range_inclusion_of_isOver hn', hn'.lower_eq, hn'.upper_eq, hz, ← hw]
    exact hm

/-- A page with a strip lies on a surface of positive genus. -/
theorem HasPage.genus_pos [Nonempty κ] {D : AnalyticDiagram X.orientation} (h : HasPage D Q G) :
    0 < D.genus :=
  let ⟨_, _, j, _⟩ := h.exists_isPage
  Fin.pos (j (Classical.arbitrary κ))

/-- **Two vertices with one free page** are related by every relation that follows the page, when
their surfaces have common bends off it. -/
theorem FollowsPage.of_hasFreePage [Nonempty κ]
    {R : FloerVertex X Flavour.hat s → FloerVertex X Flavour.hat s → Prop}
    (hR : FollowsPage Q G R) {n n' : FloerVertex X Flavour.hat s}
    (h : HasFreePage n.diagram Q G) (h' : HasFreePage n'.diagram Q G) {K : Set X.carrier}
    (hK : closure Q ⊆ K) {U U' V V' : Set X.carrier} (hU : n.diagram.upperBody = Uᶜ)
    (hU' : n'.diagram.upperBody = U'ᶜ) (hV : Relation.ReflTransGen (HandleCalculus.IsBendOff K) U V)
    (hV' : Relation.ReflTransGen (HandleCalculus.IsBendOff K) U' V')
    (hm : HandleCalculus.IsFlowMovableOff 3 K V V') : R n n' := by
  have key : ∀ {m : FloerVertex X Flavour.hat s} {W : Set X.carrier},
      HasFreePage m.diagram Q G → m.diagram.upperBody = Wᶜ →
        ∃ (m' : FloerVertex X Flavour.hat s) (A : MOV.Stage X.toClosed),
          IsPageStage Q G m' A ∧ A.side = W ∧ R m m' := fun {m W} hm hW => by
    obtain ⟨m', A, hA, hl⟩ := hm.exists_isPageStage hm.genus_pos
    refine ⟨m', A, hA, compl_injective ?_, hR.surface hm hA.hasFreePage hl⟩
    rw [← hA.isOver.upperBody_eq, ← hW, ← compl_inj_iff,
      ← MOV.interior_fst_eq m'.diagram.isDiagram.complexStructure.isHeegaardSplitting, hl,
      MOV.interior_fst_eq m.diagram.isDiagram.complexStructure.isHeegaardSplitting]
  obtain ⟨m, A, hA, rfl, hnm⟩ := key h hU
  obtain ⟨m', A', hA', rfl, hnm'⟩ := key h' hU'
  exact hR.trans hnm (hR.trans (hR.of_bends hA hA' hK hV hV' hm) (hR.symm hnm'))

end FurtherProofs.ContactClass

end
