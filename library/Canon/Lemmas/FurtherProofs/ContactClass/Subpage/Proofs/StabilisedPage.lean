/-
A stabilisation off a page keeps the page.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendIdentification
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreeOff
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.NearPage
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.FreeJoined
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.PointsJoined

/-!
# Stabilisations off a page

At a bend off a closed set and off the circles a stage is stabilised inside the chart of the bend:
the rest of the surface stays in place, with its circles, and the two new circles are in the chart.
So a page that is free stays a free page.

## Main results

* `FurtherProofs.ContactClass.IsFreeOff.of_isStabilisationMap`: the room off the closed set.
* `FurtherProofs.ContactClass.HasFreePage.of_isStabilisationMap`: the page.
-/

open Set Filter Function Metric Topology FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Stage

variable {M : Canon.ClosedOrientedManifold 3} {A B : MOV.Stage M} {K : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {q : A.diagram.Surface}
  {g : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}

/-- Outside the ball of the bend the new surface is the old one. -/
theorem exists_eq_of_isBendChart (hψ : MOV.IsBendChart K A.side B.side ψ)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ g.source ∧ B.map (g x) = A.map x)
    {y : B.diagram.Surface} (hy : B.map y ∈ ψ.source → 71 ≤ ‖ψ (B.map y)‖) :
    ∃ x ∈ g.source, g x = y ∧ A.map x = B.map y := by
  have h1 : B.map y ∈ frontier A.side := (hψ.mem_frontier_iff fun h => by linarith [hy h]).1
    (B.placed.range_eq ▸ mem_range_self y)
  rw [← A.placed.range_eq] at h1
  obtain ⟨x, hx⟩ := h1
  obtain ⟨hxs, hgx⟩ := hfix x (by rwa [hx])
  exact ⟨x, hxs, B.placed.isEmbedding.injective (hgx.trans hx), hx⟩

section Family

variable {d d' : ℕ} {c : Fin d → Circle → A.diagram.Surface}
  {c' : Fin d' → Circle → B.diagram.Surface} {E : Set B.diagram.Surface}

/-- Circles off the chart stay, and the new one is in the ball. -/
theorem circles_of_isBendChart (hψ : MOV.IsBendChart K A.side B.side ψ)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ g.source ∧ B.map (g x) = A.map x)
    (hc : ∀ i, Disjoint ψ.source (range (A.map ∘ c i))) (hE : Disjoint g.target E)
    (hr : range (range ∘ c') = insert E (range fun i => range (g ∘ c i))) :
    (range fun i => range (B.map ∘ c' i)) =
      insert (B.map '' E) (range fun i => range (A.map ∘ c i)) ∧ Disjoint (B.map '' E) K := by
  constructor
  · have h1 : (range fun i => range (B.map ∘ c' i)) = Set.image B.map '' range (range ∘ c') := by
      rw [← range_comp]
      exact congrArg range (funext fun i => range_comp _ _)
    rw [h1, hr, image_insert_eq, ← range_comp]
    refine congrArg _ (congrArg range (funext fun i => ?_))
    show B.map '' range (g ∘ c i) = _
    rw [← range_comp]
    exact congrArg range (funext fun t => (hfix _ fun h =>
      absurd ⟨t, rfl⟩ (disjoint_left.1 (hc i) h)).2)
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyK
    obtain ⟨x, hx, rfl, -⟩ := exists_eq_of_isBendChart hψ hfix fun h =>
      absurd hyK (disjoint_left.1 hψ.2.2.2.2 h)
    exact disjoint_left.1 hE (g.map_source hx) hy

/-- The rest of the surface stays connected. -/
theorem isPreconnected_of_isBendChart (hK : IsClosed K)
    (hψ : MOV.IsBendChart K A.side B.side ψ)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ g.source ∧ B.map (g x) = A.map x)
    (hcc : ∀ i, IsClosed (range (c i))) (hcc' : ∀ i, IsClosed (range (c' i)))
    (hE : Disjoint g.target E) (hr : range (range ∘ c') = insert E (range fun i => range (g ∘ c i)))
    (hq : g.source = {q}ᶜ) (hd : Dense g.target) (hcq : ∀ i, q ∉ range (c i))
    (h : IsPreconnected (range A.map \ (K ∪ ⋃₀ range fun i => range (A.map ∘ c i)))) :
    IsPreconnected (range B.map \ (K ∪ ⋃₀ range fun i => range (B.map ∘ c' i))) := by
  have hA := A.placed.isEmbedding
  have hB := B.placed.isEmbedding
  rw [range_sdiff_eq hA.injective, hA.isInducing.isPreconnected_image] at h
  rw [range_sdiff_eq hB.injective, hB.isInducing.isPreconnected_image]
  set S : Set A.diagram.Surface := (A.map ⁻¹' K ∪ ⋃ i, range (c i))ᶜ
  set S' : Set B.diagram.Surface := (B.map ⁻¹' K ∪ ⋃ i, range (c' i))ᶜ
  have hS : IsOpen S := ((hK.preimage hA.continuous).union
    (isClosed_iUnion_of_finite hcc)).isOpen_compl
  have hS' : IsOpen S' := ((hK.preimage hB.continuous).union
    (isClosed_iUnion_of_finite hcc')).isOpen_compl
  have hU : ⋃ i, range (c' i) = E ∪ ⋃ i, g '' range (c i) := by
    have h1 : ⋃ i, range (c' i) = ⋃₀ range (range ∘ c') := (sUnion_range _).symm
    rw [h1, hr, sUnion_insert, sUnion_range]
    simp only [range_comp]
  -- the points of the two surfaces match
  have hmem : ∀ x ∈ g.source, g x ∈ S' ↔ x ∈ S := fun x hx => by
    refine not_congr (or_congr ?_ ?_)
    · refine ⟨fun hxK => ?_, fun hxK => ?_⟩
      · obtain ⟨x', hx', he, hAx⟩ := exists_eq_of_isBendChart hψ hfix fun h =>
          absurd hxK (disjoint_left.1 hψ.2.2.2.2 h)
        rw [← g.injOn hx' hx he, mem_preimage, hAx]
        exact hxK
      · rw [mem_preimage, (hfix x fun h => absurd hxK (disjoint_left.1 hψ.2.2.2.2 h)).2]
        exact hxK
    · rw [hU]
      refine ⟨fun h' => h'.elim (fun h' => absurd h' (disjoint_left.1 hE (g.map_source hx)))
        fun h' => ?_, fun h' => Or.inr ?_⟩
      · obtain ⟨i, x', hx', he⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨i, g.injOn (hq ▸ fun h => hcq i (h ▸ hx')) hx he ▸ hx'⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨i, mem_image_of_mem g hi⟩
  have h1 : IsPreconnected (g '' (S \ {q})) :=
    (SurfaceHomogeneous.isPreconnected_diff_singleton hS h q).image g
      (g.continuousOn.mono fun x hx => hq ▸ hx.2)
  refine h1.subset_closure ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmem x (hq ▸ hx.2)).2 hx.1
  · refine (hd.open_subset_closure_inter hS').trans (closure_mono fun y hy => ?_)
    have hs := g.map_target hy.2
    refine ⟨g.symm y, ⟨(hmem _ hs).1 (by rw [g.right_inv hy.2]; exact hy.1), ?_⟩,
      g.right_inv hy.2⟩
    rw [hq] at hs
    exact hs

end Family

/-- **The room off a closed set is kept** by a stabilisation in a chart off that set and off the
circles. -/
theorem IsFreeOff.of_isStabilisationMap (hK : IsClosed K)
    (hψ : MOV.IsBendChart K A.side B.side ψ)
    (hlow : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)))
    (hupp : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.upper i)))
    (hg : A.diagram.IsStabilisationMap B.diagram q g)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ g.source ∧ B.map (g x) = A.map x)
    {z : M.carrier} (h : IsFreeOff K (range A.map)
      (range fun i => range (A.map ∘ A.diagram.lower i))
      (range fun i => range (A.map ∘ A.diagram.upper i)) z) :
    IsFreeOff K (range B.map) (range fun i => range (B.map ∘ B.diagram.lower i))
      (range fun i => range (B.map ∘ B.diagram.upper i)) z := by
  obtain ⟨a, b, c, hq, -, hs, ht, hgs, -, -, hl, hu⟩ := hg
  have hd : Dense g.target := (INV.dense_compl_marks' B.diagram).mono <| by
    rw [ht, compl_subset_compl]
    exact (union_subset_union (subset_iUnion (fun i => range (B.diagram.lower i)) a)
      (subset_iUnion (fun i => range (B.diagram.upper i)) b)).trans subset_union_left
  have hEa : Disjoint g.target (range (B.diagram.lower a)) := by
    rw [ht]
    exact disjoint_compl_left.mono_right subset_union_left
  have hEb : Disjoint g.target (range (B.diagram.upper b)) := by
    rw [ht]
    exact disjoint_compl_left.mono_right subset_union_right
  obtain ⟨hcl, hclK⟩ := circles_of_isBendChart hψ hfix hlow hEa hl
  obtain ⟨hcu, hcuK⟩ := circles_of_isBendChart hψ hfix hupp hEb hu
  refine ⟨isPreconnected_of_isBendChart hK hψ hfix (fun i => (A.diagram.isClosed_circles i).1)
      (fun i => (B.diagram.isClosed_circles i).1) hEa hl hs hd
      (fun i hi => hq (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))) h.isPreconnected_fst,
    isPreconnected_of_isBendChart hK hψ hfix (fun i => (A.diagram.isClosed_circles i).2)
      (fun i => (B.diagram.isClosed_circles i).2) hEb hu hs hd
      (fun i hi => hq (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi⟩)))) h.isPreconnected_snd, ?_, ?_, ?_⟩
  · rw [hcl, forall_mem_insert]
    exact ⟨fun hc => ((range_nonempty (B.diagram.lower a)).image B.map).ne_empty
      (hclK.eq_bot_of_le hc), h.fst_notSubset⟩
  · rw [hcu, forall_mem_insert]
    exact ⟨fun hc => ((range_nonempty (B.diagram.upper b)).image B.map).ne_empty
      (hcuK.eq_bot_of_le hc), h.snd_notSubset⟩
  · obtain ⟨p, hp, hj⟩ := h.exists_joinedIn
    have hKψ : ∀ x ∈ K, x ∉ ψ.source := fun x hx h => disjoint_left.1 hψ.2.2.2.2 h hx
    refine ⟨p, ?_, hj.mono ?_⟩
    · have hev : ∀ᶠ y in 𝓝 p, y ∈ frontier B.side ↔ y ∈ frontier A.side :=
        (hψ.eventually_mem_iff fun h => absurd h (hKψ p hj.target_mem.1.2)).eventually_nhds.mono
          fun y hy => by
            simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently]
            exact and_congr (frequently_congr hy)
              (frequently_congr (hy.mono fun _ h => not_congr h))
      rw [mem_closure_iff_frequently] at hp ⊢
      refine (hp.and_eventually hev).mono fun y ⟨hy, hyf⟩ => ⟨?_, hy.2⟩
      rw [B.placed.range_eq, hyf, ← A.placed.range_eq]
      exact hy.1
    · rintro _ ⟨⟨⟨x, rfl⟩, hxK⟩, hx⟩
      rw [mem_union, not_or] at hx
      refine ⟨⟨⟨g x, (hfix x fun h => absurd h (hKψ _ hxK)).2⟩, hxK⟩, ?_⟩
      rw [hcl, hcu, sUnion_insert, sUnion_insert]
      rintro ((h' | h') | (h' | h'))
      exacts [disjoint_left.1 hclK h' hxK, hx.1 h', disjoint_left.1 hcuK h' hxK, hx.2 h']

end Stage

section Over

variable {X : BasedThreeManifold} {A B : MOV.Stage X.toClosed}
  {D D' : AnalyticDiagram X.orientation} {Q : Set X.carrier} {κ : Type*} {G : κ → ℂ → X.carrier}

/-- Circles with one more off a set have the same traces on it. -/
theorem hasTracesOf_of_eq_insert {M : Type} {K E : Set M} {n n' : ℕ} {c : Fin n → Circle → M}
    {c' : Fin n' → Circle → M} (hE : Disjoint E K)
    (h : (range fun i => range (c' i)) = insert E (range fun i => range (c i))) :
    HasTracesOf K c c' := by
  refine ⟨fun i => ?_, fun i' => ?_⟩
  · obtain ⟨i', hi'⟩ := h.ge (Or.inr (mem_range_self i))
    exact ⟨i', congrArg (· ∩ K) hi'⟩
  · obtain h' | ⟨i, hi⟩ := h.le (mem_range_self i')
    · exact Or.inr (show Disjoint (range (c' i')) K from h'.symm ▸ hE)
    · exact Or.inl ⟨i, congrArg (· ∩ K) hi.symm⟩

/-- The surface over a stage. -/
theorem range_inclusion_of_isOver (h : A.IsOver D) : range D.inclusion = range A.map := by
  rw [D.isDiagram.complexStructure.range_eq, h.lowerBody_eq, h.upperBody_eq, A.placed.range_eq,
    A.isOpen_side.frontier_eq]
  rfl

/-- **Over one stage** the free pages are the same. -/
theorem HasFreePage.of_isOver (hg : 0 < D.genus) (hg' : 0 < D'.genus) (hD : A.IsOver D)
    (hD' : A.IsOver D') (h : HasFreePage D Q G) : HasFreePage D' Q G := by
  obtain ⟨hp, hf⟩ := hasFreePage_iff.1 h
  have hz : D'.inclusion D'.basepoint = D.inclusion D.basepoint :=
    singleton_injective (hD'.basepoint_eq.symm.trans hD.basepoint_eq)
  have ht : ∀ {n n' : ℕ} {c : Fin n → Circle → X.carrier} {c' : Fin n' → Circle → X.carrier},
      (range fun i => range (c' i)) = (range fun i => range (c i)) →
      HasTracesOf (closure Q) c c' := fun {n n' c c'} e =>
    ⟨fun i => (e.ge (mem_range_self i)).imp fun _ => congrArg (· ∩ closure Q),
      fun i' => Or.inl ((e.le (mem_range_self i')).imp fun _ h => congrArg (· ∩ closure Q) h.symm)⟩
  refine hasFreePage_iff.2 ⟨hp.of_agreeNear hg hg' ⟨Eventually.of_forall fun x => ?_,
    ht (hD'.lower_eq.trans hD.lower_eq.symm), ht (hD'.upper_eq.trans hD.upper_eq.symm), hz⟩, ?_⟩
  · rw [hD'.upperBody_eq, hD.upperBody_eq]
  · rwa [range_inclusion_of_isOver hD', hD'.lower_eq, hD'.upper_eq, hz,
      ← range_inclusion_of_isOver hD, ← hD.lower_eq, ← hD.upper_eq]

/-- **A stabilisation off a free page keeps it.** -/
theorem HasFreePage.of_isStabilisationMap (hg₀ : 0 < D.genus) (hg₀' : 0 < D'.genus)
    (hD : A.IsOver D) (hD' : B.IsOver D') (hz : D'.inclusion D'.basepoint = D.inclusion D.basepoint)
    {ψ : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))} {q : A.diagram.Surface}
    {g : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hψ : MOV.IsBendChart (M := X.toClosed) (closure Q) A.side B.side ψ)
    (hlow : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)))
    (hupp : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.upper i)))
    (hg : A.diagram.IsStabilisationMap B.diagram q g)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ g.source ∧ B.map (g x) = A.map x)
    (h : HasFreePage D Q G) : HasFreePage D' Q G := by
  obtain ⟨hp, hf⟩ := hasFreePage_iff.1 h
  rw [range_inclusion_of_isOver hD, hD.lower_eq, hD.upper_eq] at hf
  have hf' := hf.of_isStabilisationMap isClosed_closure hψ hlow hupp hg hfix
  obtain ⟨a, b, c, hq, -, hs, ht, hgs, -, -, hl, hu⟩ := hg
  obtain ⟨hcl, hclK⟩ := circles_of_isBendChart hψ hfix hlow (E := range (B.diagram.lower a)) (by
    rw [ht]
    exact disjoint_compl_left.mono_right subset_union_left) hl
  obtain ⟨hcu, hcuK⟩ := circles_of_isBendChart hψ hfix hupp (E := range (B.diagram.upper b)) (by
    rw [ht]
    exact disjoint_compl_left.mono_right subset_union_right) hu
  refine hasFreePage_iff.2 ⟨hp.of_agreeNear hg₀ hg₀'
    ⟨eventually_nhdsSet_iff_forall.2 fun x hx => ?_, hasTracesOf_of_eq_insert hclK ?_,
      hasTracesOf_of_eq_insert hcuK ?_, hz⟩, ?_⟩
  · rw [hD'.upperBody_eq, hD.upperBody_eq]
    exact (hψ.eventually_mem_iff fun h => absurd hx (disjoint_left.1 hψ.2.2.2.2 h)).mono
      fun y hy => not_congr hy
  · rw [hD'.lower_eq, hD.lower_eq]
    exact hcl
  · rw [hD'.upper_eq, hD.upper_eq]
    exact hcu
  · rwa [range_inclusion_of_isOver hD', hD'.lower_eq, hD'.upper_eq, hz]

end Over

end FurtherProofs.ContactClass

end
