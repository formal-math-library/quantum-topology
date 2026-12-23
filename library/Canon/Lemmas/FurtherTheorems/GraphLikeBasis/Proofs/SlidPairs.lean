/-
A diagram on an edge of a fork slides to the collar.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlidDiagram

/-!
# A diagram slides to the collar

A diagram on the third edge of a fork slides along the strands to the first edge.  If the first edge
is put along the collar, where the strands run straight, and the third one is contracted, then the
two states join the same ends of strands in each cell.

## Main results

* `FurtherTheorems.GraphLikeBasis.isPaired_of_slide`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein Skein.StripGraph FurtherTheory.ColouredRelUnique
open TemperleyLiebB (Diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G G' : StripGraph F nV nE} {σ : Fin nE → ℕ} {h₁ h₂ h₃ : Fin nE × Bool}

/-- Banded graphs with the same incidences have the same half-edges. -/
theorem halfEdges_congr (h : G'.ends = G.ends) : G'.halfEdges = G.halfEdges := by
  funext v
  rw [StripGraph.halfEdges, StripGraph.halfEdges, h]

/-- A fork is one of every banded graph with the same incidences. -/
theorem IsFork.congr (hf : IsFork G h₁ h₂ h₃) (h : G'.ends = G.ends) : IsFork G' h₁ h₂ h₃ := by
  have h1 := halfEdges_congr h
  exact ⟨by rw [h1, h, hf.card], by rw [h1, h, hf.eq], by rw [h1, h, hf.left],
    by rw [h1, h, hf.right]⟩

/-- Equal strips have equal ends of strands. -/
theorem endPoint_congr {e : Fin nE} (h : G'.strip e = G.strip e) (b : Bool) :
    G'.endPoint σ e b = G.endPoint σ e b :=
  funext fun _ => congrFun h _

variable {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {δ : ℝ} {i₁ i₂ : Fin P.count} {B : Set F}
  {Γ : StripGraph F nV' nE'} {loop : Fin g → Fin nE} {loop' : Fin g → Fin nE'}
  {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE}

/-- The cells of the contraction off the fork are cells of the graph. -/
theorem IsCollaredGraph.exists_cell (hG : IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ B G')
    (hc : IsContraction G' loop h₁ h₂ h₃ Γ loop' f k) (hf : IsFork G h₁ h₂ h₃)
    {c : Fin nV' ⊕ Fin nE'} (hcs : InSurface Γ c) (h1 : ∀ e, c = .inr e → k e ≠ h₃.1)
    (h2 : ∀ x, c = .inl x → f x ≠ G.ends h₃.1 !h₃.2) :
    ∃ c' ∉ forkCells G h₁ h₃, InSurface G c' ∧ closedCell Γ c = closedCell G c' ∧
      cellMarks Γ (σ ∘ k) c = cellMarks G σ c' := by
  have hf' := hf.congr hG.ends
  have hends : ∀ e b, k e ≠ h₃.1 → Γ.endPoint (σ ∘ k) e b = G.endPoint σ (k e) b :=
    fun e b he => (hc.endPoint_of_ne he b).trans
      (endPoint_congr (hG.strip _ (hc.apply_ne e).1 (hc.apply_ne e).2) b)
  rcases c with x | e
  · have hv : f x ≠ G.ends h₃.1 h₃.2 := fun h => by
      obtain ⟨e, he⟩ := hc.exists_edge hf'
      exact hcs (by rw [hc.halfEdges_eq hf' (h.trans (by rw [hG.ends])) he, Finset.card_singleton])
    have hw := h2 x rfl
    have hcard : (G.halfEdges (f x)).card ≠ 1 := by
      rw [← halfEdges_congr hG.ends, ← hc.card_halfEdges hf' (by rwa [hG.ends])]
      exact hcs
    refine ⟨.inl (f x), ?_, hcard, ?_, ?_⟩
    · simp [forkCells, hv, hw]
    · show Γ.disc x = G.disc (f x)
      rw [hc.disc, contractedDisc_of_ne (by rwa [hG.ends]) (by rwa [hG.ends]), hG.disc _ hcard hv]
    · have hne : ∀ h ∈ Γ.halfEdges x, k h.1 ≠ h₃.1 := fun h hh h3 => by
        have h4 := (Finset.mem_filter.1 (hc.mem_halfEdges.1 hh)).2
        rw [hG.ends, h3] at h4
        rcases Bool.eq_or_eq_not h.2 h₃.2 with h5 | h5
        exacts [hv (by rw [← h4, h5]), hw (by rw [← h4, h5])]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨h, hh, j, rfl⟩
        rw [hends _ _ (hne h hh)]
        exact ⟨(k h.1, h.2), halfEdges_congr hG.ends ▸ hc.mem_halfEdges.1 hh, j, rfl⟩
      · rintro _ ⟨h, hh, j, rfl⟩
        rw [← halfEdges_congr hG.ends, ← hc.map_halfEdges hf' (by rwa [hG.ends]),
          Finset.mem_map] at hh
        obtain ⟨l, hl, rfl⟩ := hh
        exact ⟨l, hl, j, by rw [hends _ _ (hne l hl)]; rfl⟩
  · have he := h1 e rfl
    refine ⟨.inr (k e), ?_, trivial, ?_, ?_⟩
    · simp [forkCells, he, (hc.apply_ne e).1]
    · show Γ.strip e '' _ = G.strip (k e) '' _
      rw [hc.strip, contractedStrip_of_ne he, hG.strip _ (hc.apply_ne e).1 (hc.apply_ne e).2]
    · show range (Γ.diagramPoint (σ ∘ k) e) = range (G.diagramPoint σ (k e))
      rw [range_diagramPoint Γ _ e false, range_diagramPoint G _ _ false, hends _ _ he,
        hends _ _ he]

/-- The ends of strands at the vertex that comes from the contracted edge. -/
theorem IsCollaredGraph.vertexPoints_eq (hG : IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ B G')
    (hc : IsContraction G' loop h₁ h₂ h₃ Γ loop' f k) (hf : IsFork G h₁ h₂ h₃)
    (hσ : σ h₁.1 = σ h₃.1) {x : Fin nV'} (hx : f x = G.ends h₃.1 !h₃.2) :
    Γ.vertexPoints (σ ∘ k) x =
      {y | ∃ h ∈ G.halfEdges (G.ends h₃.1 !h₃.2), h ≠ (h₃.1, !h₃.2) ∧ ∃ j,
        G.endPoint σ h.1 h.2 j = y} ∪ range (G'.endPoint σ h₁.1 h₁.2) := by
  have hf' := hf.congr hG.ends
  have hxv : f x ≠ G'.ends h₃.1 h₃.2 := by
    rw [hG.ends, hx]
    exact hf.ends_ne_ends.symm
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf'
  have hr := hc.range_endPoint_eq hσ he₃ true
  simp only [Bool.true_xor, Bool.not_not] at hr
  have hends : ∀ e b, k e ≠ h₃.1 → Γ.endPoint (σ ∘ k) e b = G.endPoint σ (k e) b :=
    fun e b he => (hc.endPoint_of_ne he b).trans
      (endPoint_congr (hG.strip _ (hc.apply_ne e).1 (hc.apply_ne e).2) b)
  have hne : ∀ h ∈ Γ.halfEdges x, k h.1 = h₃.1 → h = (e₃, !h₃.2) := fun h hh h3 => by
    refine Prod.ext (k.injective (h3.trans he₃.symm)) ((Bool.eq_or_eq_not h.2 h₃.2).resolve_left
      fun h5 => hxv ?_)
    rw [← (Finset.mem_filter.1 (hc.mem_halfEdges.1 hh)).2, h3, h5]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨h, hh, j, rfl⟩
    by_cases h3 : k h.1 = h₃.1
    · obtain rfl := hne h hh h3
      exact Or.inr (hr.subset ⟨j, rfl⟩)
    · rw [hends _ _ h3]
      refine Or.inl ⟨(k h.1, h.2), ?_, fun h4 => h3 (congrArg Prod.fst h4), j, rfl⟩
      rw [← hx, ← halfEdges_congr hG.ends]
      exact hc.mem_halfEdges.1 hh
  · rintro _ ⟨h, hh, h3, j, rfl⟩
    rw [← hx, ← halfEdges_congr hG.ends, ← hc.map_halfEdges hf' hxv, Finset.mem_map] at hh
    obtain ⟨l, hl, rfl⟩ := hh
    refine ⟨l, hl, j, ?_⟩
    rw [hends _ _ fun h4 => h3 ?_]
    · rfl
    · obtain rfl := hne l hl h4
      exact Prod.ext he₃ rfl
  · rw [← hr]
    rintro _ ⟨j, rfl⟩
    exact ⟨(e₃, !h₃.2), hc.mem_halfEdges.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [he₃, hx, hG.ends]⟩), j, rfl⟩

variable [T2Space F]

/-- Two states join the same ends of strands in a cell, if they have the same diagram there. -/
theorem component_inter_cellMarks_eq {C₁ C₂ : Set F} {D₁ D₂ : ∀ e, Diagram (σ e) (σ e)}
    (hC₁ : G.IsTangleState σ D₁ C₁) (hC₂ : G.IsTangleState σ D₂ C₂) (hc₁ : IsCompact C₁)
    (hc₂ : IsCompact C₂) {c : Fin nV ⊕ Fin nE} (hc : InSurface G c)
    (hD : ∀ e, c = .inr e → D₁ e = D₂ e) {p : F} (hp : p ∈ cellMarks G σ c) :
    connectedComponentIn (C₁ ∩ closedCell G c) p ∩ cellMarks G σ c =
      connectedComponentIn (C₂ ∩ closedCell G c) p ∩ cellMarks G σ c := by
  rcases c with v | e
  · exact component_inter_vertexPoints_eq hC₁ hC₂ hc₁ hc₂ hc hp
  · obtain ⟨a, rfl⟩ := hp
    exact (component_inter_eq_pair hC₁ e a).trans
      (hD e rfl ▸ (component_inter_eq_pair hC₂ e a).symm)

section

variable {ρ : F → ℝ} {ε : ℝ} {β : ℝ → ℝ} {q : F → F} {c : ℝ → F}
  (hG : IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (q '' B) G')
  (hc : IsContraction G' loop h₁ h₂ h₃ Γ loop' f k) (hf : IsFork G h₁ h₂ h₃)
  (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) (hp : IsRimPush H κ ρ ε δ β q)
  (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hσ : σ h₁.1 = σ h₃.1) (hσ₂ : σ h₂.1 = 0)
  (hfix : ∀ x ∈ G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1, 0 ≤ ρ x ∧ q x = x)
  (hmark : q '' range (G.endPoint σ h₁.1 !h₁.2) = range (G'.endPoint σ h₁.1 h₁.2))

include hG hc hf hw hp hB hσ₂ hfix

omit [T2Space F] in
/-- The curves in the disc that comes from the contracted edge. -/
theorem inter_disc_eq_image {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)}
    (hC : G.IsTangleState σ D C) (hv : IsVertical H κ ε C) {x : Fin nV'}
    (hx : f x = G.ends h₃.1 !h₃.2) :
    C ∩ Γ.disc x = q '' (C ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) := by
  have hf' := hf.congr hG.ends
  have hd : Γ.disc x = q '' (B ∪ (G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1)) := by
    have h1 : q '' (G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1) =
        G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1 :=
      (image_congr fun x hx => (hfix x hx).2).trans (image_id _)
    rw [image_union, h1, hc.disc, hx, ← hG.ends, contractedDisc_right hf', hG.ends, hG.vertex,
      hG.disc _ hw hf.ends_ne_ends.symm, hG.strip _ hf.fst_ne.2.1.symm hf.symm.fst_ne.2.1.symm,
      union_assoc, union_comm (G.disc _)]
  rw [hd, ← hp.image_inter_of_isVertical hv]
  · congr 1
    have hQ : ⋃ c ∈ forkCells G h₁ h₃, closedCell G c = edgeStrip G h₁.1 ∪
        (G.disc (G.ends h₃.1 h₃.2) ∪ (G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1)) := by
      simp only [forkCells, biUnion_insert, biUnion_singleton, closedCell, Sum.elim_inl,
        Sum.elim_inr]
      ac_rfl
    rw [hQ, ← union_assoc (edgeStrip G h₁.1), inter_union_distrib_left C B,
      inter_union_distrib_left C (_ ∪ _)]
    congr 1
    refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) (inter_subset_inter_right _
      (union_subset hB.left hB.vertex))
    rcases hC.1 hy.1 with h | h
    · obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      by_cases h3 : v = G.ends h₃.1 h₃.2
      · exact Or.inr (h3 ▸ h)
      · exact (disjoint_left.1 (hB.discs v hv h3) hy.2 h).elim
    · obtain ⟨e, h⟩ := mem_iUnion.1 h
      by_cases h1 : e = h₁.1
      · exact Or.inl (h1 ▸ h)
      by_cases h2 : e = h₂.1
      · exact ((inter_strip_eq_empty hC hσ₂).subset ⟨hy.1, h2 ▸ h⟩).elim
      by_cases h3 : e = h₃.1
      · obtain ⟨s, hs, rfl⟩ := hB.stick.subset ⟨hy.2, h3 ▸ h⟩
        exact Or.inr (G.strip_end_mem_disc _ _ hs)
      · exact (disjoint_left.1 (hB.strips e h1 h2 h3) hy.2 h).elim
  · rintro y (hy | hy)
    exacts [hB.nonneg y hy, (hfix y hy).1]

include hσ hmark

/-- **A diagram slides to the collar.**  Two states with the same diagram, on the third edge of the
fork or on the first one, are systems of curves through the cells of the contraction of the collared
graph which join the same ends of strands, if they follow the collar near the rim. -/
theorem isPaired_of_slide {C₁ C₂ : Set F} {D₁ D₂ : ∀ e, Diagram (σ e) (σ e)}
    (hC₁ : G.IsTangleState σ D₁ C₁) (hC₂ : G.IsTangleState σ D₂ C₂) (hc₁ : IsCompact C₁)
    (hc₂ : IsCompact C₂) (hv₁ : IsVertical H κ ε C₁) (hv₂ : IsVertical H κ ε C₂)
    (hC₁' : G'.IsTangleState σ D₁ C₁)
    (hC₁₂ : C₁ ∩ edgeStrip G' h₁.1 = C₂ ∩ edgeStrip G' h₁.1)
    (hD₁ : D₁ h₁.1 = Diagram.id _) (hD₂ : D₂ h₃.1 = Diagram.id _)
    (hD : ∀ e, e ≠ h₁.1 → e ≠ h₃.1 → D₁ e = D₂ e) {θ : Fin (σ h₃.1) → Fin (σ h₁.1)}
    (hθ : Bijective θ)
    (hθ₁ : ∀ k, connectedComponentIn (C₁ ∩ G.disc (G.ends h₃.1 h₃.2)) (G.endPoint σ h₃.1 h₃.2 k) ∩
      G.vertexPoints σ (G.ends h₃.1 h₃.2) =
        {G.endPoint σ h₃.1 h₃.2 k, G.endPoint σ h₁.1 h₁.2 (θ k)})
    (hθ₂ : ∀ k, connectedComponentIn (C₂ ∩ G.disc (G.ends h₃.1 h₃.2)) (G.endPoint σ h₃.1 h₃.2 k) ∩
      G.vertexPoints σ (G.ends h₃.1 h₃.2) =
        {G.endPoint σ h₃.1 h₃.2 k, G.endPoint σ h₁.1 h₁.2 (θ k)})
    (hslide : ∀ c, (D₂ h₁.1).1 (slide h₁ h₃ θ c) = slide h₁ h₃ θ ((D₁ h₃.1).1 c)) :
    IsPaired Γ (σ ∘ k) C₁ C₂ := by
  have hf' := hf.congr hG.ends
  set Q := ⋃ c ∈ forkCells G h₁ h₃, closedCell G c with hQ
  have hpair := fun x hx => exists_pair_forkCells hf hw hC₁ hc₁ hσ₂ hD₁ (x := x) hx
  obtain ⟨hpair', hsame⟩ := component_inter_forkMarks hf hw hC₁ hC₂ hc₁ hc₂ hσ₂ hD₁ hD₂ hθ hθ₁ hθ₂
    hslide hpair
  -- the parts of the curves in the strip of the collar
  have hstrip : ∀ {e}, k e = h₃.1 → closedCell Γ (.inr e) = edgeStrip G' h₁.1 ∧
      cellMarks Γ (σ ∘ k) (.inr e) = range (G'.diagramPoint σ h₁.1) := fun {e} he => by
    refine ⟨?_, ?_⟩
    · show Γ.strip e '' _ = _
      rw [hc.strip, he, image_contractedStrip_fst]
    · have h1 := hc.range_endPoint_eq hσ he false
      have h2 := hc.range_endPoint_eq hσ he true
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_not] at h1 h2
      show range (Γ.diagramPoint (σ ∘ k) e) = _
      rw [range_diagramPoint _ _ _ h₃.2, h1, h2, range_diagramPoint G' σ h₁.1 !h₁.2, Bool.not_not]
  -- those in the disc
  have hnn : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C),
      ∀ x ∈ C ∩ Q, 0 ≤ ρ x := by
    rintro C D hC x ⟨-, hx⟩
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    rcases hc with rfl | rfl | rfl | rfl
    exacts [(hfix x (Or.inl hx)).1, (hfix x (Or.inr hx)).1, hB.nonneg x (hB.vertex hx),
      hB.nonneg x (hB.left hx)]
  have hmem : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C),
      forkMarks G σ h₁ h₃ ⊆ C ∩ Q := by
    rintro C D hC _ (⟨h, hh, -, j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨endPoint_mem hC _ _ j, mem_iUnion₂.2 ⟨_, Or.inl rfl,
        endPoint_mem_disc_iff.2 (Finset.mem_filter.1 hh).2⟩⟩
    · exact ⟨endPoint_mem hC _ _ j, mem_iUnion₂.2 ⟨_, Or.inr (Or.inr (Or.inr rfl)),
        endPoint_mem_strip_iff.2 rfl⟩⟩
  have hQc : IsCompact Q := (toFinite _).isCompact_biUnion fun c _ => isCompact_closedCell c
  have hdisc : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C)
      (_ : IsCompact C) {y}, y ∈ C ∩ Q →
        connectedComponentIn (q '' (C ∩ Q)) (q y) ∩ q '' forkMarks G σ h₁ h₃ =
          q '' (connectedComponentIn (C ∩ Q) y ∩ forkMarks G σ h₁ h₃) := fun hC hCc y hy => by
    have h1 := hp.injOn.mono (hnn hC)
    rw [← image_connectedComponentIn_of_isCompact (hCc.inter hQc) (hp.continuousOn.mono (hnn hC)) h1
      Subset.rfl hy, h1.image_inter (connectedComponentIn_subset _ _) (hmem hC)]
  have hmarks : ∀ {x}, f x = G.ends h₃.1 !h₃.2 →
      cellMarks Γ (σ ∘ k) (.inl x) = q '' forkMarks G σ h₁ h₃ := fun {x} hx => by
    refine (hG.vertexPoints_eq hc hf hσ hx).trans ?_
    rw [forkMarks, image_union, hmark]
    congr 1
    refine ((image_congr fun y hy => (hfix y ?_).2).trans (image_id _)).symm
    obtain ⟨h, hh, -, j, rfl⟩ := hy
    exact Or.inl (endPoint_mem_disc_iff.2 (Finset.mem_filter.1 hh).2)
  -- one of the two systems
  have key : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C)
      (_ : IsCompact C) (_ : IsVertical H κ ε C)
      (_ : C₁ ∩ edgeStrip G' h₁.1 = C ∩ edgeStrip G' h₁.1)
      (_ : ∀ x ∈ C ∩ Q, ∃ p q, p ≠ q ∧
        connectedComponentIn (C ∩ Q) x ∩ forkMarks G σ h₁ h₃ = {p, q}),
      IsCellSystem Γ (σ ∘ k) C := by
    intro C D hC hCc hv hCC hpair
    refine ⟨fun e b => ?_, fun c hcs x hx => ?_⟩
    · by_cases he : k e = h₃.1
      · obtain ⟨a, rfl⟩ : ∃ a, xor a h₃.2 = b := ⟨xor b h₃.2, by simp⟩
        have h1 : (fun s => Γ.strip e (if xor a h₃.2 then 1 else 0, s)) '' Icc (-1) 1 =
            stripEnd G' (h₁.1, xor a !h₁.2) := by
          rw [hc.strip, he]
          exact image_congr fun s _ => contractedStrip_end a s
        have h2 : stripEnd G' (h₁.1, xor a !h₁.2) ⊆ edgeStrip G' h₁.1 := by
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨_, ⟨by split_ifs <;> simp, hs⟩, rfl⟩
        rw [hc.range_endPoint_eq hσ he, ← hC₁'.2.1, h1, ← inter_eq_right.2 h2, ← inter_assoc,
          ← hCC, inter_assoc, inter_eq_right.2 h2]
      · rw [hc.endPoint_of_ne he, hc.strip, contractedStrip_of_ne he,
          hG.strip _ (hc.apply_ne e).1 (hc.apply_ne e).2,
          endPoint_congr (hG.strip _ (hc.apply_ne e).1 (hc.apply_ne e).2)]
        exact hC.2.1 (k e) b
    · by_cases h1 : ∃ e, c = .inr e ∧ k e = h₃.1
      · obtain ⟨e, rfl, he⟩ := h1
        rw [(hstrip he).1, ← hCC] at hx ⊢
        rw [(hstrip he).2]
        exact (isCellSystem_of_isTangleState hC₁').pair (.inr h₁.1) trivial x hx
      by_cases h2 : ∃ x, c = .inl x ∧ f x = G.ends h₃.1 !h₃.2
      · obtain ⟨z, rfl, hz⟩ := h2
        have h3 := inter_disc_eq_image hG hc hf hw hp hB hσ₂ hfix hC hv hz
        rw [closedCell, Sum.elim_inl, h3] at hx ⊢
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨a, b, hab, he⟩ := hpair y hy
        have ha := (he.superset (mem_insert a _)).1
        have hb := (he.superset (mem_insert_of_mem a rfl)).1
        have hsub := connectedComponentIn_subset (C ∩ Q) y
        exact ⟨q a, q b, fun h => hab (hp.injOn (hnn hC _ (hsub ha)) (hnn hC _ (hsub hb)) h), by
          rw [hmarks hz, hdisc hC hCc hy, he, image_pair]⟩
      · obtain ⟨c', -, hcs', hcell, hcm⟩ := hG.exists_cell (σ := σ) hc hf hcs
          (fun e he h => h1 ⟨e, he, h⟩) fun x hx h => h2 ⟨x, hx, h⟩
        rw [hcell] at hx
        rw [hcell, hcm]
        exact (isCellSystem_of_isTangleState hC).pair c' hcs' x hx
  refine ⟨key hC₁ hc₁ hv₁ rfl hpair, key hC₂ hc₂ hv₂ hC₁₂ hpair', fun c hcs p hp' => ?_⟩
  by_cases h1 : ∃ e, c = .inr e ∧ k e = h₃.1
  · obtain ⟨e, rfl, he⟩ := h1
    rw [(hstrip he).1, hC₁₂]
  by_cases h2 : ∃ x, c = .inl x ∧ f x = G.ends h₃.1 !h₃.2
  · obtain ⟨z, rfl, hz⟩ := h2
    rw [hmarks hz] at hp' ⊢
    obtain ⟨y, hy, rfl⟩ := hp'
    rw [closedCell, Sum.elim_inl, inter_disc_eq_image hG hc hf hw hp hB hσ₂ hfix hC₁ hv₁ hz,
      inter_disc_eq_image hG hc hf hw hp hB hσ₂ hfix hC₂ hv₂ hz, hdisc hC₁ hc₁ (hmem hC₁ hy),
      hdisc hC₂ hc₂ (hmem hC₂ hy), hsame y hy]
  · obtain ⟨c', hc', hcs', hcell, hcm⟩ := hG.exists_cell (σ := σ) hc hf hcs
      (fun e he h => h1 ⟨e, he, h⟩) fun x hx h => h2 ⟨x, hx, h⟩
    rw [hcm] at hp'
    rw [hcell, hcm]
    refine component_inter_cellMarks_eq hC₁ hC₂ hc₁ hc₂ hcs' (fun e he => hD e ?_ ?_) hp' <;>
      rintro rfl <;> exact hc' (by simp [forkCells, he])

end

end FurtherTheorems.GraphLikeBasis
