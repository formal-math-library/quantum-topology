/-
States of lollipop trees with a contracted fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionPoints
import Canon.Lemmas.Skein.StripGraph.Subdivide

/-!
# The states of a contracted fork

* `FurtherTheorems.GraphLikeBasis.IsContraction.isTangleState`: if one edge of a fork has colour zero
  and the strands of the other two run straight through, a state of the graph is a state of the
  contraction of the fork.
-/

open scoped Manifold ContDiff
open Set Function TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool} {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'}
  {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE} {σ : Fin nE → ℕ}
  {D : ∀ e, Diagram (σ e) (σ e)} {C : Set F}

/-- On an edge of colour zero there is no state. -/
theorem inter_strip_eq_empty (hC : G.IsTangleState σ D C) {e : Fin nE} (he : σ e = 0) :
    C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨a | a, -⟩ := hC.2.2.1 e x hx <;> exact (he ▸ a).elim0

/-- The boundary points of the diagram of an edge are those on its two ends. -/
theorem range_diagramPoint (G : Skein.StripGraph F nV nE) (σ : Fin nE → ℕ) (e : Fin nE) (b : Bool) :
    range (G.diagramPoint σ e) = range (G.endPoint σ e b) ∪ range (G.endPoint σ e !b) := by
  rw [Skein.StripGraph.diagramPoint, Sum.elim_range]
  cases b
  exacts [rfl, union_comm _ _]

/-- The points at a vertex are those of its half-edges. -/
theorem vertexPoints_eq_iUnion (G : Skein.StripGraph F nV nE) (σ : Fin nE → ℕ) (v : Fin nV) :
    G.vertexPoints σ v = ⋃ h : G.halfEdges v, range (G.endPoint σ h.1.1 h.1.2) := by
  refine Subset.antisymm ?_ (iUnion_subset fun h => ?_)
  · rintro _ ⟨h, hh, j, rfl⟩
    exact mem_iUnion.2 ⟨⟨h, hh⟩, j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨h.1, h.2, j, rfl⟩

/-- On an edge on which the strands run straight through, each piece joins the two ends of a
strand. -/
theorem exists_endPoint_of_id (hC : G.IsTangleState σ D C) {e : Fin nE} (he : D e = Diagram.id _)
    {x : F} (hx : x ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (b : Bool) :
    ∃ j, connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
      (range (G.endPoint σ e b) ∪ range (G.endPoint σ e !b)) =
        {G.endPoint σ e b j, G.endPoint σ e (!b) j} := by
  obtain ⟨a, ha⟩ := hC.2.2.1 e x hx
  rw [range_diagramPoint G σ e b, he] at ha
  rw [ha]
  rcases a with j | j <;> refine ⟨j, ?_⟩ <;> cases b
  exacts [rfl, pair_comm _ _, pair_comm _ _, rfl]

namespace IsContraction

variable (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k)

include hc

theorem endPoint_of_ne {e : Fin nE'} (he : k e ≠ h₃.1) (b : Bool) :
    G'.endPoint (σ ∘ k) e b = G.endPoint σ (k e) b := by
  funext j
  rw [Skein.StripGraph.endPoint, hc.strip, contractedStrip_of_ne he]
  rfl

theorem endPoint_eq (hσ : σ h₁.1 = σ h₃.1) {e : Fin nE'} (he : k e = h₃.1) (b : Bool)
    (j : Fin (σ (k e))) : G'.endPoint (σ ∘ k) e (xor b h₃.2) j =
      G.endPoint σ h₁.1 (xor b !h₁.2) (Fin.cast (by rw [he, hσ]) j) := by
  have h1 : G'.strip e = contractedStrip G h₁ h₃ h₃.1 := by rw [hc.strip, he]
  rw [Skein.StripGraph.endPoint, h1, contractedStrip_end, Skein.StripGraph.endPoint,
    Skein.cableCentre_cast]
  rfl

theorem range_endPoint_eq (hσ : σ h₁.1 = σ h₃.1) {e : Fin nE'} (he : k e = h₃.1) (b : Bool) :
    range (G'.endPoint (σ ∘ k) e (xor b h₃.2)) = range (G.endPoint σ h₁.1 (xor b !h₁.2)) := by
  rw [← (finCongr (show σ (k e) = σ h₁.1 by rw [he, hσ])).surjective.range_comp]
  exact congrArg range (funext fun j => hc.endPoint_eq hσ he b j)

/-- In the strip that takes the place of the contracted one, the strands run straight through. -/
theorem exists_component_strip (hC : G.IsTangleState σ D C) (hσ : σ h₁.1 = σ h₃.1)
    (hD₁ : D h₁.1 = Diagram.id _) {e : Fin nE'} (he : k e = h₃.1) {x : F}
    (hx : x ∈ C ∩ G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ a, connectedComponentIn (C ∩ G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
        range (G'.diagramPoint (σ ∘ k) e) =
      {G'.diagramPoint (σ ∘ k) e a, G'.diagramPoint (σ ∘ k) e (Sum.swap a)} := by
  rw [hc.strip, he, image_contractedStrip_fst] at hx ⊢
  obtain ⟨j, hj⟩ := exists_endPoint_of_id hC hD₁ hx (!h₁.2)
  have h1 := hc.range_endPoint_eq hσ he false
  have h2 := hc.range_endPoint_eq hσ he true
  have h3 := hc.endPoint_eq hσ he false (Fin.cast (by rw [he, hσ]) j)
  have h4 := hc.endPoint_eq hσ he true (Fin.cast (by rw [he, hσ]) j)
  simp only [Bool.false_xor, Bool.true_xor, Fin.cast_cast, Fin.cast_eq_self] at h1 h2 h3 h4
  rw [range_diagramPoint _ _ _ h₃.2, h1, h2, hj, ← h3, ← h4]
  cases h₃.2
  exacts [⟨Sum.inl _, rfl⟩, ⟨Sum.inr _, rfl⟩]

variable (hf : IsFork G h₁ h₂ h₃)

include hf

variable [T2Space F]

/-- In the disc of the contracted edge the pieces of a state join points of different half-edges. -/
theorem joinsApart_disc (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1)
    (hC : G.IsTangleState σ D C) (hσ₂ : σ h₂.1 = 0) (hσ : σ h₁.1 = σ h₃.1)
    (hD₃ : D h₃.1 = Diagram.id _) {y : Fin nV'} (hy : f y = G.ends h₃.1 !h₃.2) :
    JoinsApart (C ∩ G'.disc y)
      (fun h : G'.halfEdges y => range (G'.endPoint (σ ∘ k) h.1.1 h.1.2)) := by
  classical
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
  have hmem : (e₃, !h₃.2) ∈ G'.halfEdges y := Finset.mem_filter.2 ⟨Finset.mem_univ _,
    f.injective (by rw [hc.ends, he₃, hy])⟩
  let i₀ : G'.halfEdges y := ⟨(e₃, !h₃.2), hmem⟩
  let S : G'.halfEdges y → Set F := fun h => range (G.endPoint σ (k h.1.1) h.1.2)
  have hS₀ : S i₀ = range (G.endPoint σ h₃.1 !h₃.2) := by
    show range (G.endPoint σ (k e₃) !h₃.2) = _
    rw [he₃]
  have hyv : f y ≠ G.ends h₃.1 h₃.2 := hy ▸ hf.ends_ne_ends.symm
  have hmap : ∀ h ∈ G.halfEdges (f y), ∃ l : G'.halfEdges y, (k l.1.1, l.1.2) = h := fun h hh => by
    rw [← hc.map_halfEdges hf hyv, Finset.mem_map] at hh
    obtain ⟨l, hl, rfl⟩ := hh
    exact ⟨⟨l, hl⟩, rfl⟩
  have hver : G.vertexPoints σ (f y) = ⋃ h, S h := by
    refine Subset.antisymm ?_ (iUnion_subset fun l => ?_)
    · rintro _ ⟨h, hh, j, rfl⟩
      obtain ⟨l, rfl⟩ := hmap h hh
      exact mem_iUnion.2 ⟨l, j, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨(k l.1.1, l.1.2), hc.mem_halfEdges.1 l.2, j, rfl⟩
  have hA : JoinsApart (C ∩ G.disc (f y)) S := fun x hx => by
    obtain ⟨h, hh, h', hh', hne, j, j', hj⟩ := hC.2.2.2 (f y) (hy ▸ hw) x hx
    obtain ⟨l, rfl⟩ := hmap h hh
    obtain ⟨l', rfl⟩ := hmap h' hh'
    exact ⟨l, l', fun h => hne (by rw [h]), _, ⟨j, rfl⟩, _, ⟨j', rfl⟩, by rw [← hver, hj]⟩
  have hSd : ∀ h, S h ⊆ G.disc (f y) := by
    rintro h _ ⟨j, rfl⟩
    have := G.strip_end_mem_disc (k h.1.1) h.1.2 (Ioo_subset_Icc_self
      (Skein.cableCentre_mem_Ioo j))
    rwa [(Finset.mem_filter.1 (hc.mem_halfEdges.1 h.2)).2] at this
  have hd₃ : range (G.endPoint σ h₃.1 h₃.2) ⊆ G.disc (G.ends h₃.1 h₃.2) := by
    rintro _ ⟨j, rfl⟩
    exact G.strip_end_mem_disc _ _ (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo j))
  have hd₁ : range (G.endPoint σ h₁.1 h₁.2) ⊆ G.disc (G.ends h₃.1 h₃.2) := by
    rintro _ ⟨j, rfl⟩
    rw [← hf.ends_left]
    exact G.strip_end_mem_disc _ _ (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo j))
  have h1 : JoinsApart (C ∩ (G.disc (f y) ∪ G.strip h₃.1 '' (Icc 0 1 ×ˢ Icc (-1) 1)))
      (update S i₀ (range (G.endPoint σ h₃.1 h₃.2))) := by
    refine hA.union (isCompact_disc G _).isClosed (isCompact_strip G _).isClosed
      (finite_iUnion fun h => finite_range _) hSd (fun h hh => ?_) ?_ (finite_range _) ?_
      fun x hx => ?_
    · rw [disjoint_left]
      rintro _ ⟨j, rfl⟩ ⟨j', hj⟩
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((G.endPoint_eq_iff σ).1 hj).1
      exact hh (Subtype.ext (Prod.ext (k.injective h3).symm h4.symm))
    · rw [hS₀, ← hC.2.1, inter_assoc, inter_comm (G.disc _), hy,
        strip_inter_disc_ends G (by simpa using hf.ends_ne_ends.symm)]
    · exact (G.disjoint_disc _ _ hyv.symm).mono_left hd₃
    · obtain ⟨j, hj⟩ := exists_endPoint_of_id hC hD₃ hx !h₃.2
      rw [Bool.not_not] at hj
      exact ⟨_, hS₀.superset ⟨j, rfl⟩, _, ⟨j, rfl⟩, by rw [hS₀, hj]⟩
  have h2 : JoinsApart (C ∩ (G.disc (f y) ∪ G.strip h₃.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪
      G.disc (G.ends h₃.1 h₃.2)))
      (update (update S i₀ (range (G.endPoint σ h₃.1 h₃.2))) i₀
        (range (G.endPoint σ h₁.1 h₁.2))) := by
    refine h1.union ((isCompact_disc G _).isClosed.union (isCompact_strip G _).isClosed)
      (isCompact_disc G _).isClosed (finite_iUnion fun h => ?_) (fun h => ?_) (fun h hh => ?_) ?_
      (finite_range _) ?_ fun x hx => ?_
    · by_cases hh : h = i₀
      · subst hh
        simpa using finite_range _
      · simpa [hh] using finite_range _
    · by_cases hh : h = i₀
      · subst hh
        rw [update_self]
        rintro _ ⟨j, rfl⟩
        exact Or.inr (G.endPoint_mem_strip _ _ _ _)
      · rw [update_of_ne hh]
        exact (hSd h).trans subset_union_left
    · rw [update_self, update_of_ne hh]
      exact (G.disjoint_disc _ _ hyv).mono (hSd h) hd₃
    · rw [update_self, ← hC.2.1, inter_assoc, union_inter_distrib_right,
        (G.disjoint_disc _ _ hyv).inter_eq, empty_union, strip_inter_disc_ends G hf.ends_ne_ends]
    · refine disjoint_union_right.2 ⟨(G.disjoint_disc _ _ hyv.symm).mono_left hd₁,
        (disjoint_strip_strip G hf.fst_ne.2.1).mono_left ?_⟩
      rintro _ ⟨j, rfl⟩
      exact G.endPoint_mem_strip _ _ _ _
    · have hne₂ : ∀ {h}, h ∈ G.halfEdges (G.ends h₃.1 h₃.2) → Fin (σ h.1) → h = h₁ ∨ h = h₃ :=
        fun {h} hh j => by
          rw [hf.eq] at hh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl | rfl
          exacts [Or.inl rfl, (hσ₂ ▸ j).elim0, Or.inr rfl]
      have hv : G.vertexPoints σ (G.ends h₃.1 h₃.2) =
          range (G.endPoint σ h₃.1 h₃.2) ∪ range (G.endPoint σ h₁.1 h₁.2) := by
        refine Subset.antisymm ?_ (union_subset ?_ ?_)
        · rintro _ ⟨h, hh, j, rfl⟩
          rcases hne₂ hh j with rfl | rfl
          exacts [Or.inr ⟨j, rfl⟩, Or.inl ⟨j, rfl⟩]
        · rintro _ ⟨j, rfl⟩
          exact ⟨h₃, by simp [hf.eq], j, rfl⟩
        · rintro _ ⟨j, rfl⟩
          exact ⟨h₁, by simp [hf.eq], j, rfl⟩
      rw [update_self, ← hv]
      obtain ⟨h, hh, h', hh', hne, j, j', hj⟩ := hC.2.2.2 _ (by rw [hf.card]; norm_num) x hx
      rcases hne₂ hh j with rfl | rfl <;> rcases hne₂ hh' j' with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨_, ⟨j', rfl⟩, _, ⟨j, rfl⟩, hj.trans (pair_comm _ _)⟩
      · exact ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, hj⟩
      · exact (hne rfl).elim
  have hd : G'.disc y = G.disc (f y) ∪ G.strip h₃.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪
      G.disc (G.ends h₃.1 h₃.2) := by
    rw [hc.disc, hy, contractedDisc_right hf, union_comm, union_comm (G.disc (G.ends h₃.1 h₃.2)),
      union_assoc]
  rw [hd]
  convert h2 using 1
  rw [update_idem]
  funext h
  by_cases hh : h = i₀
  · subst hh
    rw [update_self]
    simpa using hc.range_endPoint_eq hσ he₃ true
  · rw [update_of_ne hh, hc.endPoint_of_ne fun h3 => hh ?_]
    have h4 : h.1.1 = e₃ := k.injective (h3.trans he₃.symm)
    refine Subtype.ext (Prod.ext h4 ((Bool.eq_or_eq_not h.1.2 h₃.2).resolve_left fun h5 => hyv ?_))
    rw [← (Finset.mem_filter.1 (hc.mem_halfEdges.1 h.2)).2, h3, h5]

/-- **The states of a contracted fork.** -/
theorem isTangleState (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1)
    (hC : G.IsTangleState σ D C) (hσ₂ : σ h₂.1 = 0) (hσ : σ h₁.1 = σ h₃.1)
    (hD₁ : D h₁.1 = Diagram.id _) (hD₃ : D h₃.1 = Diagram.id _) :
    G'.IsTangleState (σ ∘ k) (fun e => D (k e)) C := by
  refine ⟨fun x hx => ?_, fun e b => ?_, fun e x hx => ?_, fun y hy x hx => ?_⟩
  · exact (hc.pointSurface_subset_union hf hw (hC.1 hx)).resolve_right fun h =>
      (inter_strip_eq_empty hC hσ₂).subset ⟨hx, h⟩
  · by_cases he : k e = h₃.1
    · obtain ⟨c, rfl⟩ : ∃ c, xor c h₃.2 = b := ⟨xor b h₃.2, by simp⟩
      rw [hc.range_endPoint_eq hσ he, ← hC.2.1, hc.strip, he]
      exact congrArg (C ∩ ·) (image_congr fun s _ => contractedStrip_end c s)
    · rw [hc.endPoint_of_ne he, ← hC.2.1, hc.strip, contractedStrip_of_ne he]
  · by_cases he : k e = h₃.1
    · have hDe : ∀ e', e' = h₃.1 → D e' = Diagram.id _ := by
        rintro _ rfl
        exact hD₃
      obtain ⟨a, ha⟩ := hc.exists_component_strip hC hσ hD₁ he hx
      refine ⟨a, ha.trans (congrArg (fun z =>
        ({G'.diagramPoint (σ ∘ k) e a, G'.diagramPoint (σ ∘ k) e z} : Set F)) ?_)⟩
      exact congrArg (fun d : Diagram (σ (k e)) (σ (k e)) => d.1 a) (hDe _ he).symm
    · have h1 : G'.diagramPoint (σ ∘ k) e = G.diagramPoint σ (k e) := by
        rw [Skein.StripGraph.diagramPoint, hc.endPoint_of_ne he, hc.endPoint_of_ne he]
        rfl
      rw [hc.strip, contractedStrip_of_ne he] at hx ⊢
      rw [h1]
      exact hC.2.2.1 (k e) x hx
  · have hv : f y ≠ G.ends h₃.1 h₃.2 := fun h => by
      obtain ⟨e, he⟩ := hc.exists_edge hf
      exact hy (by rw [hc.halfEdges_eq hf h he, Finset.card_singleton])
    by_cases hyw : f y = G.ends h₃.1 !h₃.2
    · obtain ⟨h, h', hne, _, ⟨j, rfl⟩, _, ⟨j', rfl⟩, hj⟩ :=
        hc.joinsApart_disc hf hw hC hσ₂ hσ hD₃ hyw x hx
      refine ⟨h, h.2, h', h'.2, fun h => hne (Subtype.ext h), j, j', ?_⟩
      rw [← hj, vertexPoints_eq_iUnion]
    have hne : ∀ h ∈ G'.halfEdges y, k h.1 ≠ h₃.1 := fun h hh h3 => by
      have h4 := (Finset.mem_filter.1 (hc.mem_halfEdges.1 hh)).2
      rcases Bool.eq_or_eq_not h.2 h₃.2 with h5 | h5
      exacts [hv (by rw [← h4, h3, h5]), hyw (by rw [← h4, h3, h5])]
    have hmap : ∀ h ∈ G.halfEdges (f y), ∃ l ∈ G'.halfEdges y, (k l.1, l.2) = h := fun h hh => by
      rw [← hc.map_halfEdges hf hv, Finset.mem_map] at hh
      exact hh
    have hver : G'.vertexPoints (σ ∘ k) y = G.vertexPoints σ (f y) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨h, hh, j, rfl⟩
        rw [hc.endPoint_of_ne (hne h hh)]
        exact ⟨(k h.1, h.2), hc.mem_halfEdges.1 hh, j, rfl⟩
      · rintro _ ⟨h, hh, j, rfl⟩
        obtain ⟨l, hl, rfl⟩ := hmap h hh
        exact ⟨l, hl, j, by rw [hc.endPoint_of_ne (hne l hl)]⟩
    rw [hc.disc, contractedDisc_of_ne hv hyw] at hx ⊢
    obtain ⟨h, hh, h', hh', hhh, j, j', hj⟩ := hC.2.2.2 (f y)
      (by rwa [← hc.card_halfEdges hf hv]) x hx
    obtain ⟨l, hl, rfl⟩ := hmap h hh
    obtain ⟨l', hl', rfl⟩ := hmap h' hh'
    refine ⟨l, hl, l', hl', fun h => hhh (by rw [h]), j, j', ?_⟩
    rw [hver, hj, hc.endPoint_of_ne (hne l hl), hc.endPoint_of_ne (hne l' hl')]

end IsContraction

end FurtherTheorems.GraphLikeBasis
