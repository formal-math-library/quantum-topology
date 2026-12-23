/-
Lollipop trees without a fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Fork

/-!
# Lollipop trees without a fork

* `FurtherTheorems.GraphLikeBasis.IsForkCut`: a banded graph has the incidences of another one without
  the two univalent vertices of a fork and their edges.
* `FurtherTheorems.GraphLikeBasis.IsForkCut.isGraphLikeTree`: what is left of a lollipop tree is one.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool}

/-- An edge has both ends in a set or none, whichever end comes first. -/
theorem iff_ends (G : Skein.StripGraph F nV nE) (U : Set (Fin nV)) (e : Fin nE) (b : Bool) :
    (G.ends e false ∈ U ↔ G.ends e true ∈ U) ↔ (G.ends e b ∈ U ↔ G.ends e (!b) ∈ U) := by
  cases b
  exacts [Iff.rfl, iff_comm]

namespace IsFork

variable (hf : IsFork G h₁ h₂ h₃)

include hf

theorem ends_left : G.ends h₁.1 h₁.2 = G.ends h₃.1 h₃.2 := by
  have : h₁ ∈ G.halfEdges (G.ends h₃.1 h₃.2) := by simp [hf.eq]
  exact (Finset.mem_filter.1 this).2

theorem ends_right : G.ends h₂.1 h₂.2 = G.ends h₃.1 h₃.2 := by
  have : h₂ ∈ G.halfEdges (G.ends h₃.1 h₃.2) := by simp [hf.eq]
  exact (Finset.mem_filter.1 this).2

/-- The two edges of a fork may be exchanged. -/
theorem symm : IsFork G h₂ h₁ h₃ :=
  ⟨hf.card, hf.eq.trans (Finset.insert_comm _ _ _), hf.right, hf.left⟩

theorem ne : h₁ ≠ h₂ ∧ h₁ ≠ h₃ ∧ h₂ ≠ h₃ := by
  have h := hf.card
  rw [hf.eq] at h
  have key : ∀ a b : Fin nE × Bool, ¬ ({h₁, h₂, h₃} : Finset (Fin nE × Bool)) ⊆ {a, b} :=
    fun a b h' => by
      have := (Finset.card_le_card h').trans Finset.card_le_two
      omega
  exact ⟨fun h' => key h₂ h₃ (by simp [h']), fun h' => key h₂ h₃ (by simp [h']),
    fun h' => key h₁ h₃ (by simp [h'])⟩

/-- The first edge is different from the others and no loop. -/
theorem fst_ne : h₁.1 ≠ h₂.1 ∧ h₁.1 ≠ h₃.1 ∧ G.ends h₁.1 h₁.2 ≠ G.ends h₁.1 !h₁.2 := by
  have h0 : G.ends h₁.1 h₁.2 ≠ G.ends h₁.1 !h₁.2 := fun h => by
    have h1 := hf.card
    rw [← hf.ends_left, h, hf.left] at h1
    omega
  have key : ∀ {h : Fin nE × Bool}, G.ends h.1 h.2 = G.ends h₃.1 h₃.2 → h₁ ≠ h → h₁.1 ≠ h.1 :=
    fun {h} he hne h1 => h0 (by
      have h2 : (!h₁.2) = h.2 := (Bool.eq_not_of_ne fun h2 => hne (Prod.ext h1 h2.symm)).symm
      rw [h2, h1, he, ← hf.ends_left, h1])
  exact ⟨key hf.ends_right hf.ne.1, key rfl hf.ne.2.1, h0⟩

/-- The univalent vertices of a fork are different. -/
theorem ends_ne : G.ends h₁.1 (!h₁.2) ≠ G.ends h₂.1 !h₂.2 := fun h => hf.fst_ne.1
  (Prod.ext_iff.1 (eq_of_card_eq_one (h := (h₂.1, !h₂.2)) (h' := (h₁.1, !h₁.2)) hf.right h)).1

/-- A surface that retracts by deformation onto a banded graph retracts onto it without an edge of a
fork and its univalent vertex. -/
theorem isDeformationRetract_partSupport [T2Space F]
    (hr : Topology.IsDeformationRetract G.support) :
    Topology.IsDeformationRetract (partSupport G {G.ends h₁.1 !h₁.2}ᶜ {h₁.1}ᶜ) := by
  have h1 := GraphLikeBasis.isDeformationRetract_partSupport (V := univ) (E := univ)
    (fun e _ b h =>
      Prod.ext_iff.1 (eq_of_card_eq_one (h := (h₁.1, !h₁.2)) (h' := (e, b)) hf.left h))
    (mem_univ _) (mem_univ _) (mem_univ _) (by rwa [partSupport_univ])
  rwa [← compl_eq_univ_sdiff, ← compl_eq_univ_sdiff] at h1

/-- The edges of a fork are no trunks. -/
theorem not_isTrunk : ¬ WRT.IsTrunk G loop h₁.1 := by
  rintro ⟨U, hU, -, hu⟩
  have h1 := (hU h₂.1).2 hf.fst_ne.1.symm
  rw [iff_ends G _ h₂.1 h₂.2, hf.ends_right] at h1
  refine (hU h₁.1).1 ?_ rfl
  rw [iff_ends G _ h₁.1 h₁.2, hf.ends_left]
  exact iff_of_false (fun h => hu _ hf.right (h1.1 h)) (hu _ hf.left)

end IsFork

/-- The banded graph `G'` has the incidences of `G` **without a fork**: without the univalent
vertices and the edges of the half-edges `h₁`, `h₂`, at the vertex of `h₃`.  The others are numbered
by `f` and `k`. -/
structure IsForkCut (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (h₁ h₂ : Fin nE × Bool) (G' : Skein.StripGraph F nV' nE') (loop' : Fin g → Fin nE')
    (f : Fin nV' ↪ Fin nV) (k : Fin nE' ↪ Fin nE) : Prop where
  /-- The edges have the same ends. -/
  ends : ∀ e b, f (G'.ends e b) = G.ends (k e) b
  /-- The loops are the same. -/
  loops : ∀ i, k (loop' i) = loop i
  /-- Two vertices are missing. -/
  vertices : range f = {G.ends h₁.1 !h₁.2, G.ends h₂.1 !h₂.2}ᶜ
  /-- Two edges are missing. -/
  edges : range k = {h₁.1, h₂.1}ᶜ

/-- Every set of numbers below `n` can be numbered. -/
theorem exists_embedding_range {n : ℕ} (s : Set (Fin n)) : ∃ m, ∃ f : Fin m ↪ Fin n, range f = s :=
  ⟨_, (s.toFinite.toFinset.orderEmbOfFin rfl).toEmbedding, by simp⟩

/-- What is left without a fork can be numbered. -/
theorem IsFork.exists_numbering (hf : IsFork G h₁ h₂ h₃)
    (hl : ∀ i, G.ends (loop i) false = G.ends (loop i) true) :
    ∃ (nV' nE' : ℕ) (f : Fin nV' ↪ Fin nV) (k : Fin nE' ↪ Fin nE) (ends : Fin nE' → Bool → Fin nV')
      (loop' : Fin g → Fin nE'), (∀ e b, f (ends e b) = G.ends (k e) b) ∧
      (∀ i, k (loop' i) = loop i) ∧ range f = {G.ends h₁.1 !h₁.2, G.ends h₂.1 !h₂.2}ᶜ ∧
      range k = {h₁.1, h₂.1}ᶜ := by
  obtain ⟨nV', f, hf'⟩ := exists_embedding_range {G.ends h₁.1 !h₁.2, G.ends h₂.1 !h₂.2}ᶜ
  obtain ⟨nE', k, hk⟩ := exists_embedding_range {h₁.1, h₂.1}ᶜ
  have hmem : ∀ e b, ∃ v, f v = G.ends (k e) b := fun e b => by
    have h1 : k e ∉ ({h₁.1, h₂.1} : Set (Fin nE)) := hk.subset ⟨e, rfl⟩
    show _ ∈ range f
    rw [hf']
    rintro (h | h)
    · exact h1 (Or.inl (congrArg Prod.fst
        (eq_of_card_eq_one (h := (h₁.1, !h₁.2)) (h' := (k e, b)) hf.left h)))
    · exact h1 (Or.inr (congrArg Prod.fst
        (eq_of_card_eq_one (h := (h₂.1, !h₂.2)) (h' := (k e, b)) hf.right h)))
  have hloop : ∀ i, ∃ e, k e = loop i := fun i => by
    show _ ∈ range k
    rw [hk]
    have key : ∀ {h : Fin nE × Bool}, G.ends h.1 h.2 ≠ G.ends h.1 (!h.2) → loop i ≠ h.1 := by
      rintro ⟨_, b⟩ h rfl
      cases b
      exacts [h (hl i), h (hl i).symm]
    rintro (h | h)
    exacts [key hf.fst_ne.2.2 h, key hf.symm.fst_ne.2.2 h]
  choose d hd using hmem
  choose loop' hloop' using hloop
  exact ⟨nV', nE', f, k, d, loop', hd, hloop', hf', hk⟩

namespace IsForkCut

variable {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'} {f : Fin nV' ↪ Fin nV}
  {k : Fin nE' ↪ Fin nE} (hc : IsForkCut G loop h₁ h₂ G' loop' f k) (hf : IsFork G h₁ h₂ h₃)

include hc

/-- The edges left are those that are not cut off. -/
theorem apply_ne (e : Fin nE') : k e ≠ h₁.1 ∧ k e ≠ h₂.1 := by
  simpa using hc.edges.subset ⟨e, rfl⟩

theorem exists_apply_eq {e : Fin nE} (h : e ≠ h₁.1) (h' : e ≠ h₂.1) : ∃ e', k e' = e :=
  hc.edges.superset (by simp [h, h'])

theorem exists_vertex_eq {v : Fin nV} (h : v ≠ G.ends h₁.1 !h₁.2) (h' : v ≠ G.ends h₂.1 !h₂.2) :
    ∃ v', f v' = v :=
  hc.vertices.superset (by simp [h, h'])

/-- The half-edges at a vertex of the part. -/
theorem mem_halfEdges {w : Fin nV'} {h : Fin nE' × Bool} :
    h ∈ G'.halfEdges w ↔ (k h.1, h.2) ∈ G.halfEdges (f w) := by
  simp [Skein.StripGraph.halfEdges, ← hc.ends]

include hf

theorem exists_vertex : ∃ w, f w = G.ends h₃.1 h₃.2 := by
  refine hc.exists_vertex_eq (fun h => ?_) fun h => ?_
  · have := hf.card
    rw [h, hf.left] at this
    omega
  · have := hf.card
    rw [h, hf.right] at this
    omega

theorem exists_edge : ∃ e, k e = h₃.1 :=
  hc.exists_apply_eq hf.fst_ne.2.1.symm hf.symm.fst_ne.2.1.symm

/-- Away from the fork the half-edges are the same. -/
theorem map_halfEdges {w : Fin nV'} (hw : f w ≠ G.ends h₃.1 h₃.2) :
    (G'.halfEdges w).map (k.prodMap (.refl Bool)) = G.halfEdges (f w) := by
  have key : ∀ {h : Fin nE × Bool} {b}, G.ends h.1 h.2 = G.ends h₃.1 h₃.2 →
      f w ≠ G.ends h.1 (!h.2) → G.ends h.1 b ≠ f w := by
    intro h b h1 h2 h3
    rcases Bool.eq_or_eq_not b h.2 with rfl | rfl
    exacts [hw (h3.symm.trans h1), h2 h3.symm]
  have hvert : f w ≠ G.ends h₁.1 (!h₁.2) ∧ f w ≠ G.ends h₂.1 (!h₂.2) := by
    simpa using hc.vertices.subset ⟨w, rfl⟩
  ext ⟨e, b⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨h, hh, heb⟩
    rw [← heb]
    exact hc.mem_halfEdges.1 hh
  · intro h
    have h1 := (Finset.mem_filter.1 h).2
    obtain ⟨e', rfl⟩ := hc.exists_apply_eq (e := e)
      (fun h2 => key (b := b) hf.ends_left hvert.1 (h2 ▸ h1))
      (fun h2 => key (b := b) hf.ends_right hvert.2 (h2 ▸ h1))
    exact ⟨(e', b), hc.mem_halfEdges.2 h, rfl⟩

/-- At the fork one half-edge is left. -/
theorem halfEdges_eq {w : Fin nV'} (hw : f w = G.ends h₃.1 h₃.2) {e : Fin nE'} (he : k e = h₃.1) :
    G'.halfEdges w = {(e, h₃.2)} := by
  ext ⟨e', b⟩
  rw [hc.mem_halfEdges, hw, hf.eq]
  have h1 := hc.apply_ne e'
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, ← he, k.injective.eq_iff]
  tauto

/-- The valences are the same away from the fork. -/
theorem card_halfEdges {w : Fin nV'} (hw : f w ≠ G.ends h₃.1 h₃.2) :
    (G'.halfEdges w).card = (G.halfEdges (f w)).card := by
  rw [← hc.map_halfEdges hf hw, Finset.card_map]

/-- Trunks of the part are trunks. -/
theorem isTrunk_iff (e : Fin nE') : WRT.IsTrunk G' loop' e ↔ WRT.IsTrunk G loop (k e) := by
  obtain ⟨w, hw⟩ := hc.exists_vertex hf
  constructor
  · rintro ⟨U, hU, hl, hu⟩
    have hends : ∀ e' b, G.ends (k e') b ∈ f '' U ↔ G'.ends e' b ∈ U := fun e' b => by
      rw [← hc.ends, f.injective.mem_set_image]
    have hwU : G.ends h₃.1 h₃.2 ∉ f '' U := fun h => by
      obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
      refine hu w ?_ (f.injective.mem_set_image.1 (hw ▸ h))
      rw [hc.halfEdges_eq hf hw he₃, Finset.card_singleton]
    have hcut : ∀ v ∈ f '' U, v ≠ G.ends h₁.1 (!h₁.2) ∧ v ≠ G.ends h₂.1 (!h₂.2) := by
      rintro _ ⟨v, -, rfl⟩
      simpa using hc.vertices.subset ⟨v, rfl⟩
    refine ⟨f '' U, fun e' => ?_, fun i => ?_, fun v hv => ?_⟩
    · by_cases h1 : e' = h₁.1
      · subst h1
        refine iff_of_true ?_ (hc.apply_ne e).1.symm
        rw [iff_ends G _ h₁.1 h₁.2, hf.ends_left]
        exact iff_of_false hwU fun h => (hcut _ h).1 rfl
      by_cases h2 : e' = h₂.1
      · subst h2
        refine iff_of_true ?_ (hc.apply_ne e).2.symm
        rw [iff_ends G _ h₂.1 h₂.2, hf.ends_right]
        exact iff_of_false hwU fun h => (hcut _ h).2 rfl
      obtain ⟨e', rfl⟩ := hc.exists_apply_eq h1 h2
      rw [hends, hends, hU, k.injective.ne_iff]
    · rw [← hc.loops, hends]
      exact hl i
    · rintro ⟨v, hvU, rfl⟩
      by_cases h : f v = G.ends h₃.1 h₃.2
      · exact hwU (h ▸ mem_image_of_mem f hvU)
      · exact hu v ((hc.card_halfEdges hf h).trans hv) hvU
  · rintro ⟨U, hU, hl, hu⟩
    refine ⟨f ⁻¹' U, fun e' => ?_, fun i => ?_, fun v hv => ?_⟩
    · rw [mem_preimage, mem_preimage, hc.ends, hc.ends, hU, k.injective.ne_iff]
    · rw [mem_preimage, hc.ends, hc.loops]
      exact hl i
    · by_cases h : f v = G.ends h₃.1 h₃.2
      · have h1 := (hU h₁.1).2 (hc.apply_ne e).1.symm
        rw [iff_ends G _ h₁.1 h₁.2, hf.ends_left] at h1
        rw [mem_preimage, h, h1]
        exact hu _ hf.left
      · exact hu _ ((hc.card_halfEdges hf h).symm.trans hv)

/-- The vertex of the fork is univalent in the part, and the others keep their valence. -/
theorem card_halfEdges_eq (hv : ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1)
    (w : Fin nV') : (G'.halfEdges w).card = 3 ∨ (G'.halfEdges w).card = 1 := by
  by_cases h : f w = G.ends h₃.1 h₃.2
  · obtain ⟨e, he⟩ := hc.exists_edge hf
    exact Or.inr (by rw [hc.halfEdges_eq hf h he, Finset.card_singleton])
  · rw [hc.card_halfEdges hf h]
    exact hv _

/-- **A lollipop tree without a fork is a lollipop tree.** -/
theorem isGraphLikeTree (hr' : Topology.IsDeformationRetract G'.support)
    (hG : IsGraphLikeTree G loop) : IsGraphLikeTree G' loop' := by
  rcases hG with ⟨hF, -, hl, he, hs, ht⟩ | ⟨rfl, hF, -, hv⟩
  · have hv := (hs.resolve_left fun h => hf.fst_ne.1 (by
      obtain ⟨-, -, rfl⟩ := h
      exact Subsingleton.elim _ _)).2
    have hloop : loop = k ∘ loop' := funext fun i => (hc.loops i).symm
    obtain ⟨w, hw⟩ := hc.exists_vertex hf
    obtain ⟨e, hek⟩ := hc.exists_edge hf
    have hw1 : (G'.halfEdges w).card = 1 := by rw [hc.halfEdges_eq hf hw hek, Finset.card_singleton]
    refine Or.inl ⟨hF, hr', (hloop ▸ hl).of_comp, fun e' => ?_,
      Or.inr ⟨Or.inr ⟨w, hw1⟩, hc.card_halfEdges_eq hf hv⟩, fun _ => ?_⟩
    · rw [← f.injective.eq_iff, hc.ends, hc.ends, he, hloop, range_comp,
        k.injective.mem_set_image]
    · obtain ⟨t, h⟩ := ht ⟨_, hf.left⟩
      obtain ⟨t, rfl⟩ := hc.exists_apply_eq (fun h' => hf.not_isTrunk (loop := loop) (h' ▸ h))
        fun h' => hf.symm.not_isTrunk (loop := loop) (h' ▸ h)
      exact ⟨t, (hc.isTrunk_iff hf t).2 h⟩
  · refine Or.inr ⟨rfl, hF, hr',
      Or.inr (hc.card_halfEdges_eq hf (hv.resolve_left fun h => ?_))⟩
    obtain ⟨-, rfl⟩ := h
    exact h₁.1.elim0

end IsForkCut

end FurtherTheorems.GraphLikeBasis
