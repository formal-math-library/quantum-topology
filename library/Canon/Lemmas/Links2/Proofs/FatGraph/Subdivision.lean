/-
The subdivision of the source of a fat map, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.Subgraph
import Canon.Lemmas.Links2.Proofs.GraphHomology.Faces
import Canon.Lemmas.Surface.FatGraph.Subdivide
import Canon.Published2.FatGraph.Subdivision
import Canon.Published2.Graph.Iso

/-!
# Subdivisions of fat graphs

The proofs on mapping classes subdivide the source of a fat map into the strands of the map.  This
is the official subdivision of the fat graph along the official map of graphs.

The theorem of agreement is `Published2.Links.FatSubdivision.next_eq`.  It compares all the data of
the two subdivisions at once: the cyclic order of the strands, their reversal, their ends, and the
marks.  In other words, the two are isomorphic (`subdivisionIso`), and each of them determines the
other (`subdivision_agreement`).

## Main results

* `Published2.Links.FatSubdivision.next_eq`: the agreement, for each strand.
* `Published2.Links.FatSubdivision.subdivisionIso`: the two subdivisions are isomorphic fat graphs.
* `Published2.Links.FatSubdivision.subdivision_agreement`: a fat graph on the strands is the
  subdivision of the proofs exactly if it is the official one, with the old marked vertices.
-/

open Equiv.Perm

noncomputable section

namespace Published2.Links.FatSubdivision

open FatGraphMap Links.GraphHomology

variable {G H : Surface.FatGraph} (g : Surface.FatGraph.FatMap G H)

/-- The official subdivision of the source of a fat map. -/
abbrev official : FatGraph (graphMap g.toWalkMap).SubdivisionVertex
    (graphMap g.toWalkMap).Strand :=
  FatGraph.subdivision (fatGraph G) (graphMap g.toWalkMap) g.word_ne_nil

/-- The cyclic order of the strands at the vertices agrees. -/
theorem next_strandEquiv (s : g.Strands) :
    (official g).next (strandEquiv g.toWalkMap s) =
      strandEquiv g.toWalkMap ((fatGraph g.subdivision).next s) := by
  have hs := s.2.2
  have hl := g.length_word_reverse s.1
  have hl' := g.length_word_reverse (G.τ s.1)
  change _ = strandEquiv g.toWalkMap (g.strandRev (g.strandStep G.σ (g.strandRev s)))
  by_cases h : (s.2 : ℕ) + 1 < (g.word s.1).length
  · have h0 : ((g.strandRev s).2 : ℕ) ≠ 0 := by
      simp only [Surface.FatGraph.FatMap.strandRev]
      omega
    rw [show g.strandStep G.σ (g.strandRev s) = g.strandCross (g.strandRev s) h0 from dif_neg h0]
    refine (dif_pos h).trans (GraphMap.Strand.ext (congrArg G.τ (G.τ_τ s.1)).symm ?_)
    change (g.word s.1).length - 1 - (s.2 + 1) = (g.word (G.τ (G.τ s.1))).length - 1 -
      ((g.word (G.τ s.1)).length - ((g.word s.1).length - 1 - s.2))
    omega
  · have h0 : ((g.strandRev s).2 : ℕ) = 0 := by
      simp only [Surface.FatGraph.FatMap.strandRev]
      omega
    rw [show g.strandStep G.σ (g.strandRev s) = g.first (G.σ (g.strandRev s).1) from dif_pos h0]
    refine (dif_neg h).trans (GraphMap.Strand.ext rfl ?_)
    change (g.word (G.τ (G.σ (G.τ s.1)))).length - 1 = (g.word (G.σ (G.τ s.1))).length - 1 - 0
    rw [g.length_word_reverse, Nat.sub_zero]

/-- The vertices agree: the cycles of the rotation of the strands at their tails are the
vertices of the official subdivision. -/
def vertexEquiv : Quotient (SameCycle.setoid g.subdivision.σ) ≃
    (graphMap g.toWalkMap).SubdivisionVertex :=
  have h (s t : g.Strands) : (official g).source (strandEquiv g.toWalkMap s) =
      (official g).source (strandEquiv g.toWalkMap t) ↔ g.subdivision.σ.SameCycle s t :=
    source_strandEquiv_eq_iff.trans (g.subdivision_sameVertex s t).symm
  Equiv.ofBijective
    (Quotient.lift (fun s : g.Strands => (official g).source (strandEquiv g.toWalkMap s))
      fun s t hst => (h s t).2 hst) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨s⟩ ⟨t⟩ hst
      exact Quotient.sound ((h s t).1 hst)
    · rintro (v | ⟨s, hs⟩)
      · obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
        refine ⟨Quotient.mk _ (g.first d), ?_⟩
        refine ((graphMap g.toWalkMap).source_subdivision_of_eq_zero _ rfl).trans ?_
        exact congrArg Sum.inl (source_graph d)
      · refine ⟨Quotient.mk _ ((strandEquiv g.toWalkMap).symm s), ?_⟩
        exact (graphMap g.toWalkMap).source_subdivision_of_pos s hs

/-- A strand ends at the same vertex in both senses. -/
theorem vertexEquiv_target (s : g.Strands) :
    vertexEquiv g ((fatGraph g.subdivision).target s) =
      (official g).target (strandEquiv g.toWalkMap s) :=
  congrArg (official g).target ((official g).reverse_reverse (strandEquiv g.toWalkMap s))

/-- The marked vertices of the subdivision are the old ones. -/
theorem mem_marked_iff (s : g.Strands) : s ∈ g.subdivision.marked ↔
    vertexEquiv g (Quotient.mk _ s) ∈ Sum.inl '' FatGraph.markedVertices G := by
  change (s.2 : ℕ) = 0 ∧ s.1 ∈ G.marked ↔
    (official g).source (strandEquiv g.toWalkMap s) ∈ Sum.inl '' FatGraph.markedVertices G
  by_cases h : (s.2 : ℕ) = 0
  · have hv : (official g).source (strandEquiv g.toWalkMap s) = .inl (Quotient.mk _ s.1) :=
      ((graphMap g.toWalkMap).source_subdivision_of_eq_zero _ h).trans
        (congrArg Sum.inl (source_graph s.1))
    rw [hv, Sum.inl_injective.mem_set_image, FatGraph.mk_mem_markedVertices]
    exact and_iff_right h
  · have hv := (graphMap g.toWalkMap).source_subdivision_of_pos (strandEquiv g.toWalkMap s)
      (Nat.pos_of_ne_zero h)
    refine iff_of_false (fun h' => h h'.1) ?_
    rintro ⟨v, -, hv'⟩
    exact Sum.inl_ne_inr (hv'.trans hv)

/-- **The subdivision of the proofs and the official one agree in full.**  The bijection of the
strands, and that of the vertices, carry all the data of the subdivision of the proofs to those of
the official subdivision: the cyclic order of the strands at the vertices at which they end, the
reversal of the strands, their ends, and the marked vertices, which are the old ones. -/
theorem next_eq (s : g.Strands) :
    (official g).next (strandEquiv g.toWalkMap s) =
        strandEquiv g.toWalkMap ((fatGraph g.subdivision).next s) ∧
      (official g).reverse (strandEquiv g.toWalkMap s) =
        strandEquiv g.toWalkMap ((fatGraph g.subdivision).reverse s) ∧
      (official g).target (strandEquiv g.toWalkMap s) =
        vertexEquiv g ((fatGraph g.subdivision).target s) ∧
      (vertexEquiv g (Quotient.mk _ s) ∈ Sum.inl '' FatGraph.markedVertices G ↔
        s ∈ g.subdivision.marked) :=
  ⟨next_strandEquiv g s, rfl, (vertexEquiv_target g s).symm, (mem_marked_iff g s).symm⟩

/-- **The subdivisions are isomorphic fat graphs.** -/
def subdivisionIso : FatGraph.Iso (fatGraph g.subdivision) (official g) where
  onVertex := vertexEquiv g
  onEdge := strandEquiv g.toWalkMap
  onEdge_reverse s := (next_eq g s).2.1.symm
  target_onEdge s := (next_eq g s).2.2.1
  onEdge_next s := (next_eq g s).1.symm

/-- The official subdivision has no marked faces, as the fat graphs of the proofs have none. -/
theorem markedPlaquette_official : (official g).markedPlaquette = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro (q | x) h
  · obtain ⟨s, hs, -⟩ := h
    exact hs
  · obtain ⟨v, hv, -⟩ := h
    exact hv

variable {g} {K : Surface.FatGraph} {e : K.Dart ≃ g.Strands}

/-- An isomorphism from a fat graph on the strands onto the official subdivision respects the
reversal of the proofs. -/
theorem apply_τ {φ : FatGraph.Iso (fatGraph K) (official g)}
    (hφ : φ.onEdge = e.trans (strandEquiv g.toWalkMap)) (d : K.Dart) :
    e (K.τ d) = g.subdivision.τ (e d) := by
  refine (strandEquiv g.toWalkMap).injective ?_
  have h := φ.onEdge_reverse d
  rw [hφ] at h
  exact h

/-- Such an isomorphism respects the rotation of the proofs. -/
theorem apply_σ {φ : FatGraph.Iso (fatGraph K) (official g)}
    (hφ : φ.onEdge = e.trans (strandEquiv g.toWalkMap)) (d : K.Dart) :
    e (K.σ d) = g.subdivision.σ (e d) := by
  have h := φ.onEdge_next (K.τ d)
  rw [hφ] at h
  have hn : e (K.τ (K.σ (K.τ (K.τ d)))) =
      g.subdivision.τ (g.subdivision.σ (g.subdivision.τ (e (K.τ d)))) :=
    (strandEquiv g.toWalkMap).injective (h.trans (next_strandEquiv g (e (K.τ d))))
  rw [apply_τ hφ, apply_τ hφ, K.τ_τ, g.subdivision.τ_τ] at hn
  exact Function.Involutive.injective g.subdivision.τ_τ hn

/-- Such an isomorphism takes the marked vertices to the old ones exactly if the marks agree. -/
theorem image_markedVertices_eq_iff {φ : FatGraph.Iso (fatGraph K) (official g)}
    (hφ : φ.onEdge = e.trans (strandEquiv g.toWalkMap)) :
    φ.onVertex '' FatGraph.markedVertices K = Sum.inl '' FatGraph.markedVertices G ↔
      ∀ d, d ∈ K.marked ↔ e d ∈ g.subdivision.marked := by
  have hv (d) : φ.onVertex (Quotient.mk _ d) = vertexEquiv g (Quotient.mk _ (e d)) := by
    have h := φ.target_onEdge (K.τ d)
    rw [hφ] at h
    refine (congrArg (fun a => φ.onVertex (Quotient.mk _ a)) (K.τ_τ d)).symm.trans (h.symm.trans ?_)
    refine (vertexEquiv_target g (e (K.τ d))).symm.trans ?_
    rw [apply_τ hφ]
    exact congrArg (fun a => vertexEquiv g (Quotient.mk _ a)) (g.subdivision.τ_τ (e d))
  rw [← φ.onVertex.eq_preimage_iff_image_eq, Set.ext_iff]
  refine Iff.trans ⟨fun h d => h (Quotient.mk _ d), fun h => Quotient.ind h⟩
    (forall_congr' fun d => ?_)
  rw [Set.mem_preimage, hv, FatGraph.mk_mem_markedVertices, mem_marked_iff]

/-- **Each of the two subdivisions determines the other.**  Let `K` be a fat graph of the proofs,
and let `e` name its darts after the strands of `g`.  Then `K` is the subdivision of the proofs,
with its rotation, reversal and marked vertices, exactly if its official fat graph is the official
subdivision, with the same names of the strands and with the old marked vertices.  For
`K = g.subdivision` the isomorphism is `subdivisionIso g`.  Neither has marked faces
(`markedPlaquette_official`). -/
theorem subdivision_agreement (K : Surface.FatGraph) (e : K.Dart ≃ g.Strands) :
    ((∀ d, e (K.σ d) = g.subdivision.σ (e d)) ∧ (∀ d, e (K.τ d) = g.subdivision.τ (e d)) ∧
        ∀ d, d ∈ K.marked ↔ e d ∈ g.subdivision.marked) ↔
      ∃ φ : FatGraph.Iso (fatGraph K) (official g), φ.onEdge = e.trans (strandEquiv g.toWalkMap) ∧
        φ.onVertex '' FatGraph.markedVertices K = Sum.inl '' FatGraph.markedVertices G := by
  constructor
  · rintro ⟨hσ, hτ, hm⟩
    have hv (a b : K.Dart) : K.σ.SameCycle a b ↔ g.subdivision.σ.SameCycle (e a) (e b) := by
      have h : g.subdivision.σ = e.permCongrHom K.σ := Equiv.ext fun s => by
        obtain ⟨d, rfl⟩ := e.surjective s
        exact (hσ d).symm.trans (congrArg (fun d => e (K.σ d)) (e.symm_apply_apply d).symm)
      refine exists_congr fun n => ?_
      rw [h, ← map_zpow, ← e.apply_eq_iff_eq]
      exact iff_of_eq (congrArg (fun c => e ((K.σ ^ n) c) = e b) (e.symm_apply_apply a).symm)
    let φ : FatGraph.Iso (fatGraph K) (official g) :=
      { onVertex := (Quotient.congr e hv).trans (vertexEquiv g)
        onEdge := e.trans (strandEquiv g.toWalkMap)
        onEdge_reverse := fun d => congrArg (strandEquiv g.toWalkMap) (hτ d)
        target_onEdge := fun d => (vertexEquiv_target g (e d)).symm.trans
          (congrArg (fun s => vertexEquiv g (Quotient.mk _ s)) (hτ d).symm)
        onEdge_next := fun d => Eq.trans (congrArg (strandEquiv g.toWalkMap) (by
          change e (K.τ (K.σ (K.τ d))) = g.subdivision.τ (g.subdivision.σ (g.subdivision.τ (e d)))
          rw [hτ, hσ, hτ])) (next_strandEquiv g (e d)).symm }
    exact ⟨φ, rfl, (image_markedVertices_eq_iff rfl).2 hm⟩
  · rintro ⟨φ, hφ, hm⟩
    exact ⟨apply_σ hφ, apply_τ hφ, (image_markedVertices_eq_iff hφ).1 hm⟩

end Published2.Links.FatSubdivision
