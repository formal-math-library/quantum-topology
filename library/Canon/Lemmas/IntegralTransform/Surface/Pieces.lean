import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.ExtendedSimplex

/-!
# The pieces of a cut family of bordisms

Let `p` be a simplex of the spaces of tuples of bordisms cut in one direction, with intervals
`I_0 ≤ ⋯ ≤ I_k`. Its piece from `i` to `j` is the part of the union of its entries over the open
intervals from the left end of `I_i` to the right end of `I_j`. Two adjacent pieces overlap in
the piece over their common interval and cover the piece from the first cut to the last, and the
pieces are strictly compatible with the simplicial structure and with disjoint unions. So a cut
family gives a diagram of spaces indexed by the pairs `i ≤ j`.

## Main definitions

* `IntegralTransform.Surface.slab I i j`: the family of open intervals from `I_i` to `I_j`.
* `IntegralTransform.Surface.piece p S i j`: the part of the entries in `S` over that family.

## Main results

* `IntegralTransform.Surface.slab_inter`, `IntegralTransform.Surface.slab_union`: adjacent
  families of intervals.
* `IntegralTransform.Surface.piece_reindex`, `IntegralTransform.Surface.piece_spatial`,
  `IntegralTransform.Surface.piece_gamma`: compatibility with the structure maps.
-/

open HigherBord

namespace IntegralTransform.Surface

variable {n m k k' l l' : ℕ}

/-- The family of open intervals from the left end of the `i`-th interval to the right end of
the `j`-th. -/
def slab (I : IntSimplex k l) (i j : Fin (k + 1)) : Set ((Fin 1 → ℝ) × ExtSimplex l) :=
  {q | I.a i q.2 < q.1 0 ∧ q.1 0 < I.b j q.2}

/-- A family of open intervals is open. -/
theorem isOpen_slab (I : IntSimplex k l) (i j : Fin (k + 1)) : IsOpen (slab I i j) := by
  obtain ⟨A, hA, hAI⟩ := I.smooth_a i
  obtain ⟨B, hB, hBI⟩ := I.smooth_b j
  exact (isOpen_lt (((hA.continuous.comp continuous_subtype_val).congr hAI).comp continuous_snd)
    ((continuous_apply 0).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply 0).comp continuous_fst)
        (((hB.continuous.comp continuous_subtype_val).congr hBI).comp continuous_snd))

/-- Adjacent families of intervals overlap over the common interval. -/
theorem slab_inter (I : IntSimplex k l) {i j j' : Fin (k + 1)} (h : i ≤ j) (h' : j ≤ j') :
    slab I i j ∩ slab I j j' = slab I j j := by
  ext q
  exact ⟨fun hq => ⟨hq.2.1, hq.1.2⟩, fun hq =>
    ⟨⟨(I.a_mono i j h q.2).trans_lt hq.1, hq.2⟩,
      ⟨hq.1, hq.2.trans_le (I.b_mono j j' h' q.2)⟩⟩⟩

/-- Adjacent families of intervals cover the family from the first to the last. -/
theorem slab_union (I : IntSimplex k l) {i j j' : Fin (k + 1)} (h : i ≤ j) (h' : j ≤ j') :
    slab I i j ∪ slab I j j' = slab I i j' := by
  ext q
  refine ⟨?_, fun hq => ?_⟩
  · rintro (hq | hq)
    · exact ⟨hq.1, hq.2.trans_le (I.b_mono j j' h' q.2)⟩
    · exact ⟨(I.a_mono i j h q.2).trans_lt hq.1, hq.2⟩
  · by_cases hb : q.1 0 < I.b j q.2
    · exact .inl ⟨hq.1, hb⟩
    · exact .inr ⟨(I.lt j q.2).trans_le (not_lt.1 hb), hq.2⟩

/-- A larger pair of cuts gives a larger family of intervals. -/
theorem slab_mono (I : IntSimplex k l) {i i' j j' : Fin (k + 1)} (h : i' ≤ i) (h' : j ≤ j') :
    slab I i j ⊆ slab I i' j' :=
  fun q hq => ⟨(I.a_mono i' i h q.2).trans_lt hq.1, hq.2.trans_le (I.b_mono j j' h' q.2)⟩

variable {K : Fin 1 → ℕ}

/-- The part of the entries in `S` of a tuple of bordisms over the intervals from `i` to `j`. -/
def piece (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) (i j : Fin (K 0 + 1)) :
    Set (TotalInf 1 l) :=
  (⋃ β ∈ S, p.1.2 β) ∩ Prod.snd ⁻¹' slab (p.1.1 0) i j

/-- Adjacent pieces overlap in the piece of the common interval. -/
theorem piece_inter (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) {i j j' : Fin (K 0 + 1)}
    (h : i ≤ j) (h' : j ≤ j') : piece p S i j ∩ piece p S j j' = piece p S j j := by
  rw [piece, piece, piece, Set.inter_inter_inter_comm, Set.inter_self, ← Set.preimage_inter,
    slab_inter _ h h']

/-- Adjacent pieces cover the piece from the first cut to the last. -/
theorem piece_union (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) {i j j' : Fin (K 0 + 1)}
    (h : i ≤ j) (h' : j ≤ j') : piece p S i j ∪ piece p S j j' = piece p S i j' := by
  rw [piece, piece, piece, ← Set.inter_union_distrib_left, ← Set.preimage_union,
    slab_union _ h h']

/-- A larger pair of cuts gives a larger piece. -/
theorem piece_mono (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i i' j j' : Fin (K 0 + 1)} (h : i' ≤ i) (h' : j ≤ j') : piece p S i j ⊆ piece p S i' j' :=
  Set.inter_subset_inter_right _ (Set.preimage_mono (slab_mono _ h h'))

/-- A piece is open in any part of the tuple that contains it. -/
theorem isOpen_piece_preimage (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {T : Set (TotalInf 1 l)} (hT : T ⊆ ⋃ β ∈ S, p.1.2 β) (i j : Fin (K 0 + 1)) :
    IsOpen (Subtype.val ⁻¹' piece p S i j : Set T) := by
  have e : (Subtype.val ⁻¹' piece p S i j : Set T) =
      Subtype.val ⁻¹' (Prod.snd ⁻¹' slab (p.1.1 0) i j) :=
    Set.ext fun x => ⟨And.right, fun hx => ⟨hT x.2, hx⟩⟩
  rw [e]
  exact (((isOpen_slab _ i j).preimage continuous_snd).preimage continuous_subtype_val)

/-- Pieces of selected cuts are pieces of the cuts selected. -/
theorem piece_reindex {K' : Fin 1 → ℕ} (g : ∀ i : Fin 1, Fin (K' i + 1) →o Fin (K i + 1))
    (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) (i j : Fin (K' 0 + 1)) :
    piece (p.reindex g) S i j = piece p S (g 0 i) (g 0 j) := by
  ext x
  simp only [piece, StablePBordTuple.reindex, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
    Set.mem_preimage]
  refine ⟨fun ⟨⟨β, hβ, hx, _⟩, hs⟩ => ⟨⟨β, hβ, hx⟩, hs⟩,
    fun ⟨⟨β, hβ, hx⟩, hs⟩ => ⟨⟨β, hβ, hx, fun a => ?_⟩, hs⟩⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _
  exact ⟨((p.1.1 0).a_mono _ _ ((g 0).monotone (Fin.zero_le i)) _).trans_lt hs.1,
    hs.2.trans_le ((p.1.1 0).b_mono _ _ ((g 0).monotone (Fin.le_last j)) _)⟩

/-- Pieces of a family pulled back along a map of extended simplices are the preimages. -/
theorem piece_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : StablePBordTuple n 1 m K l)
    (S : Set (Fin m)) (i j : Fin (K 0 + 1)) :
    piece (p.spatial f) S i j = TotalInf.map f ⁻¹' piece p S i j := by
  ext x
  simp only [piece, StablePBordTuple.spatial, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
    Set.mem_preimage]
  rfl

/-- Pieces of the union of entries along a pointed map are pieces of the entries joined. -/
theorem piece_gamma {m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (p : StablePBordTuple n 1 m K l)
    (S : Set (Fin m')) (i j : Fin (K 0 + 1)) :
    piece (p.gamma f) S i j = piece p {β | ∃ γ ∈ S, f β.succ = γ.succ} i j := by
  ext x
  simp only [piece, StablePBordTuple.gamma, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
    Set.mem_preimage, Set.mem_ofPred_eq]
  exact and_congr_left fun _ => ⟨fun ⟨γ, hγ, β, hβ, hx⟩ => ⟨β, ⟨γ, hγ, hβ⟩, hx⟩,
    fun ⟨β, ⟨γ, hγ, hβ⟩, hx⟩ => ⟨γ, hγ, β, hβ, hx⟩⟩

/-- Pieces of disjoint sets of entries are disjoint. -/
theorem disjoint_piece (p : StablePBordTuple n 1 m K l) {S S' : Set (Fin m)} (h : Disjoint S S')
    (i j i' j' : Fin (K 0 + 1)) : Disjoint (piece p S i j) (piece p S' i' j') := by
  refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
  exact Set.disjoint_iUnion₂_left.2 fun β hβ => Set.disjoint_iUnion₂_right.2 fun β' hβ' =>
    p.2.2 fun e => h.ne_of_mem hβ hβ' e

end IntegralTransform.Surface
