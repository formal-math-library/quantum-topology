import Canon.Lemmas.Graph.Classed.Models
import Canon.Lemmas.Graph.EdgeListRelabel

/-!
# The two-weight sum of an edge list

For a list of edges on the vertices `Fin n`, two parameters `c`, `d` and a pair of weights for
every position of the list, the two-weight sum is the sum over the sets `A` of positions of the
product of the first weights of the positions in `A` and the second weights of the positions
outside `A`, times `d` to the nullity of `A`, times `c` to the number of components of `A` minus
one. It is defined by recursion on the list (`Graph.twoWeightSum`), one edge at a time, with a
labelling of the vertices that records which vertices the edges read so far have joined.

## Main statements

* `Graph.twoWeightSum_id`: the recursion computes the sum over the sets of positions.
* `Graph.twoWeightSum_id_eq_tutteSum`: the sum is `c ^ (k - 1)` times the Tutte sum
  `Graph.tutteSum` at `(c + 1, d + 1)` with the same weights, `k` the number of components.
-/

namespace Graph

open Finset

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The number of the pairs of a list that join two equal labels at the moment they are merged,
starting from the labelling `l`: the pairs that close a cycle. -/
def cycleCount {α : Type*} [DecidableEq α] (l : α → α) : List (α × α) → ℕ
  | [] => 0
  | p :: ps => (if l p.1 = l p.2 then 1 else 0) + cycleCount (mergeLabel l p) ps

/-- Every pair of a list either merges two labels or closes a cycle. -/
theorem mergeCount_add_cycleCount {α : Type*} [DecidableEq α] (l : α → α) (ps : List (α × α)) :
    mergeCount l ps + cycleCount l ps = ps.length := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    rw [mergeCount, cycleCount, List.length_cons, ← ih (mergeLabel l p)]
    split_ifs <;> omega

/-- The sum over the edges of a list, each either present with the first weight or absent with
the second weight of its position, of `d` to the number of present edges that close a cycle
times `c` to the number of labels left minus one, by recursion on the list: the labelling `l`
records which vertices the present edges read so far have joined. -/
def twoWeightSum (c d : K) : List (Fin n × Fin n) → (ℕ → K × K) → (Fin n → Fin n) → K
  | [], _, l => c ^ ((univ.image l).card - 1)
  | p :: es, w, l =>
      (w 0).2 * twoWeightSum c d es (fun k => w (k + 1)) l +
        (w 0).1 * ((if l p.1 = l p.2 then d else 1) *
          twoWeightSum c d es (fun k => w (k + 1)) (mergeLabel l p))

/-- A sum over the sets of elements of `Fin (L + 1)` splits by whether the set contains `0`. -/
theorem sum_finset_fin_succ {M : Type*} [AddCommMonoid M] {L : ℕ}
    (F : Finset (Fin (L + 1)) → M) :
    ∑ A, F A = ∑ A : Finset (Fin L), F (A.map (Fin.succEmb L)) +
      ∑ A : Finset (Fin L), F (insert 0 (A.map (Fin.succEmb L))) := by
  have h0 : (0 : Fin (L + 1)) ∉ (univ : Finset (Fin L)).map (Fin.succEmb L) := by
    simp [Fin.succ_ne_zero]
  have key : ∀ G : Finset (Fin (L + 1)) → M,
      ∑ t ∈ ((univ : Finset (Fin L)).map (Fin.succEmb L)).powerset, G t =
        ∑ A : Finset (Fin L), G (A.map (Fin.succEmb L)) := by
    intro G
    refine (sum_bij (fun A _ => A.map (Fin.succEmb L)) ?_ ?_ ?_ ?_).symm
    · intro A _
      exact mem_powerset.mpr (map_subset_map.mpr (subset_univ A))
    · intro A _ B _ h
      exact map_injective _ h
    · intro t ht
      obtain ⟨u, -, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
      exact ⟨u, mem_univ u, rfl⟩
    · intro A _
      rfl
  have hu : (univ : Finset (Fin (L + 1))) = insert 0 (univ.map (Fin.succEmb L)) := by
    ext i
    simp only [mem_univ, mem_insert, mem_map, true_and, Fin.coe_succEmb, true_iff]
    exact (Fin.eq_zero_or_eq_succ i).imp id fun ⟨j, hj⟩ => ⟨j, hj.symm⟩
  rw [← powerset_univ, hu, sum_powerset_insert h0, key, key]

/-- Selecting from a list with one more pair in front, at positions that avoid the new pair. -/
theorem edgeListSelect_cons_map (p : Fin n × Fin n) (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) :
    edgeListSelect (p :: es) (A.map (Fin.succEmb es.length)) = edgeListSelect es A := by
  unfold edgeListSelect
  change ((List.finRange (es.length + 1)).filter _).map _ = _
  rw [List.finRange_succ, List.filter_cons_of_neg (by simp [Fin.succ_ne_zero]), List.filter_map,
    List.map_map]
  congr 1
  refine List.filter_congr fun i _ => ?_
  simp

/-- Selecting from a list with one more pair in front, the new pair included. -/
theorem edgeListSelect_cons_insert (p : Fin n × Fin n) (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) :
    edgeListSelect (p :: es) (insert 0 (A.map (Fin.succEmb es.length))) =
      p :: edgeListSelect es A := by
  unfold edgeListSelect
  change ((List.finRange (es.length + 1)).filter _).map _ = _
  rw [List.finRange_succ, List.filter_cons_of_pos (by simp), List.filter_map, List.map_cons,
    List.map_map]
  congr 1
  congr 1
  refine List.filter_congr fun i _ => ?_
  simp [Fin.succ_ne_zero]

/-- The complement of a set of successors. -/
theorem compl_map_succEmb {L : ℕ} (A : Finset (Fin L)) :
    (A.map (Fin.succEmb L))ᶜ = insert 0 (Aᶜ.map (Fin.succEmb L)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.succ_ne_zero]

/-- The complement of a set of successors together with `0`. -/
theorem compl_insert_zero_map_succEmb {L : ℕ} (A : Finset (Fin L)) :
    (insert 0 (A.map (Fin.succEmb L)))ᶜ = Aᶜ.map (Fin.succEmb L) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.succ_ne_zero]

/-- **The two-weight sum over the sets of positions.** The recursive sum `twoWeightSum` is the
sum over the sets `A` of positions of the list of the product of the first weights of the
positions in `A` and of the second weights of the positions outside `A`, times `d` to the
number of pairs at `A` that close a cycle, times `c` to the number of labels left after merging
along the pairs at `A`, minus one. -/
theorem twoWeightSum_eq_sum (c d : K) (es : List (Fin n × Fin n)) (w : ℕ → K × K)
    (l : Fin n → Fin n) :
    twoWeightSum c d es w l = ∑ A : Finset (Fin es.length),
      ((∏ i ∈ A, (w i).1) * ∏ i ∈ Aᶜ, (w i).2) *
        (d ^ cycleCount l (edgeListSelect es A) *
          c ^ ((univ.image ((edgeListSelect es A).foldl mergeLabel l)).card - 1)) := by
  induction es generalizing w l with
  | nil =>
    have hu : (univ : Finset (Finset (Fin ([] : List (Fin n × Fin n)).length))) = {∅} := by
      ext A
      simp only [mem_univ, mem_singleton, true_iff]
      exact @eq_empty_of_isEmpty (Fin 0) _ A
    rw [twoWeightSum, hu, sum_singleton]
    simp [edgeListSelect, cycleCount]
  | cons p es ih =>
    rw [twoWeightSum, ih, ih]
    change _ = ∑ A : Finset (Fin (es.length + 1)), _
    rw [sum_finset_fin_succ, mul_sum, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun A _ => ?_
      rw [edgeListSelect_cons_map, compl_map_succEmb, prod_insert (by simp [Fin.succ_ne_zero]),
        prod_map, prod_map]
      simp only [Fin.coe_succEmb, Fin.val_succ, Fin.val_zero]
      ring
    · refine sum_congr rfl fun A _ => ?_
      rw [edgeListSelect_cons_insert, compl_insert_zero_map_succEmb,
        prod_insert (by simp [Fin.succ_ne_zero]), prod_map, prod_map, List.foldl_cons, cycleCount]
      simp only [Fin.coe_succEmb, Fin.val_succ, Fin.val_zero]
      split_ifs
      · rw [pow_add, pow_one]
        ring
      · rw [zero_add]
        ring

/-- The number of pairs selected at a set of positions is the number of the positions. -/
theorem length_edgeListSelect (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    (edgeListSelect es A).length = A.card := by
  unfold edgeListSelect
  rw [List.length_map]
  have hnd : ((List.finRange es.length).filter (· ∈ A)).Nodup :=
    (List.nodup_finRange es.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

/-- The two-weight sum from the labelling by the vertices themselves, through the number of
components of the sets of edges. -/
theorem twoWeightSum_id (c d : K) (es : List (Fin n × Fin n)) (w : ℕ → K × K) :
    twoWeightSum c d es w id = ∑ A : Finset (Fin es.length),
      c ^ (edgeListComponents es A - 1) * d ^ (A.card + edgeListComponents es A - n) *
        ((∏ i ∈ A, (w i).1) * ∏ i ∈ Aᶜ, (w i).2) := by
  rw [twoWeightSum_eq_sum]
  refine sum_congr rfl fun A _ => ?_
  have h1 := sub_edgeListComponents_eq_mergeCount es A
  have h2 := mergeCount_add_cycleCount id (edgeListSelect es A)
  have h3 := length_edgeListSelect es A
  have h4 := edgeListComponents_le es A
  have h5 : cycleCount id (edgeListSelect es A) = A.card + edgeListComponents es A - n := by
    omega
  have h6 : (univ.image ((edgeListSelect es A).foldl mergeLabel id)).card =
      edgeListComponents es A := rfl
  rw [h5, h6]
  ring

/-- **The two-weight sum is the Tutte sum.** For an edge list on `n ≥ 1` vertices with `k`
components, the two-weight sum at `(c, d)` is `c ^ (k - 1)` times the Tutte sum at
`(c + 1, d + 1)` with the same pairs of weights. -/
theorem twoWeightSum_id_eq_tutteSum {R : Type*} [CommRing R] [NeZero n] (c d : R)
    (es : List (Fin n × Fin n)) (w : ℕ → R × R) :
    twoWeightSum c d es w id =
      c ^ (edgeListComponents es univ - 1) * tutteSum (c + 1) (d + 1) es w := by
  rw [twoWeightSum_id, tutteSum, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have h1 : 0 < edgeListComponents es univ :=
    card_pos.mpr (image_nonempty.mpr univ_nonempty)
  have h2 := edgeListComponents_univ_le es A
  have h3 := edgeListComponents_le es A
  have h4 := edgeListComponents_le es univ
  have e1 : edgeListComponents es A - 1 = edgeListComponents es univ - 1 +
      (n - edgeListComponents es univ - (n - edgeListComponents es A)) := by omega
  have e2 : A.card + edgeListComponents es A - n = A.card - (n - edgeListComponents es A) := by
    omega
  rw [add_sub_cancel_right, add_sub_cancel_right, e1, e2, pow_add]
  ring

end Graph
