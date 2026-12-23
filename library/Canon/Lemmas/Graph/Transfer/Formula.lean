import Canon.Lemmas.Graph.Transfer.Basic
import Canon.Lemmas.Graph.TwoWeightSum

/-!
# The value of a word of letters is the Tutte sum of its multigraph

For a word of letters over a row of sites (`Graph.Transfer.Letter`), the value
`Graph.Transfer.wordValue` of the word on the partition with one block, computed letter by
letter on the partitions of the sites, is a sum over the sets of edges of the multigraph that
the word builds.

## Main statements

* `Graph.Transfer.wordValue_top_eq_twoWeightSum`: the value is the two-weight sum
  `Graph.twoWeightSum` of the edges of the word.
* `Graph.Transfer.wordValue_top_eq_tutteSum`: for labels in `Fin r` and the multigraph with
  classes `G` of the word, the value at `(c, d)` is `c ^ (k - 1)` times the Tutte sum
  `Graph.tutteSum` of `G` at `(c + 1, d + 1)`, with `k` the number of components of `G`.
-/

namespace Graph

namespace Transfer

open Finset

variable {σ ι K β : Type*}

section kernel

variable (g : σ → β)

/-- Replacing the value at `j` by the value at `i` wherever it occurs merges the blocks of `i`
and `j` in the partition into the fibres. -/
theorem ker_ite_eq_merge [DecidableEq β] (i j : σ) :
    Setoid.ker (fun s => if g s = g j then g i else g s) = merge (Setoid.ker g) i j := by
  ext a b
  simp only [Setoid.ker_def, merge_apply]
  by_cases ha : g a = g j <;> by_cases hb : g b = g j
  · rw [if_pos ha, if_pos hb]
    exact ⟨fun _ => Or.inl (ha.trans hb.symm), fun _ => rfl⟩
  · rw [if_pos ha, if_neg hb]
    refine ⟨fun h => Or.inr (Or.inr ⟨ha, h⟩), ?_⟩
    rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
    · exact absurd (h.symm.trans ha) hb
    · exact absurd h.symm hb
    · exact h
  · rw [if_neg ha, if_pos hb]
    refine ⟨fun h => Or.inr (Or.inl ⟨h, hb.symm⟩), ?_⟩
    rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact absurd (h.trans hb) ha
    · exact h
    · exact absurd h ha
  · rw [if_neg ha, if_neg hb]
    refine ⟨fun h => Or.inl h, ?_⟩
    rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h.symm hb
    · exact absurd h ha

/-- Moving `i` to a value that is not taken leaves `i` alone in the partition into the
fibres. -/
theorem ker_update_eq_detach [DecidableEq σ] (i : σ) {b : β} (hb : ∀ s, g s ≠ b) :
    Setoid.ker (Function.update g i b) = detach (Setoid.ker g) i := by
  ext a e
  simp only [Setoid.ker_def, detach_apply]
  by_cases ha : a = i <;> by_cases he : e = i
  · subst ha he
    exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · subst ha
    rw [Function.update_self, Function.update_of_ne he]
    refine ⟨fun h => absurd h.symm (hb e), ?_⟩
    rintro (h | ⟨h, -⟩)
    · exact absurd h.symm he
    · exact absurd rfl h
  · subst he
    rw [Function.update_self, Function.update_of_ne ha]
    refine ⟨fun h => absurd h (hb a), ?_⟩
    rintro (h | ⟨-, h, -⟩)
    · exact absurd h ha
    · exact absurd rfl h
  · rw [Function.update_of_ne ha, Function.update_of_ne he]
    refine ⟨fun h => Or.inr ⟨ha, he, h⟩, ?_⟩
    rintro (h | ⟨-, -, h⟩)
    · rw [h]
    · exact h

/-- The number of blocks of the partition into the fibres of a map is the number of its
values. -/
theorem natCard_quotient_ker [Fintype σ] [DecidableEq β] :
    Nat.card (Quotient (Setoid.ker g)) = (univ.image g).card := by
  rw [Nat.card_congr (Setoid.quotientKerEquivRange g), Nat.card_eq_fintype_card,
    ← Set.toFinset_card, Set.toFinset_range]

/-- Replacing the value at `j` by a different value at `i` wherever it occurs removes the value
at `j`. -/
theorem image_ite_of_ne [Fintype σ] [DecidableEq β] {i j : σ} (h : g i ≠ g j) :
    (univ.image fun s => if g s = g j then g i else g s) = (univ.image g).erase (g j) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨s, rfl⟩
    split_ifs with hs
    · exact ⟨h, i, rfl⟩
    · exact ⟨hs, s, rfl⟩
  · rintro ⟨hx, s, rfl⟩
    exact ⟨s, if_neg hx⟩

open Classical in
/-- The values of a map at the sites other than `i`: one less than all values when `i` is alone
in its fibre, all values otherwise. -/
theorem card_image_erase_add [Fintype σ] [DecidableEq σ] [DecidableEq β] (i : σ) :
    ((univ.erase i).image g).card + (if IsAlone (Setoid.ker g) i then 1 else 0) =
      (univ.image g).card := by
  split_ifs with h
  · have e : (univ.erase i).image g = (univ.image g).erase (g i) := by
      ext y
      simp only [mem_image, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨fun hy => hs (h s hy), s, rfl⟩
      · rintro ⟨hy, s, rfl⟩
        exact ⟨s, fun hs => hy (by rw [hs]), rfl⟩
    rw [e]
    exact card_erase_add_one (mem_image_of_mem g (mem_univ i))
  · have e : (univ.erase i).image g = univ.image g := by
      obtain ⟨a, ha'⟩ := not_forall.mp h
      obtain ⟨ha, hai⟩ := Classical.not_imp.mp ha'
      ext y
      simp only [mem_image, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨s, -, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        by_cases hs : s = i
        · exact ⟨a, hai, by rw [hs]; exact ha⟩
        · exact ⟨s, hs, rfl⟩
    rw [e, add_zero]

open Classical in
/-- Moving `i` to a value that is not taken adds one value and removes the old one when `i`
was alone in its fibre. -/
theorem card_image_update_add [Fintype σ] [DecidableEq σ] [DecidableEq β] (i : σ) {b : β}
    (hb : ∀ s, g s ≠ b) :
    (univ.image (Function.update g i b)).card + (if IsAlone (Setoid.ker g) i then 1 else 0) =
      (univ.image g).card + 1 := by
  have e : univ.image (Function.update g i b) = insert b ((univ.erase i).image g) := by
    ext y
    simp only [mem_image, mem_insert, mem_erase, mem_univ, and_true, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      by_cases hs : s = i
      · rw [hs, Function.update_self]
        exact Or.inl rfl
      · rw [Function.update_of_ne hs]
        exact Or.inr ⟨s, hs, rfl⟩
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨i, Function.update_self ..⟩
      · exact ⟨s, Function.update_of_ne hs ..⟩
  have hb' : b ∉ (univ.erase i).image g := by
    simp only [mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    exact fun s _ => hb s
  rw [e, card_insert_of_notMem hb', add_right_comm, card_image_erase_add]

end kernel

/-- The pair of weights of the edge at the position `k` of a list of labelled edges, and
`(1, 1)` beyond the end of the list. -/
def posWeight [One K] (wt : ι → K × K) (es : List (ℕ × ℕ × ι)) (k : ℕ) : K × K :=
  (es[k]?.map fun e => wt e.2.2).getD (1, 1)

/-- The weights at the first position of a list. -/
theorem posWeight_cons_zero [One K] (wt : ι → K × K) (e : ℕ × ℕ × ι) (es : List (ℕ × ℕ × ι)) :
    posWeight wt (e :: es) 0 = wt e.2.2 :=
  rfl

/-- The weights at a later position of a list. -/
theorem posWeight_cons_succ [One K] (wt : ι → K × K) (e : ℕ × ℕ × ι) (es : List (ℕ × ℕ × ι))
    (k : ℕ) : posWeight wt (e :: es) (k + 1) = posWeight wt es k :=
  rfl

/-- Merging along a pair of old vertices keeps the vertices that are not yet used alone with
their own label. -/
theorem mergeLabel_eq_iff_of_le {n : ℕ} {l : Fin n → Fin n} {N N' : ℕ}
    (hl : ∀ v : Fin n, N ≤ (v : ℕ) → ∀ u, l u = v ↔ u = v) (hN : N ≤ N') {a b : Fin n}
    (ha : (a : ℕ) < N') (hb : (b : ℕ) < N') (v : Fin n) (hv : N' ≤ (v : ℕ)) (u : Fin n) :
    mergeLabel l (a, b) u = v ↔ u = v := by
  have hv' : N ≤ (v : ℕ) := hN.trans hv
  simp only [mergeLabel]
  split_ifs with h
  · constructor
    · intro h'
      have := (hl v hv' a).1 h'
      rw [this] at ha
      omega
    · intro h'
      rw [h', (hl v hv' v).2 rfl] at h
      have := (hl v hv' b).1 h.symm
      rw [this] at hb
      omega
  · exact hl v hv' u

/-- A pair with two different labels removes one label. -/
theorem card_image_mergeLabel_add_one {n : ℕ} {l : Fin n → Fin n} {p : Fin n × Fin n}
    (h : l p.1 ≠ l p.2) :
    (univ.image (mergeLabel l p)).card + 1 = (univ.image l).card := by
  rw [image_mergeLabel_of_ne h]
  exact card_erase_add_one (mem_image_of_mem l (mem_univ _))

/-- The vertex with the number `N` is not the vertex of a site when all sites are on vertices
with smaller numbers. -/
theorem ofNat_ne_ofNat_of_lt {n : ℕ} [NeZero n] {N a : ℕ} (hN : N < n) (ha : a < N) :
    (Fin.ofNat n a : Fin n) ≠ Fin.ofNat n N := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hN] at this
  omega

open Classical in
/-- The step of the invariant of the transfer at a letter that puts the site `i` on a new
vertex: the statement for the rest of the word gives the value at the partition in which `i`
is alone, with a factor `c` when `i` was alone before. -/
theorem twoWeightSum_edgesFrom_update [CommSemiring K] [Fintype σ] [DecidableEq σ]
    (c d : K) (wt : ι → K × K) {n : ℕ} [NeZero n] (w : List (Letter σ ι))
    (ih : ∀ (N : ℕ) (f : σ → ℕ) (l : Fin n → Fin n) (m : ℕ), N + newVertices w = n →
      (∀ s, f s < N) → (∀ v : Fin n, N ≤ (v : ℕ) → ∀ u, l u = v ↔ u = v) →
      (univ.image l).card + N = m + (univ.image fun s => l (Fin.ofNat n (f s))).card + n →
      twoWeightSum c d ((edgesFrom w N f).map fun e => (Fin.ofNat n e.1, Fin.ofNat n e.2.1))
          (posWeight wt (edgesFrom w N f)) l =
        c ^ m * wordValue c d wt w (Setoid.ker fun s => l (Fin.ofNat n (f s))))
    (N : ℕ) (f : σ → ℕ) (l : Fin n → Fin n) (m : ℕ) (i : σ)
    (hN : N + (newVertices w + 1) = n) (hf : ∀ s, f s < N)
    (hl : ∀ v : Fin n, N ≤ (v : ℕ) → ∀ u, l u = v ↔ u = v)
    (hm : (univ.image l).card + N =
      m + (univ.image fun s => l (Fin.ofNat n (f s))).card + n) :
    twoWeightSum c d ((edgesFrom w (N + 1) (Function.update f i N)).map fun e =>
          (Fin.ofNat n e.1, Fin.ofNat n e.2.1))
        (posWeight wt (edgesFrom w (N + 1) (Function.update f i N))) l =
      c ^ m * ((if IsAlone (Setoid.ker fun s => l (Fin.ofNat n (f s))) i then c else 1) *
        wordValue c d wt w (detach (Setoid.ker fun s => l (Fin.ofNat n (f s))) i)) := by
  set g : σ → Fin n := fun s => l (Fin.ofNat n (f s)) with hg
  have hNn : N < n := by omega
  have hvN : ((Fin.ofNat n N : Fin n) : ℕ) = N := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hNn]
  have hgv : ∀ s, g s ≠ Fin.ofNat n N := fun s h =>
    ofNat_ne_ofNat_of_lt hNn (hf s) ((hl _ hvN.ge _).1 h)
  have hg' : (fun s => l (Fin.ofNat n (Function.update f i N s))) =
      Function.update g i (Fin.ofNat n N) := by
    funext s
    by_cases hs : s = i
    · rw [hs, Function.update_self, Function.update_self]
      exact (hl _ hvN.ge _).2 rfl
    · rw [Function.update_of_ne hs, Function.update_of_ne hs]
  have h := ih (N + 1) (Function.update f i N) l
    (m + if IsAlone (Setoid.ker g) i then 1 else 0) (by omega)
    (fun s => by
      by_cases hs : s = i
      · rw [hs, Function.update_self]
        omega
      · rw [Function.update_of_ne hs]
        have := hf s
        omega)
    (fun v hv => hl v (by omega))
    (by
      rw [hg']
      have := card_image_update_add g i hgv
      omega)
  rw [h, hg', ker_update_eq_detach g i hgv, pow_add]
  split_ifs
  · rw [pow_one]
    ring
  · rw [pow_zero]
    ring

open Classical in
/-- **The invariant of the transfer.** With `N` vertices used, the site `s` on the vertex `f s`
and a labelling `l` of the vertices by their classes, under which the unused vertices are alone:
the two-weight sum of the edges that the rest of the word adds is `c ^ m` times the value of
the rest of the word on the partition of the sites by the classes of their vertices, where `m`
is the number of classes of used vertices that no site lies on. -/
theorem twoWeightSum_edgesFrom [CommSemiring K] [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (c d : K) (wt : ι → K × K) {n : ℕ} [NeZero n] (w : List (Letter σ ι)) (N : ℕ) (f : σ → ℕ)
    (l : Fin n → Fin n) (m : ℕ) (hN : N + newVertices w = n) (hf : ∀ s, f s < N)
    (hl : ∀ v : Fin n, N ≤ (v : ℕ) → ∀ u, l u = v ↔ u = v)
    (hm : (univ.image l).card + N =
      m + (univ.image fun s => l (Fin.ofNat n (f s))).card + n) :
    twoWeightSum c d ((edgesFrom w N f).map fun e => (Fin.ofNat n e.1, Fin.ofNat n e.2.1))
        (posWeight wt (edgesFrom w N f)) l =
      c ^ m * wordValue c d wt w (Setoid.ker fun s => l (Fin.ofNat n (f s))) := by
  induction w generalizing N f l m with
  | nil =>
    have h1 : 0 < (univ.image fun s => l (Fin.ofNat n (f s))).card :=
      card_pos.mpr (image_nonempty.mpr univ_nonempty)
    simp only [newVertices, add_zero] at hN
    rw [edgesFrom, List.map_nil, twoWeightSum, wordValue, natCard_quotient_ker, ← pow_add]
    congr 1
    omega
  | cons a w ih =>
    cases a with
    | edge i j x =>
      set g : σ → Fin n := fun s => l (Fin.ofNat n (f s)) with hg
      have hi : ((Fin.ofNat n (f i) : Fin n) : ℕ) < N := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := hf i; omega)]
        exact hf i
      have hj : ((Fin.ofNat n (f j) : Fin n) : ℕ) < N := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := hf j; omega)]
        exact hf j
      have h1 := ih N f l m hN hf hl hm
      have hker : Setoid.ker (fun s => mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n (f j))
          (Fin.ofNat n (f s))) = merge (Setoid.ker g) i j := ker_ite_eq_merge g i j
      rw [edgesFrom, List.map_cons, twoWeightSum, wordValue]
      simp only [posWeight_cons_zero, posWeight_cons_succ]
      by_cases h : l (Fin.ofNat n (f i)) = l (Fin.ofNat n (f j))
      · have h2 := ih N f (mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n (f j))) m hN hf
          (mergeLabel_eq_iff_of_le hl le_rfl hi hj) (by
            rw [mergeLabel_of_eq h]
            exact hm)
        rw [h1, h2, hker, if_pos h, if_pos (show (Setoid.ker g) i j from h)]
        ring
      · have h2 := ih N f (mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n (f j))) m hN hf
          (mergeLabel_eq_iff_of_le hl le_rfl hi hj) (by
            have e1 := card_image_mergeLabel_add_one (l := l)
              (p := (Fin.ofNat n (f i), Fin.ofNat n (f j))) h
            have e2 : (univ.image fun s => mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n (f j))
                (Fin.ofNat n (f s))).card + 1 = (univ.image g).card := by
              have := image_ite_of_ne g (i := i) (j := j) h
              rw [show (fun s => mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n (f j))
                (Fin.ofNat n (f s))) = fun s => if g s = g j then g i else g s from rfl, this]
              exact card_erase_add_one (mem_image_of_mem g (mem_univ j))
            omega)
        rw [h1, h2, hker, if_neg h, if_neg (show ¬ (Setoid.ker g) i j from h)]
        ring
    | lift i x =>
      set g : σ → Fin n := fun s => l (Fin.ofNat n (f s)) with hg
      simp only [newVertices] at hN
      have hNn : N < n := by omega
      have hvN : ((Fin.ofNat n N : Fin n) : ℕ) = N := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hNn]
      have hi : ((Fin.ofNat n (f i) : Fin n) : ℕ) < N := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := hf i; omega)]
        exact hf i
      have hlN : l (Fin.ofNat n N) = Fin.ofNat n N := (hl _ hvN.ge _).2 rfl
      have hgv : ∀ s, g s ≠ Fin.ofNat n N := fun s h =>
        ofNat_ne_ofNat_of_lt hNn (hf s) ((hl _ hvN.ge _).1 h)
      have hne : l (Fin.ofNat n (f i)) ≠ l (Fin.ofNat n N) := by
        rw [hlN]
        exact hgv i
      have habs := twoWeightSum_edgesFrom_update c d wt w ih N f l m i hN hf hl hm
      have hg'' : (fun s => mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n N)
          (Fin.ofNat n (Function.update f i N s))) = g := by
        funext s
        simp only [mergeLabel]
        by_cases hs : s = i
        · rw [hs, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne hs, if_neg]
          rw [hlN]
          exact hgv s
      have hpres := ih (N + 1) (Function.update f i N)
        (mergeLabel l (Fin.ofNat n (f i), Fin.ofNat n N)) m (by omega)
        (fun s => by
          by_cases hs : s = i
          · rw [hs, Function.update_self]
            omega
          · rw [Function.update_of_ne hs]
            have := hf s
            omega)
        (mergeLabel_eq_iff_of_le hl (Nat.le_succ N) (by omega) (by omega))
        (by
          rw [hg'']
          have := card_image_mergeLabel_add_one (l := l)
            (p := (Fin.ofNat n (f i), Fin.ofNat n N)) hne
          omega)
      rw [edgesFrom, List.map_cons, twoWeightSum, wordValue]
      simp only [posWeight_cons_zero, posWeight_cons_succ]
      rw [habs, hpres, hg'', if_neg hne]
      ring
    | cut i =>
      simp only [newVertices] at hN
      rw [edgesFrom, wordValue]
      exact twoWeightSum_edgesFrom_update c d wt w ih N f l m i hN hf hl hm

/-- **The transfer formula, as a two-weight sum.** The value of a word on the partition with
one block is the two-weight sum of the edges of its multigraph, typed in `Fin n` for `n` the
number of its vertices, with the pairs of weights of their labels. -/
theorem wordValue_top_eq_twoWeightSum [CommSemiring K] [Finite σ] [DecidableEq σ] [Nonempty σ]
    (c d : K) (wt : ι → K × K) (w : List (Letter σ ι)) {n : ℕ} [NeZero n]
    (hn : n = wordVertices w) :
    wordValue c d wt w ⊤ =
      twoWeightSum c d ((wordEdges w).map fun e => (Fin.ofNat n e.1, Fin.ofNat n e.2.1))
        (posWeight wt (wordEdges w)) id := by
  cases nonempty_fintype σ
  have h := twoWeightSum_edgesFrom c d wt w 1 (fun _ => 0) (id : Fin n → Fin n) 0
    (by rw [hn, wordVertices, add_comm]) (fun _ => Nat.one_pos) (fun v _ u => Iff.rfl)
    (by
      have h1 : (univ.image fun _ : σ => (id (Fin.ofNat n 0) : Fin n)).card = 1 := by
        rw [image_const univ_nonempty, card_singleton]
      rw [image_id, card_univ, Fintype.card_fin, h1]
      omega)
  have htop : Setoid.ker (fun _ : σ => (id (Fin.ofNat n 0) : Fin n)) = ⊤ := by
    ext a b
    simp [Setoid.ker_def, Setoid.top_def]
  rw [htop, pow_zero, one_mul] at h
  exact h.symm

/-- **The transfer formula.** Let `w` be a word of letters, with labels in `Fin r`, over a
nonempty finite row of sites, and `G` the multigraph with classes of edges that it builds: `G`
has as many vertices as `w` counts, and its edges are those of `w` with their labels as
classes. The value of `w` at `(c, d)` on the partition with one block is `c ^ (k - 1)`, `k` the
number of components of `G`, times the Tutte sum of `G` at `(c + 1, d + 1)` with the pairs of
weights of the classes. -/
theorem wordValue_top_eq_tutteSum {R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    [Nonempty σ] {r : ℕ} (c d : R) (wt : Fin r → R × R) (w : List (Letter σ (Fin r)))
    (G : Classed r) (hn : G.1 = wordVertices w)
    (hG : wordEdges w = G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    wordValue c d wt w ⊤ = c ^ (edgeListComponents G.edges univ - 1) *
      tutteSum (c + 1) (d + 1) G.edges (G.weight wt) := by
  have : NeZero G.1 := ⟨by rw [hn, wordVertices]; omega⟩
  have hmap : ((wordEdges w).map fun e => (Fin.ofNat G.1 e.1, Fin.ofNat G.1 e.2.1)) =
      G.edges := by
    rw [hG, List.map_map, Classed.edges]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, Fin.ofNat_val_eq_self]
  have hw : posWeight wt (wordEdges w) = G.weight wt := by
    funext k
    rw [posWeight, Classed.weight, hG, List.getElem?_map, Option.map_map]
    rfl
  rw [wordValue_top_eq_twoWeightSum c d wt w hn, hmap, hw, twoWeightSum_id_eq_tutteSum]

end Transfer

end Graph
