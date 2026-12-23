import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Graph.Transfer.NetworkWord

/-!
# The multigraph of a word of raw letters

A raw letter is a letter over a row of sites written with numbers: an edge between the vertices
of the sites `p` and `p + 1`, or a new vertex over the site `p` joined to the old one, with the
number of a class. This file computes the multigraph of a word of raw letters on the numbers
themselves and in polynomial time, for the two starts in use: all sites on one vertex, and each
site on the vertex of its own number.

* `Graph.Transfer.rawEdgesFrom`: the triples (end, end, class) of the edges that a word adds to
  a given start; `Graph.Transfer.rawEdges`, `Graph.Transfer.rawVertices`: the edges and the
  number of vertices when all sites start on one vertex.
* `Graph.Transfer.edgesFrom_map_toLetter`, `Graph.Transfer.wordEdges_map_toLetter`,
  `Graph.Transfer.wordVertices_map_toLetter`: they are the edges `Graph.Transfer.edgesFrom`,
  `Graph.Transfer.wordEdges` and the number of vertices `Graph.Transfer.wordVertices` of the
  word of letters.
* `Graph.Transfer.lt_of_mem_rawEdgesFrom`, `Graph.Transfer.lt_of_mem_rawEdges`: the ends are
  vertices and the classes are those of the letters.
* `Graph.Transfer.polyTime_rawEdges`, `Graph.Transfer.polyTime_replicate_rawVertices`,
  `Graph.Transfer.polyTime_rawEdgesFrom_id`: they are computed in polynomial time.
-/

namespace Graph

namespace Transfer

open Complexity PCode

/-- The edges that a word of raw letters adds, as triples of the numbers of the two ends and of
the class, when `N` vertices `0, …, N - 1` are there and the site `p` is on the vertex `f p`: a
new vertex gets the next number. -/
def rawEdgesFrom : List RawLetter → ℕ → (ℕ → ℕ) → List (ℕ × ℕ × ℕ)
  | [], _, _ => []
  | l :: w, N, f =>
    bif l.1 then (f l.2.1, N, l.2.2) :: rawEdgesFrom w (N + 1) (Function.update f l.2.1 N)
    else (f l.2.1, f (l.2.1 + 1), l.2.2) :: rawEdgesFrom w N f

/-- The edges of the multigraph of a word of raw letters, as triples of the numbers of the two
ends and of the class: all sites start on the vertex `0`. -/
def rawEdges (w : List RawLetter) : List (ℕ × ℕ × ℕ) :=
  rawEdgesFrom w 1 fun _ => 0

/-- The number of vertices of the multigraph of a word of raw letters: one, and one more for
every letter that makes a new vertex. -/
def rawVertices (w : List RawLetter) : ℕ :=
  (w.filter fun l => l.1).length + 1

/-- The word of letters of a word of raw letters adds one vertex for every raw letter that makes
a new vertex. -/
theorem newVertices_map_toLetter (m r : ℕ) [NeZero m] [NeZero r] (w : List RawLetter) :
    newVertices (w.map (RawLetter.toLetter m r)) = (w.filter fun l => l.1).length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨b, p, c⟩ := l
    cases b
    · simpa [RawLetter.toLetter, newVertices] using ih
    · simpa [RawLetter.toLetter, newVertices] using ih

/-- The multigraph of the word of letters of a word of raw letters has the number of vertices
counted on the raw letters. -/
theorem wordVertices_map_toLetter (m r : ℕ) [NeZero m] [NeZero r] (w : List RawLetter) :
    wordVertices (w.map (RawLetter.toLetter m r)) = rawVertices w := by
  rw [wordVertices, newVertices_map_toLetter, rawVertices]

/-- The edges that the word of letters of a word of raw letters adds are those computed on the
raw letters, when every letter has its site in the row, and the next site too if it adds an edge
between the two. -/
theorem edgesFrom_map_toLetter (m r : ℕ) [NeZero m] [NeZero r] (w : List RawLetter)
    (hw : ∀ l ∈ w, l.2.1 < m ∧ (l.1 = false → l.2.1 + 1 < m)) (N : ℕ) (f : ℕ → ℕ) :
    edgesFrom (w.map (RawLetter.toLetter m r)) N (fun i : Fin m => f i) =
      (rawEdgesFrom w N f).map fun e => (e.1, e.2.1, Fin.ofNat r e.2.2) := by
  induction w generalizing N f with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨b, p, c⟩ := l
    have hp := hw _ List.mem_cons_self
    have hw' : ∀ l ∈ w, l.2.1 < m ∧ (l.1 = false → l.2.1 + 1 < m) :=
      fun l hl => hw l (List.mem_cons_of_mem _ hl)
    have h0 : ((Fin.ofNat m p : Fin m) : ℕ) = p := Nat.mod_eq_of_lt hp.1
    cases b
    · have h1 : ((Fin.ofNat m (p + 1) : Fin m) : ℕ) = p + 1 := Nat.mod_eq_of_lt (hp.2 rfl)
      have e : RawLetter.toLetter m r (false, p, c) =
          .edge (Fin.ofNat m p) (Fin.ofNat m (p + 1)) (Fin.ofNat r c) := rfl
      rw [List.map_cons, e, edgesFrom, rawEdgesFrom, ih hw', h0, h1]
      rfl
    · have e : RawLetter.toLetter m r (true, p, c) =
          .lift (Fin.ofNat m p) (Fin.ofNat r c) := rfl
      have hu : Function.update (fun i : Fin m => f i) (Fin.ofNat m p) N =
          fun i : Fin m => Function.update f p N i := by
        funext i
        by_cases hi : i = Fin.ofNat m p
        · subst hi
          rw [Function.update_self, h0, Function.update_self]
        · have hi' : (i : ℕ) ≠ p := fun h => hi (Fin.ext (h.trans h0.symm))
          rw [Function.update_of_ne hi, Function.update_of_ne hi']
      rw [List.map_cons, e, edgesFrom, rawEdgesFrom, hu, ih hw', h0]
      rfl

/-- The edges of the multigraph of the word of letters of a word of raw letters are those
computed on the raw letters, when every letter has its site and the next one in the row. -/
theorem wordEdges_map_toLetter (m r : ℕ) [NeZero m] [NeZero r] (w : List RawLetter)
    (hw : ∀ l ∈ w, l.2.1 + 1 < m) :
    wordEdges (w.map (RawLetter.toLetter m r)) =
      (rawEdges w).map fun e => (e.1, e.2.1, Fin.ofNat r e.2.2) :=
  edgesFrom_map_toLetter m r w
    (fun l hl => ⟨(Nat.lt_succ_self _).trans (hw l hl), fun _ => hw l hl⟩) 1 fun _ => 0

/-- A word of raw letters adds one edge for every letter. -/
theorem length_rawEdgesFrom (w : List RawLetter) (N : ℕ) (f : ℕ → ℕ) :
    (rawEdgesFrom w N f).length = w.length := by
  induction w generalizing N f with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨b, p, c⟩ := l
    cases b
    · simp [rawEdgesFrom, ih]
    · simp [rawEdgesFrom, ih]

/-- The ends of the edges that a word of raw letters adds are among the vertices there at the
start and the new ones, when the sites of the letters are on vertices there at the start; and the
class of every edge is the class of a letter. -/
theorem lt_of_mem_rawEdgesFrom {w : List RawLetter} {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ l ∈ w, f l.2.1 < N ∧ (l.1 = false → f (l.2.1 + 1) < N))
    {e : ℕ × ℕ × ℕ} (he : e ∈ rawEdgesFrom w N f) :
    e.1 < N + (w.filter fun l => l.1).length ∧ e.2.1 < N + (w.filter fun l => l.1).length ∧
      ∃ l ∈ w, l.2.2 = e.2.2 := by
  induction w generalizing N f with
  | nil => simp [rawEdgesFrom] at he
  | cons l w ih =>
    obtain ⟨b, p, c⟩ := l
    have hp := hf _ List.mem_cons_self
    have hf' : ∀ l ∈ w, f l.2.1 < N ∧ (l.1 = false → f (l.2.1 + 1) < N) :=
      fun l hl => hf l (List.mem_cons_of_mem _ hl)
    cases b
    · simp only [rawEdgesFrom, cond_false, List.mem_cons] at he
      rcases he with rfl | he
      · have h1 : f p < N := hp.1
        have h2 : f (p + 1) < N := hp.2 rfl
        refine ⟨by simp only; omega, by simp only; omega, _, List.mem_cons_self, rfl⟩
      · obtain ⟨h1, h2, l, hl, h3⟩ := ih hf' he
        refine ⟨by simpa using h1, by simpa using h2, l, List.mem_cons_of_mem _ hl, h3⟩
    · simp only [rawEdgesFrom, cond_true, List.mem_cons] at he
      rcases he with rfl | he
      · have h1 : f p < N := hp.1
        refine ⟨by simp only [List.filter_cons_of_pos, List.length_cons]; omega,
          by simp only [List.filter_cons_of_pos, List.length_cons]; omega,
          _, List.mem_cons_self, rfl⟩
      · have hu : ∀ q, f q < N → Function.update f p N q < N + 1 := fun q hq => by
          by_cases hqp : q = p
          · rw [hqp, Function.update_self]
            exact Nat.lt_succ_self N
          · rw [Function.update_of_ne hqp]
            exact hq.trans (Nat.lt_succ_self N)
        obtain ⟨h1, h2, l, hl, h3⟩ := ih
          (fun l hl => ⟨hu _ (hf' l hl).1, fun h => hu _ ((hf' l hl).2 h)⟩) he
        refine ⟨by simp only [List.filter_cons_of_pos, List.length_cons]; omega,
          by simp only [List.filter_cons_of_pos, List.length_cons]; omega,
          l, List.mem_cons_of_mem _ hl, h3⟩

/-- The edges that a word of raw letters adds depend on the places of the sites of its letters
only. -/
theorem rawEdgesFrom_congr {w : List RawLetter} {N : ℕ} {f g : ℕ → ℕ}
    (h : ∀ l ∈ w, f l.2.1 = g l.2.1 ∧ (l.1 = false → f (l.2.1 + 1) = g (l.2.1 + 1))) :
    rawEdgesFrom w N f = rawEdgesFrom w N g := by
  induction w generalizing N f g with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨b, p, c⟩ := l
    have hp := h _ List.mem_cons_self
    have h' : ∀ l ∈ w, f l.2.1 = g l.2.1 ∧ (l.1 = false → f (l.2.1 + 1) = g (l.2.1 + 1)) :=
      fun l hl => h l (List.mem_cons_of_mem _ hl)
    cases b
    · simp only [rawEdgesFrom, cond_false]
      rw [ih h', hp.1, hp.2 rfl]
    · have hu : ∀ q, f q = g q → Function.update f p N q = Function.update g p N q :=
        fun q hq => by
          by_cases hqp : q = p
          · rw [hqp, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hqp, Function.update_of_ne hqp, hq]
      simp only [rawEdgesFrom, cond_true]
      rw [ih fun l hl => ⟨hu _ (h' l hl).1, fun hl' => hu _ ((h' l hl).2 hl')⟩, hp.1]

/-- The ends of the edges of the multigraph of a word of raw letters are vertices of it, and
the class of every edge is the class of a letter. -/
theorem lt_of_mem_rawEdges {w : List RawLetter} {e : ℕ × ℕ × ℕ} (he : e ∈ rawEdges w) :
    e.1 < rawVertices w ∧ e.2.1 < rawVertices w ∧ ∃ l ∈ w, l.2.2 = e.2.2 := by
  obtain ⟨h1, h2, h3⟩ := lt_of_mem_rawEdgesFrom (N := 1) (f := fun _ => 0)
    (fun _ _ => ⟨Nat.one_pos, fun _ => Nat.one_pos⟩) he
  rw [rawVertices]
  exact ⟨by omega, by omega, h3⟩

/-- The triples of the multigraph of a word of raw letters whose classes are below `r` are
within the bounds of a multigraph with `r` classes of edges. -/
theorem lt_of_mem_rawEdges_of_forall {w : List RawLetter} {r : ℕ} (hw : ∀ l ∈ w, l.2.2 < r)
    (e : ℕ × ℕ × ℕ) (he : e ∈ rawEdges w) :
    e.1 < rawVertices w ∧ e.2.1 < rawVertices w ∧ e.2.2 < r := by
  obtain ⟨h1, h2, l, hl, h3⟩ := lt_of_mem_rawEdges he
  exact ⟨h1, h2, h3 ▸ hw l hl⟩


/-- The vertex of the site `p` after the raw letters `s`, the last letter first: the number of
letters that make a new vertex, counted up to the last one that makes a vertex over `p`. -/
def rawVertex (s : List RawLetter) (p : ℕ) : ℕ :=
  ((s.dropWhile fun l => !(l.1 && decide (l.2.1 = p))).filter fun l => l.1).length

/-- One step of the program that writes the edges of a word of raw letters. The state holds the
letters read, the last one first, and the edges written. -/
def rawStep (s : List RawLetter × List (ℕ × ℕ × ℕ)) (l : RawLetter) :
    List RawLetter × List (ℕ × ℕ × ℕ) :=
  (l :: s.1, s.2 ++ [(rawVertex s.1 l.2.1,
    bif l.1 then (s.1.filter fun l => l.1).length + 1 else rawVertex s.1 (l.2.1 + 1), l.2.2)])

/-- After a letter that makes a new vertex over `p`, the site `p` is on the new vertex and the
other sites are where they were. -/
theorem rawVertex_cons_true (s : List RawLetter) (p c : ℕ) :
    rawVertex ((true, p, c) :: s) =
      Function.update (rawVertex s) p ((s.filter fun l => l.1).length + 1) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp [rawVertex]
  · have hq' : p ≠ q := fun h => hq h.symm
    rw [Function.update_of_ne hq]
    simp [rawVertex, hq']

/-- After a letter that adds an edge every site is where it was. -/
theorem rawVertex_cons_false (s : List RawLetter) (p c : ℕ) :
    rawVertex ((false, p, c) :: s) = rawVertex s := by
  funext q
  simp [rawVertex]

/-- The program reads a word of raw letters and writes its edges, from the vertices and the
places of the sites after the letters read before. -/
theorem foldl_rawStep (w s : List RawLetter) (out : List (ℕ × ℕ × ℕ)) :
    w.foldl rawStep (s, out) = (w.reverse ++ s,
      out ++ rawEdgesFrom w ((s.filter fun l => l.1).length + 1) (rawVertex s)) := by
  induction w generalizing s out with
  | nil => simp [rawEdgesFrom]
  | cons l w ih =>
    obtain ⟨b, p, c⟩ := l
    cases b
    · rw [List.foldl_cons, rawStep, ih, rawVertex_cons_false]
      simp [rawEdgesFrom]
    · rw [List.foldl_cons, rawStep, ih, rawVertex_cons_true]
      simp [rawEdgesFrom]

/-- The vertex of a site after some raw letters is one of the vertices there after them. -/
theorem rawVertex_lt (s : List RawLetter) (p : ℕ) :
    rawVertex s p < (s.filter fun l => l.1).length + 1 :=
  Nat.lt_succ_of_le ((List.dropWhile_sublist _).filter _).length_le

/-- The size of the edges that a word of raw letters adds is bounded by a polynomial in the size
of the word and the number of vertices at the start. -/
theorem size_rawEdgesFrom_le (w : List RawLetter) {N : ℕ} {f : ℕ → ℕ} (hf : ∀ p, f p < N) :
    size (rawEdgesFrom w N f) ≤ size w * (3 * size w + 2 * N + 1) := by
  have h := IntDet.size_list_le (rawEdgesFrom w N f) (3 * size w + 2 * N) fun e he => by
    obtain ⟨h1, h2, l, hl, h3⟩ := lt_of_mem_rawEdgesFrom (fun l _ => ⟨hf _, fun _ => hf _⟩) he
    have hv : (w.filter fun l => l.1).length ≤ size w :=
      (List.length_filter_le _ _).trans (length_le_size w)
    have hc : size e.2.2 ≤ size w := by
      have h4 := size_le_of_mem hl
      rw [size_prod, size_prod, h3] at h4
      omega
    have h5 := size_nat_le e.1
    have h6 := size_nat_le e.2.1
    rw [size_prod, size_prod]
    omega
  rw [length_rawEdgesFrom] at h
  exact h.trans (Nat.mul_le_mul_right _ (length_le_size w))

variable {γ : Type} [PCode γ]

/-- The edges that a word of raw letters adds after the raw letters `s`, the last one first, are
computed in polynomial time from the two words. -/
theorem polyTime_rawEdgesFrom_rawVertex {s w : γ → List RawLetter} (hs : PolyTime s)
    (hw : PolyTime w) :
    PolyTime fun x =>
      rawEdgesFrom (w x) (((s x).filter fun l => l.1).length + 1) (rawVertex (s x)) := by
  obtain ⟨ql, hql⟩ := hw.size_le
  obtain ⟨qs, hqs⟩ := hs.size_le
  have hstep : PolyTime fun p : γ × (List RawLetter × List (ℕ × ℕ × ℕ)) × RawLetter =>
      rawStep p.2.1 p.2.2 := by
    unfold rawStep rawVertex
    fun_prop
  have hfold := PolyTime.foldl (f := fun _ => rawStep) (init := fun c => (s c, [])) (l := w)
    hstep (hs.prodMk (polyTime_const [])) hw (ql + qs + ql * (3 * ql + 2 * (qs + 1) + 1))
    fun c i _ => by
      rw [foldl_rawStep, size_prod, size_append, size_reverse, List.nil_append]
      have h1 := size_take_le (w c) i
      have h2 := size_rawEdgesFrom_le ((w c).take i) (rawVertex_lt (s c))
      have h3 := hql c
      have h4 := hqs c
      have h5 : ((s c).filter fun l => l.1).length ≤ size (s c) :=
        (List.length_filter_le _ _).trans (length_le_size (s c))
      have h6 : size ((w c).take i) * (3 * size ((w c).take i) +
          2 * (((s c).filter fun l => l.1).length + 1) + 1) ≤
          ql.eval (size c) * (3 * ql.eval (size c) + 2 * (qs.eval (size c) + 1) + 1) :=
        Nat.mul_le_mul (h1.trans h3) (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
  exact hfold.snd.congr fun x => by rw [foldl_rawStep, List.nil_append]

/-- The edges of the multigraph of a word of raw letters computed in polynomial time are
computed in polynomial time. -/
theorem polyTime_rawEdges {w : γ → List RawLetter} (hw : PolyTime w) :
    PolyTime fun x => rawEdges (w x) :=
  polyTime_rawEdgesFrom_rawVertex (polyTime_const []) hw

/-- The raw letters that put the sites `1, …, m - 1` on new vertices one after the other, the
last one first. -/
def liftsBelow (m : ℕ) : List RawLetter :=
  ((List.range m).tail.map fun p => (true, p, 0)).reverse

/-- One more site gives one more letter. -/
theorem liftsBelow_succ {m : ℕ} (hm : 0 < m) :
    liftsBelow (m + 1) = (true, m, 0) :: liftsBelow m := by
  have h : List.range m ≠ [] := fun h => by
    have := congrArg List.length h
    rw [List.length_range, List.length_nil] at this
    omega
  rw [liftsBelow, List.range_succ, List.tail_append_of_ne_nil h, List.map_append,
    List.reverse_append]
  rfl

/-- After the letters that put the sites `1, …, m - 1` on new vertices there are `m` vertices
and every site below `m` is on the vertex of its own number. -/
theorem rawVertex_liftsBelow {m : ℕ} (hm : 0 < m) :
    ((liftsBelow m).filter fun l => l.1).length + 1 = m ∧
      ∀ p < m, rawVertex (liftsBelow m) p = p := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨rfl, fun p hp => by rw [Nat.lt_one_iff.1 hp]; rfl⟩
  | succ m hm ih =>
    rw [liftsBelow_succ hm, rawVertex_cons_true, ih.1]
    refine ⟨by rw [List.filter_cons_of_pos rfl, List.length_cons, ih.1], fun p hp => ?_⟩
    by_cases hpm : p = m
    · rw [hpm, Function.update_self]
    · rw [Function.update_of_ne hpm]
      exact ih.2 p (by omega)

/-- The edges that a word of raw letters adds when each of the `m` sites of the row starts on
the vertex of its own number are computed in polynomial time, from `m` in unary and the word,
for words whose letters have their sites in the row. -/
theorem polyTime_rawEdgesFrom_id {m : γ → ℕ} {w : γ → List RawLetter}
    (hm : PolyTime fun x => List.replicate (m x) ()) (hw : PolyTime w)
    (h : ∀ x, ∀ l ∈ w x, l.2.1 < m x ∧ (l.1 = false → l.2.1 + 1 < m x)) :
    PolyTime fun x => rawEdgesFrom (w x) (m x) id := by
  have hs : PolyTime fun x => liftsBelow (m x) :=
    (PolyTime.map (g := fun _ (p : ℕ) => ((true, p, 0) : RawLetter)) (by fun_prop)
      (PolyTime.listRange hm).tail).reverse
  refine (polyTime_rawEdgesFrom_rawVertex hs hw).congr fun x => ?_
  rcases Nat.eq_zero_or_pos (m x) with h0 | h0
  · have hnil : w x = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      have := (h x l hl).1
      omega
    rw [hnil]
    rfl
  · rw [(rawVertex_liftsBelow h0).1]
    exact rawEdgesFrom_congr fun l hl =>
      ⟨(rawVertex_liftsBelow h0).2 _ (h x l hl).1,
        fun hl' => (rawVertex_liftsBelow h0).2 _ ((h x l hl).2 hl')⟩

/-- The number of vertices of the multigraph of a word of raw letters computed in polynomial
time is computed in polynomial time, in unary. -/
theorem polyTime_replicate_rawVertices {w : γ → List RawLetter} (hw : PolyTime w) :
    PolyTime fun x => List.replicate (rawVertices (w x)) () := by
  have h : PolyTime fun x => () :: List.replicate ((w x).filter fun l => l.1).length () :=
    (polyTime_const ()).cons
      (PolyTime.filter (p := fun _ (l : RawLetter) => l.1) (by fun_prop) hw).length
  exact h.congr fun x => by rw [rawVertices, List.replicate_succ]

end Transfer

end Graph

