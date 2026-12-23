import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Canon.Published3.Graph.SpokeGraph

/-!
# The structure of spoke graphs

A tree in which at most one vertex has more than two neighbours is the graph of its arms.

## Main results

* `Published3.SpokeGraph.isTree_of_rank`: a graph is a tree if every vertex but one has exactly one
  neighbour of smaller rank.
* `Published3.SpokeGraph.isSpokeGraph_iff`: a graph is a spoke graph with centre `c` exactly if it
  is isomorphic to some `Published3.spokeGraph a`, with `c` going to the centre.
-/

namespace Published3.SpokeGraph

universe u

variable {V : Type u} {G : SimpleGraph V} {c : V}

/-- A graph is a tree if adjacent vertices have different ranks, every vertex other than `r` has a
neighbour of smaller rank, and no vertex has two of them. -/
theorem isTree_of_rank (r : V) (f : V → ℕ) (hne : ∀ v w, G.Adj v w → f v ≠ f w)
    (hex : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ f w < f v)
    (huniq : ∀ v w w', G.Adj v w → G.Adj v w' → f w < f v → f w' < f v → w = w') :
    G.IsTree := by
  classical
  have key : ∀ n v, f v ≤ n → G.Reachable v r := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hr : v = r
      · rw [hr]
      · obtain ⟨w, -, hw⟩ := hex v hr
        omega
    | succ n ih =>
      intro v hv
      by_cases hr : v = r
      · rw [hr]
      · obtain ⟨w, hadj, hw⟩ := hex v hr
        exact hadj.reachable.trans (ih w (by omega))
  have : Nonempty V := ⟨r⟩
  refine ⟨⟨fun v w => (key _ v le_rfl).trans (key _ w le_rfl).symm⟩, fun v p hp => ?_⟩
  obtain ⟨m, hm, hmax⟩ := p.support.toFinset.exists_max_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hm
  have hq := hp.rotate hm
  have hmem : ∀ w ∈ (p.rotate m hm).support, f w ≤ f m := fun w hw =>
    hmax w (List.mem_toFinset.2 ((p.mem_support_rotate_iff m hm).1 hw))
  have hnil := hq.not_nil
  refine hq.snd_ne_penultimate (huniq m _ _ (SimpleGraph.Walk.adj_snd hnil)
    (SimpleGraph.Walk.adj_penultimate hnil).symm ?_ ?_)
  · exact lt_of_le_of_ne (hmem _ (SimpleGraph.Walk.getVert_mem_support _ _))
      (hne _ _ (SimpleGraph.Walk.adj_snd hnil).symm)
  · exact lt_of_le_of_ne (hmem _ (SimpleGraph.Walk.getVert_mem_support _ _))
      (hne _ _ (SimpleGraph.Walk.adj_penultimate hnil))

/-- In a tree every vertex other than `c` has a neighbour closer to `c`. -/
theorem exists_parent (hG : G.IsTree) {v : V} (hv : v ≠ c) :
    ∃ w, G.Adj w v ∧ G.dist c v = G.dist c w + 1 := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist c v
  have hnil : ¬ p.Nil := fun h => hv h.eq.symm
  refine ⟨p.penultimate, SimpleGraph.Walk.adj_penultimate hnil, ?_⟩
  have h1 : G.dist c p.penultimate ≤ p.dropLast.length := SimpleGraph.dist_le _
  have h2 : p.dropLast.length + 1 = p.length := SimpleGraph.Walk.length_dropLast_add_one hnil
  rcases hG.dist_eq_dist_add_one_of_adj c (SimpleGraph.Walk.adj_penultimate hnil) with h | h
  · omega
  · exact h

/-- In a tree a vertex has at most one neighbour closer to `c`. -/
theorem parent_unique (hG : G.IsTree) {v w w' : V} (hw : G.Adj w v) (hw' : G.Adj w' v)
    (hd : G.dist c v = G.dist c w + 1) (hd' : G.dist c v = G.dist c w' + 1) : w = w' := by
  classical
  obtain ⟨p, hp, hpl⟩ := hG.connected.exists_path_of_dist c w
  obtain ⟨q, hq, hql⟩ := hG.connected.exists_path_of_dist c w'
  have hnot : ∀ {x : V} (r : G.Walk c x), r.length + 1 = G.dist c v → v ∉ r.support :=
    fun r hr hmem => by
      have h1 := SimpleGraph.dist_le (r.takeUntil v hmem)
      have h2 := r.length_takeUntil_le_length hmem
      omega
  have h := (hG.existsUnique_path c v).unique (hp.concat (hnot p (by omega)) hw)
    (hq.concat (hnot q (by omega)) hw')
  have h3 := congrArg SimpleGraph.Walk.penultimate h
  simpa using h3

/-- Adjacency in the graph of given arms. -/
theorem spokeGraph_adj {ι : Type*} (a : ι → ℕ∞) (v w : SpokeVertex a) :
    (spokeGraph a).Adj v w ↔ match v, w with
      | none, none => False
      | none, some q => q.2.1 = 0
      | some p, none => p.2.1 = 0
      | some p, some q => p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) := by
  rw [spokeGraph, SimpleGraph.fromRel_adj]
  rcases v with - | p <;> rcases w with - | q
  · simp
  · simp
  · simp
  · simp only [Option.some.injEq, reduceCtorEq, false_and, false_or, exists_eq_left']
    constructor
    · rintro ⟨-, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      exacts [⟨h, .inl h'⟩, ⟨h.symm, .inr h'⟩]
    · rintro ⟨h, h'⟩
      refine ⟨fun e => ?_, h'.imp (⟨h, ·⟩) (⟨h.symm, ·⟩)⟩
      rw [Option.some.inj e] at h'
      omega

/-- The graph of given arms is a spoke graph about its centre. -/
theorem isSpokeGraph_spokeGraph {ι : Type*} (a : ι → ℕ∞) : IsSpokeGraph (spokeGraph a) none := by
  refine ⟨isTree_of_rank none (fun v => v.elim 0 fun p => p.2.1 + 1) ?_ ?_ ?_, ?_⟩
  · rintro (- | ⟨i, k, hk⟩) (- | ⟨j, l, hl⟩) h <;> rw [spokeGraph_adj] at h <;>
      simp_all
    omega
  · rintro (- | ⟨i, k, hk⟩) h
    · exact absurd rfl h
    · rcases k with - | k
      · exact ⟨none, by rw [spokeGraph_adj], by simp⟩
      · refine ⟨some ⟨i, k, lt_of_le_of_lt (by exact_mod_cast k.le_succ) hk⟩, ?_, by simp⟩
        rw [spokeGraph_adj]
        exact ⟨rfl, .inr rfl⟩
  · rintro (- | ⟨i, k, hk⟩) (- | ⟨j, l, hl⟩) (- | ⟨j', l', hl'⟩) h h' hlt hlt' <;>
      rw [spokeGraph_adj] at h h' <;>
      simp only [Option.elim, not_lt_zero, add_lt_add_iff_right] at hlt hlt'
    · have h0 : k = 0 := h
      omega
    · have h0 : k = 0 := h'
      omega
    · obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, h'⟩ := h'
      obtain rfl : l = l' := by
        have h1 : k + 1 = l ∨ l + 1 = k := h
        have h2 : k + 1 = l' ∨ l' + 1 = k := h'
        omega
      rfl
  · rintro (- | ⟨i, k, hk⟩) h
    · exact absurd rfl h
    · have hsub : (spokeGraph a).neighborSet (some ⟨i, k, hk⟩) ⊆
          {if h : k = 0 then none else some ⟨i, k - 1, lt_of_le_of_lt (by simp) hk⟩,
            if h : ((k + 1 : ℕ) : ℕ∞) < a i then some ⟨i, k + 1, h⟩ else none} := by
        rintro (- | ⟨j, l, hl⟩) h <;> rw [SimpleGraph.mem_neighborSet, spokeGraph_adj] at h
        · have h0 : k = 0 := h
          simp [h0]
        · obtain ⟨rfl, h⟩ := h
          rcases (h : k + 1 = l ∨ l + 1 = k) with h1 | h1
          · obtain rfl : l = k + 1 := h1.symm
            right
            rw [dif_pos hl]
            rfl
          · obtain rfl : k = l + 1 := h1.symm
            left
            simp
      refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
      rw [Set.encard_singleton, one_add_one_eq_two]

/-- The names of the arms play no role. -/
theorem exists_iso_reindex {ι κ : Type*} (e : ι ≃ κ) (a : κ → ℕ∞) :
    ∃ f : spokeGraph (fun i => a (e i)) ≃g spokeGraph a, f none = none := by
  refine ⟨⟨Equiv.optionCongr (Equiv.sigmaCongrLeft (β := fun i => {k : ℕ // (k : ℕ∞) < a i}) e),
    ?_⟩, rfl⟩
  rintro (- | ⟨i, k, hk⟩) (- | ⟨j, l, hl⟩) <;> rw [spokeGraph_adj, spokeGraph_adj]
  · rfl
  · rfl
  · rfl
  · exact and_congr_left fun _ => e.injective.eq_iff

/-- The centre has one neighbour for each arm that has an edge. -/
theorem encard_neighborSet_none {ι : Type*} (a : ι → ℕ∞) :
    ((spokeGraph a).neighborSet none).encard = {i | a i ≠ 0}.encard := by
  have h : (spokeGraph a).neighborSet none =
      Set.range fun i : {i | a i ≠ 0} => (some ⟨i, 0, pos_iff_ne_zero.2 i.2⟩ :
        SpokeVertex a) := by
    ext w
    rcases w with - | ⟨j, l, hl⟩ <;> rw [SimpleGraph.mem_neighborSet, spokeGraph_adj]
    · simp
    · constructor
      · intro h
        obtain rfl : l = 0 := h
        exact ⟨⟨j, (pos_iff_ne_zero.1 hl)⟩, rfl⟩
      · rintro ⟨i, hi⟩
        have h1 := congrArg (Option.map fun p => p.2.1) hi
        simpa using h1.symm
  rw [h, ← Set.image_univ, Function.Injective.encard_image, Set.encard_univ, Set.encard]
  intro i j hij
  have h1 := congrArg (Option.map fun p => p.1) hij
  exact Subtype.ext (by simpa using h1)

/-- **The structure of spoke graphs**: a spoke graph is the graph of its arms, one for each
neighbour of the centre. -/
theorem exists_iso_spokeGraph (h : IsSpokeGraph G c) :
    ∃ (a : G.neighborSet c → ℕ∞) (e : G ≃g spokeGraph a), e c = none ∧
      ∀ i : G.neighborSet c, ∃ hi, e i = some ⟨i, 0, hi⟩ := by
  classical
  obtain ⟨hG, hval⟩ := h
  choose! par hadj hdist using fun v (hv : v ≠ c) => exists_parent hG hv
  have hpar : ∀ {v w}, G.Adj w v → G.dist c v = G.dist c w + 1 → par v = w := fun {v w} hw hd => by
    have hv : v ≠ c := by rintro rfl; simp at hd
    exact parent_unique hG (hadj v hv) hw (hdist v hv) hd
  have hzero : ∀ {v}, G.dist c v = 0 → v = c := fun {v} hv =>
    ((hG.connected.dist_eq_zero_iff).1 hv).symm
  -- the first vertex of the arm of `v`
  let arm : V → V := fun v => par^[G.dist c v - 1] v
  have harm : ∀ {v}, 2 ≤ G.dist c v → arm (par v) = arm v := fun {v} hv => by
    have hv' : v ≠ c := by rintro rfl; simp at hv
    have hd := hdist v hv'
    change par^[G.dist c (par v) - 1] (par v) = par^[G.dist c v - 1] v
    rw [← Function.iterate_succ_apply]
    congr 1
    omega
  have harm1 : ∀ {v}, G.dist c v = 1 → arm v = v := fun {v} hv => by
    change par^[G.dist c v - 1] v = v
    rw [hv]; rfl
  have hpos : ∀ {v}, v ≠ c → 0 < G.dist c v := fun {v} hv =>
    Nat.pos_of_ne_zero fun h0 => hv (hzero h0)
  have harmadj : ∀ {v}, v ≠ c → G.Adj c (arm v) := by
    have key : ∀ n v, G.dist c v = n + 1 → G.Adj c (arm v) := by
      intro n
      induction n with
      | zero =>
        intro v hv
        rw [harm1 hv]
        exact SimpleGraph.dist_eq_one_iff_adj.1 hv
      | succ n ih =>
        intro v hv
        have hv' : v ≠ c := by rintro rfl; simp at hv
        rw [← harm (by omega)]
        exact ih _ (by have := hdist v hv'; omega)
    intro v hv
    exact key (G.dist c v - 1) v (by have := hpos hv; omega)
  -- a vertex is determined by its arm and its distance
  have hinj : ∀ n v w, G.dist c v = n + 1 → G.dist c w = n + 1 → arm v = arm w → v = w := by
    intro n
    induction n with
    | zero =>
      intro v w hv hw hvw
      rwa [harm1 hv, harm1 hw] at hvw
    | succ n ih =>
      intro v w hv hw hvw
      have hv' : v ≠ c := by rintro rfl; simp at hv
      have hw' : w ≠ c := by rintro rfl; simp at hw
      have hdv := hdist v hv'
      have hdw := hdist w hw'
      have hp : par v = par w := ih _ _ (by omega) (by omega) (by
        rw [harm (by omega), harm (by omega), hvw])
      have hpc : par v ≠ c := by
        intro h0
        rw [h0, SimpleGraph.dist_self] at hdv
        omega
      have hdp := hdist _ hpc
      by_contra hne
      have hsub : ({par (par v), v, w} : Set V) ⊆ G.neighborSet (par v) := by
        rintro x (rfl | rfl | rfl)
        · exact (hadj _ hpc).symm
        · exact hadj _ hv'
        · rw [hp]
          exact hadj _ hw'
      have h1 : par (par v) ∉ ({v, w} : Set V) := by
        rintro (h0 | h0)
        · rw [h0] at hdp; omega
        · rw [h0] at hdp; omega
      have h3 := (Set.encard_le_encard hsub).trans (hval _ hpc)
      rw [Set.encard_insert_of_notMem h1, Set.encard_pair hne] at h3
      exact absurd h3 (by decide)
  -- the length of an arm
  let a : G.neighborSet c → ℕ∞ := fun i => ⨆ v : {v // v ≠ c ∧ arm v = i}, (G.dist c v : ℕ∞)
  have hlt : ∀ (i : G.neighborSet c) (k : ℕ),
      (k : ℕ∞) < a i ↔ ∃ v, v ≠ c ∧ arm v = i ∧ G.dist c v = k + 1 := by
    intro i k
    rw [lt_iSup_iff]
    constructor
    · rintro ⟨⟨v, hv, hvi⟩, hk⟩
      have hk' : k < G.dist c v := by exact_mod_cast hk
      obtain ⟨m, hm⟩ : ∃ m, G.dist c v = k + 1 + m := ⟨G.dist c v - (k + 1), by omega⟩
      clear hk hk'
      induction m generalizing v with
      | zero => exact ⟨v, hv, hvi, hm⟩
      | succ m ih =>
        have hd := hdist v hv
        refine ih (par v) (fun h0 => ?_) ?_ (by omega)
        · rw [h0, SimpleGraph.dist_self] at hd
          omega
        · rw [harm (by omega), hvi]
    · rintro ⟨v, hv, hvi, hk⟩
      exact ⟨⟨v, hv, hvi⟩, by rw [hk]; exact_mod_cast k.lt_succ_self⟩
  -- the coordinates of a vertex
  have hmem : ∀ {v} (hv : v ≠ c), ((G.dist c v - 1 : ℕ) : ℕ∞) < a ⟨arm v, harmadj hv⟩ :=
    fun {v} hv => (hlt _ _).2 ⟨v, hv, rfl, by have := hpos hv; omega⟩
  let f : V → SpokeVertex a := fun v =>
    if hv : v = c then none else some ⟨⟨arm v, harmadj hv⟩, G.dist c v - 1, hmem hv⟩
  have hfc : f c = none := dif_pos rfl
  have hfv : ∀ {v} (hv : v ≠ c), f v = some ⟨⟨arm v, harmadj hv⟩, G.dist c v - 1, hmem hv⟩ :=
    fun hv => dif_neg hv
  have hfi : ∀ (i : G.neighborSet c) k hk v, v ≠ c → arm v = i → G.dist c v = k + 1 →
      f v = some ⟨i, k, hk⟩ := by
    intro i k hk v hv hvi hd
    obtain rfl : i = ⟨arm v, harmadj hv⟩ := Subtype.ext hvi.symm
    obtain rfl : k = G.dist c v - 1 := by omega
    exact hfv hv
  have hbij : Function.Bijective f := by
    constructor
    · intro v w h
      by_cases hv : v = c <;> by_cases hw : w = c
      · rw [hv, hw]
      · rw [hv, hfc, hfv hw] at h
        cases h
      · rw [hw, hfc, hfv hv] at h
        cases h
      · rw [hfv hv, hfv hw] at h
        have h1 := congrArg (Option.map fun p => (p.1.1, p.2.1)) h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        have := hpos hv
        have := hpos hw
        exact hinj (G.dist c v - 1) v w (by omega) (by omega) h1.1
    · rintro (- | ⟨i, k, hk⟩)
      · exact ⟨c, hfc⟩
      · obtain ⟨v, hv, hvi, hd⟩ := (hlt i k).1 hk
        exact ⟨v, hfi i k hk v hv hvi hd⟩
  refine ⟨a, ⟨Equiv.ofBijective f hbij, fun {v w} => ?_⟩, hfc, fun i => ?_⟩
  · change (spokeGraph a).Adj (f v) (f w) ↔ G.Adj v w
    have hcadj : ∀ {w}, w ≠ c → ((spokeGraph a).Adj (f c) (f w) ↔ G.Adj c w) := fun {w} hw => by
      rw [hfc, hfv hw, spokeGraph_adj, ← SimpleGraph.dist_eq_one_iff_adj]
      have := hpos hw
      change G.dist c w - 1 = 0 ↔ _
      omega
    by_cases hv : v = c <;> by_cases hw : w = c
    · rw [hv, hw]
      simp
    · rw [hv]
      exact hcadj hw
    · rw [hw, SimpleGraph.adj_comm, G.adj_comm]
      exact hcadj hv
    · have hpv := hpos hv
      have hpw := hpos hw
      rw [hfv hv, hfv hw, spokeGraph_adj]
      change (_ ∧ (G.dist c v - 1 + 1 = G.dist c w - 1 ∨ G.dist c w - 1 + 1 = G.dist c v - 1)) ↔ _
      have hside : ∀ {v w}, v ≠ c → w ≠ c → arm v = arm w → G.dist c w = G.dist c v + 1 →
          G.Adj v w := fun {v w} hv hw hvw hd => by
        have hdw := hdist w hw
        have hv' := hpos hv
        have : par w = v := hinj (G.dist c v - 1) _ _ (by omega) (by omega) (by
          rw [harm (by omega), hvw])
        rw [← this]
        exact hadj w hw
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : arm v = arm w := congrArg Subtype.val h1
        rcases h2 with h2 | h2
        · exact hside hv hw h1' (by omega)
        · exact (hside hw hv h1'.symm (by omega)).symm
      · intro h
        rcases hG.dist_eq_dist_add_one_of_adj c h with hd | hd
        · refine ⟨Subtype.ext ?_, .inr (by omega)⟩
          change arm v = arm w
          rw [← harm (by omega : 2 ≤ G.dist c v), hpar h.symm hd]
        · refine ⟨Subtype.ext ?_, .inl (by omega)⟩
          change arm v = arm w
          rw [← harm (by omega : 2 ≤ G.dist c w), hpar h hd]
  · have h1 : G.dist c i = 1 := SimpleGraph.dist_eq_one_iff_adj.2 i.2
    have hic : (i : V) ≠ c := fun h0 => by rw [h0, SimpleGraph.dist_self] at h1; omega
    exact ⟨(hlt i 0).2 ⟨i, hic, harm1 h1, h1⟩, hfi i 0 _ i hic (harm1 h1) h1⟩

/-- A graph is a spoke graph with centre `c` exactly if it is isomorphic to the graph of some arms,
with `c` going to the centre. -/
theorem isSpokeGraph_iff :
    IsSpokeGraph G c ↔ ∃ (ι : Type u) (a : ι → ℕ∞) (e : G ≃g spokeGraph a), e c = none := by
  constructor
  · intro h
    obtain ⟨a, e, he, -⟩ := exists_iso_spokeGraph h
    exact ⟨_, a, e, he⟩
  · rintro ⟨ι, a, e, he⟩
    obtain ⟨h1, h2⟩ := isSpokeGraph_spokeGraph a
    refine ⟨e.isTree_iff.2 h1, fun v hv => ?_⟩
    have h3 : (spokeGraph a).neighborSet (e v) = e '' G.neighborSet v := by
      ext w
      obtain ⟨w, rfl⟩ := e.surjective w
      simp [e.map_adj_iff]
    have h4 := h2 (e v) fun h0 => hv (e.injective (h0.trans he.symm))
    rwa [h3, e.injective.encard_image] at h4

end Published3.SpokeGraph
