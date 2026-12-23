import Canon.Lemmas.Jacobi.Resolution.Slide

/-!
# The value of a state does not depend on the choice of sites

The value of a state is the STU relation at any of its sites. Two sites at different vertices
commute. Two sites at one vertex are compared through a site at another vertex, if there is one.
Otherwise either the third edge of the vertex also leads to an end, and then the two values agree
by the four-term relation, or it leads to vertices without sites, and then both values are zero,
the block hanging on this edge being movable past its neighbour.

## Main statements

* `Jacobi.Diagram.resolve_eq_resolveAt`: the value is the STU relation at any site.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {G : Diagram V L}
variable {k : Type*} [CommRing k]

/-- Two sites at different vertices give the same value. -/
theorem resolveAt_eq_of_ne {n : ℕ} (hind : G.IndependentUpTo k n) {R : Finset V}
    {ls : List (HalfEdge V L)} (hR : R.card ≤ n + 1) (hS : G.IsState R ls) {s t : V × Fin 3}
    (hs : G.IsSite R ls s) (ht : G.IsSite R ls t) (hne : s.1 ≠ t.1) :
    G.resolveAt k R ls s = G.resolveAt k R ls t := by
  have hh : G.pair (Sum.inl s) ≠ G.pair (Sum.inl t) := fun e =>
    hne (congrArg Prod.fst (Sum.inl_injective (G.pair_injective e)))
  have second : ∀ {a b : V × Fin 3}, G.IsSite R ls a → G.IsSite R ls b → a.1 ≠ b.1 →
      G.pair (Sum.inl a) ≠ G.pair (Sum.inl b) → ∀ l : List (HalfEdge V L),
      G.IsState (R.erase a.1) (replaceEnd (G.pair (Sum.inl a)) l ls) →
      G.resolve k (R.erase a.1) (replaceEnd (G.pair (Sum.inl a)) l ls) =
        G.resolveAt k (R.erase a.1) (replaceEnd (G.pair (Sum.inl a)) l ls) b := by
    intro a b ha hb hab hab' l hst
    refine hind _ _ ?_ hst b ⟨Finset.mem_erase.mpr ⟨Ne.symm hab, hb.1⟩, ?_⟩
    · rw [Finset.card_erase_of_mem ha.1]; omega
    · exact mem_replaceEnd.mpr (Or.inl ⟨hb.2, Ne.symm hab'⟩)
  have hold : ∀ {a b : V × Fin 3}, G.IsSite R ls a → G.IsSite R ls b →
      ∀ l : List (HalfEdge V L), l.Perm (newEnds b) → G.pair (Sum.inl a) ∉ l := by
    intro a b ha hb l hl e
    obtain ⟨j, -, e'⟩ := mem_newEnds.mp (hl.mem_iff.mp e)
    exact hS.notMem (b.1, j) hb.1 (e' ▸ ha.2)
  have hcomm : ∀ l l' : List (HalfEdge V L), l.Perm (newEnds s) → l'.Perm (newEnds t) →
      replaceEnd (G.pair (Sum.inl t)) l' (replaceEnd (G.pair (Sum.inl s)) l ls) =
        replaceEnd (G.pair (Sum.inl s)) l (replaceEnd (G.pair (Sum.inl t)) l' ls) :=
    fun l l' hl hl' => replaceEnd_comm hh (hold ht hs l hl) (hold hs ht l' hl') ls
  rw [resolveAt, resolveAt,
    second hs ht hne hh _ (hS.resolve hs),
    second hs ht hne hh _ (hS.resolve_reverse hs),
    second ht hs hne.symm hh.symm _ (hS.resolve ht),
    second ht hs hne.symm hh.symm _ (hS.resolve_reverse ht)]
  simp only [resolveAt, Finset.erase_right_comm (a := s.1) (b := t.1),
    hcomm _ _ (List.Perm.refl _) (List.Perm.refl _),
    hcomm _ _ (List.Perm.refl _) (List.reverse_perm _),
    hcomm _ _ (List.reverse_perm _) (List.Perm.refl _),
    hcomm _ _ (List.reverse_perm _) (List.reverse_perm _)]
  abel

/-- The three slots of a vertex, named from slot `i`. -/
theorem fin_three_shift (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  revert i; decide

omit [DecidableEq V] [DecidableEq L] in
/-- A naming that gives the edge through `r` the name `0`, the edge through `c` the name `1` and
every other edge a name of its own distinguishes exactly the edges. -/
theorem naming_eq_iff [DecidableEq (HalfEdge V L)] (r c x y : HalfEdge V L) :
    ((if x = r ∨ x = G.pair r then 0 else if x = c ∨ x = G.pair c then 1 else G.edgeName x + 2) =
      if y = r ∨ y = G.pair r then 0 else if y = c ∨ y = G.pair c then 1 else G.edgeName y + 2) ↔
      y = x ∨ y = G.pair x := by
  have h : ∀ z w : HalfEdge V L, (z = w ∨ z = G.pair w) ↔ G.edgeName w = G.edgeName z :=
    fun z w => (G.edgeName_eq_iff w z).symm
  simp only [h]
  split_ifs <;> constructor <;> intro e <;> first | exact e.elim | omega

/-- Two sites at the slots `i`, `i + 1` of a vertex at which all sites lie, when no other
vertex is left: the four-term relation. -/
theorem resolveAt_eq_succ_of_chords {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls)
    {v : V} {i : Fin 3} (hR : R.erase v = ∅) (hA : G.IsSite R ls (v, i))
    (hB : G.IsSite R ls (v, i + 1)) :
    G.resolveAt k R ls (v, i) = G.resolveAt k R ls (v, i + 1) := by
  obtain ⟨e11, e12, -, -⟩ := fin_three_shift i
  obtain ⟨d1, d2, d3⟩ := fin_three_add_ne i
  set a : HalfEdge V L := Sum.inl (v, i) with ha
  set b : HalfEdge V L := Sum.inl (v, i + 1) with hb
  set c : HalfEdge V L := Sum.inl (v, i + 2) with hc
  have hA' : G.pair a ∈ ls := hA.2
  have hB' : G.pair b ∈ ls := hB.2
  have slot : ∀ j, Sum.inl (v, j) ∉ ls := fun j => hS.notMem (v, j) hA.1
  have hab : a ≠ b := by simp [ha, hb, Ne.symm d1]
  have hac : a ≠ c := by simp [ha, hc, Ne.symm d2]
  have hbc : b ≠ c := by simp [hb, hc, Ne.symm d3]
  let f : HalfEdge V L → ℕ := fun x =>
    if x = a ∨ x = G.pair a ∨ x = b ∨ x = G.pair b then 0
    else if x = c ∨ x = G.pair c then 1 else G.edgeName x + 2
  -- the values of `f` agree exactly on the edges, among the ends after resolving one site
  have hker : ∀ (p : HalfEdge V L), p = a ∨ p = b →
      ∀ x y : HalfEdge V L, x ≠ p → x ≠ G.pair p → y ≠ p → y ≠ G.pair p →
      (f x = f y ↔ y = x ∨ y = G.pair x) := by
    intro p hp
    obtain ⟨r, hpr⟩ : ∃ r, ∀ x, (x ≠ p ∧ x ≠ G.pair p) →
        ((x = a ∨ x = G.pair a ∨ x = b ∨ x = G.pair b) ↔ (x = r ∨ x = G.pair r)) := by
      rcases hp with rfl | rfl
      · exact ⟨b, fun x hx => by
          rw [eq_false hx.1, eq_false hx.2, false_or, false_or]⟩
      · exact ⟨a, fun x hx => by
          rw [eq_false hx.1, eq_false hx.2, or_false, or_false]⟩
    intro x y hx hx' hy hy'
    have fx : ∀ z, z ≠ p → z ≠ G.pair p → f z =
        if z = r ∨ z = G.pair r then 0 else if z = c ∨ z = G.pair c then 1
        else G.edgeName z + 2 := fun z hz hz' => if_congr (hpr z ⟨hz, hz'⟩) rfl rfl
    rw [fx x hx hx', fx y hy hy']
    exact naming_eq_iff r c x y
  -- the values at the two sites, in this naming
  have hfa : f a = 0 := if_pos (Or.inl rfl)
  have hfb : f b = 0 := if_pos (Or.inr (Or.inr (Or.inl rfl)))
  have hfA : f (G.pair a) = 0 := if_pos (Or.inr (Or.inl rfl))
  have hfB : f (G.pair b) = 0 := if_pos (Or.inr (Or.inr (Or.inr rfl)))
  have hfc : f c = 1 := by
    refine (if_neg ?_).trans (if_pos (Or.inl rfl))
    rintro (e | e | e | e)
    · exact hac e.symm
    · exact slot _ (e ▸ hA' : c ∈ ls)
    · exact hbc e.symm
    · exact slot _ (e ▸ hB' : c ∈ ls)
  set w := ls.map f with hw
  have value : ∀ (p : HalfEdge V L), p = a ∨ p = b → ∀ l : List (HalfEdge V L),
      (∀ x ∈ l, x ∈ [a, b, c] ∧ x ≠ p) →
      G.resolve k (R.erase v) (replaceEnd (G.pair p) l ls) =
        Space.ofWords k fun _ : Fin 1 => (replaceEnd (G.pair p) l ls).map f := by
    intro p hp l hl
    rw [hR, resolve_empty]
    refine (G.chordWord_eq k fun x hx y hy => ?_).symm
    have hP : G.pair p ∈ ls := by rcases hp with rfl | rfl <;> assumption
    have hmem : ∀ z ∈ replaceEnd (G.pair p) l ls, z ≠ p ∧ z ≠ G.pair p := by
      intro z hz
      rcases mem_replaceEnd.mp hz with ⟨hz, hz'⟩ | ⟨-, hz⟩
      · refine ⟨fun e => ?_, hz'⟩
        rw [e] at hz
        rcases hp with rfl | rfl <;> exact slot _ hz
      · refine ⟨(hl z hz).2, fun e => ?_⟩
        obtain ⟨hz1, -⟩ := hl z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with rfl | rfl | rfl <;> exact slot _ (e ▸ hP)
    exact hker p hp x y (hmem x hx).1 (hmem x hx).2 (hmem y hy).1 (hmem y hy).2
  have ins : ∀ (P : HalfEdge V L) (A B : List (HalfEdge V L)), ls = A ++ P :: B → P ∉ A → P ∉ B →
      ∀ x y, f P = 0 →
      (f x = 1 ∧ f y = 0 → (fun _ : Fin 1 => (replaceEnd P [x, y] ls).map f) =
        insertAt (fun _ : Fin 1 => w) 0 A.length 1) ∧
      (f x = 0 ∧ f y = 1 → (fun _ : Fin 1 => (replaceEnd P [x, y] ls).map f) =
        insertAt (fun _ : Fin 1 => w) 0 (A.length + 1) 1) := by
    intro P A B hls hPA hPB x y hP
    have e1 : w = A.map f ++ 0 :: B.map f := by
      rw [hw, hls, List.map_append, List.map_cons, hP]
    constructor <;> rintro ⟨hx, hy⟩ <;> funext z <;> obtain rfl : z = 0 := Subsingleton.elim _ _ <;>
      rw [hls, replaceEnd_eq_append _ hPA hPB] <;> unfold insertAt <;> rw [Function.update_self]
    · rw [e1, show A.length = (A.map f).length from (List.length_map ..).symm, insertIdx_append_length]
      simp [hx, hy]
    · rw [e1, show A.map f ++ 0 :: B.map f = (A.map f ++ [0]) ++ B.map f by simp,
        show A.length + 1 = (A.map f ++ [0]).length by simp, insertIdx_append_length]
      simp [hx, hy]
  obtain ⟨A, B, hlsA, hA1, hA2⟩ := exists_split_of_mem hS.nodup hA'
  obtain ⟨A', B', hlsB, hB1, hB2⟩ := exists_split_of_mem hS.nodup hB'
  have hposA : w[A.length]? = some 0 := by
    rw [hw, hlsA, List.map_append, List.getElem?_append_right (by simp)]
    simp [hfA]
  have hposB : w[A'.length]? = some 0 := by
    rw [hw, hlsB, List.map_append, List.getElem?_append_right (by simp)]
    simp [hfB]
  have hne : ((0 : Fin 1), A.length) ≠ ((0 : Fin 1), A'.length) := by
    intro e
    have hl : A.length = A'.length := congrArg Prod.snd e
    have h1 : ls[A.length]? = some (G.pair a) := by rw [hlsA]; simp
    have h2 : ls[A'.length]? = some (G.pair b) := by rw [hlsB]; simp
    rw [hl, h2] at h1
    exact hab (G.pair_injective (Option.some.inj h1).symm)
  have hmiss : IsCodeMissing (fun _ : Fin 1 => w) 1 := by
    refine IsCodeMissing.of_isCode_insertAt (c := 0) (p := A.length) ?_ ?_
    · rw [hw, hlsA]
      simp
    rw [← ((ins _ A B hlsA hA1 hA2 c b hfA).1 ⟨hfc, hfb⟩), isCode_iff_flat, flat_fin_one]
    have hst := hS.resolve hA
    rw [show R.erase (v, i).1 = ∅ from hR] at hst
    refine G.isCode_map_of_closed hst.nodup (fun x hx => hst.pair_mem_of_empty hx) ?_
    intro x hx y hy
    have hmem : ∀ z ∈ replaceEnd (G.pair a) [c, b] ls, z ≠ a ∧ z ≠ G.pair a := by
      intro z hz
      rcases mem_replaceEnd.mp hz with ⟨hz, hz'⟩ | ⟨-, hz⟩
      · exact ⟨fun e => slot _ (e ▸ hz), hz'⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨hac.symm, fun e => slot _ (e ▸ hA')⟩
        · exact ⟨hab.symm, fun e => slot _ (e ▸ hA')⟩
    exact hker a (Or.inl rfl) x y (hmem x hx).1 (hmem x hx).2 (hmem y hy).1 (hmem y hy).2
  have rel := Space.fourTerm_relation k hmiss (a := 0) (c₁ := 0) (c₂ := 0) hposA hposB hne
  have hmemA : ∀ x ∈ [c, b], x ∈ [a, b, c] ∧ x ≠ a := by simp [hab.symm, hac.symm]
  have hmemA' : ∀ x ∈ [b, c], x ∈ [a, b, c] ∧ x ≠ a := by simp [hab.symm, hac.symm]
  have hmemB : ∀ x ∈ [a, c], x ∈ [a, b, c] ∧ x ≠ b := by simp [hab, hbc.symm]
  have hmemB' : ∀ x ∈ [c, a], x ∈ [a, b, c] ∧ x ≠ b := by simp [hab, hbc.symm]
  simp only [resolveAt, newEnds, e11, e12, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rw [value a (Or.inl rfl) [c, b] hmemA,
    value a (Or.inl rfl) [b, c] hmemA',
    value b (Or.inr rfl) [a, c] hmemB,
    value b (Or.inr rfl) [c, a] hmemB',
    (ins _ A B hlsA hA1 hA2 c b hfA).1 ⟨hfc, hfb⟩, (ins _ A B hlsA hA1 hA2 b c hfA).2 ⟨hfb, hfc⟩,
    (ins _ A' B' hlsB hB1 hB2 a c hfB).2 ⟨hfa, hfc⟩, (ins _ A' B' hlsB hB1 hB2 c a hfB).1 ⟨hfc, hfa⟩]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ rel
  abel

/-- Two sites at the slots `i`, `i + 1` of a vertex at which all sites lie give the same
value. -/
theorem resolveAt_eq_succ {n : ℕ} (hind : G.IndependentUpTo k n) {R : Finset V}
    {ls : List (HalfEdge V L)} (hR : R.card ≤ n + 1) (hS : G.IsState R ls) {v : V} {i : Fin 3}
    (hv : ∀ t, G.IsSite R ls t → t.1 = v) (hA : G.IsSite R ls (v, i))
    (hB : G.IsSite R ls (v, i + 1)) :
    G.resolveAt k R ls (v, i) = G.resolveAt k R ls (v, i + 1) := by
  obtain ⟨e11, e12, -, -⟩ := fin_three_shift i
  obtain ⟨d1, d2, d3⟩ := fin_three_add_ne i
  have hA' : G.pair (Sum.inl (v, i)) ∈ ls := hA.2
  have hB' : G.pair (Sum.inl (v, i + 1)) ∈ ls := hB.2
  have hcard : (R.erase v).card ≤ n := by
    rw [Finset.card_erase_of_mem hA.1]; omega
  -- a slot of another vertex leads neither to an end nor to a slot of the two sites
  have other : ∀ t : V × Fin 3, t.1 ∈ R.erase v → G.pair (Sum.inl t) ∉ ls :=
    fun t ht e => (Finset.mem_erase.mp ht).1 (hv t ⟨(Finset.mem_erase.mp ht).2, e⟩)
  have nosite : ∀ t : V × Fin 3, t.1 ∈ R.erase v → ∀ j,
      G.pair (Sum.inl (v, j)) ∈ ls → G.pair (Sum.inl t) ≠ Sum.inl (v, j) := by
    intro t ht j hj e
    rw [← e, G.pair_pair] at hj
    exact hS.notMem t (Finset.mem_of_mem_erase ht) hj
  by_cases hC : G.pair (Sum.inl (v, i + 2)) ∈ ls
  · by_cases h0 : R.erase v = ∅
    · exact resolveAt_eq_succ_of_chords hS h0 hA hB
    · have hall : ∀ j, G.pair (Sum.inl (v, j)) ∈ ls := fun j => by
        rcases fin_three_cases i j with e | e | e <;> rw [e] <;> assumption
      have zero : ∀ (j : Fin 3) (l : List (HalfEdge V L)), l.Perm (newEnds (v, j)) →
          G.resolve k (R.erase v) (replaceEnd (G.pair (Sum.inl (v, j))) l ls) = 0 := by
        intro j l hl
        refine G.resolve_eq_zero k h0 fun t ⟨ht, htm⟩ => ?_
        rcases mem_replaceEnd.mp htm with ⟨h, -⟩ | ⟨-, h⟩
        · exact other t ht h
        · obtain ⟨j', -, e⟩ := mem_newEnds.mp (hl.mem_iff.mp h)
          exact nosite t ht j' (hall j') e
      simp only [resolveAt]
      rw [zero i _ (List.Perm.refl _), zero i _ (List.reverse_perm _),
        zero (i + 1) _ (List.Perm.refl _), zero (i + 1) _ (List.reverse_perm _)]
  · -- the block hanging on the third edge
    obtain ⟨t, ht, et⟩ : ∃ t : V × Fin 3, t.1 ∈ R.erase v ∧
        G.pair (Sum.inl (v, i + 2)) = Sum.inl t := by
      rcases hS.closed _ (Or.inr ⟨(v, i + 2), hA.1, rfl⟩) with e | ⟨t, ht, e⟩
      · exact absurd e hC
      · refine ⟨t, Finset.mem_erase.mpr ⟨fun et => ?_, ht⟩, e⟩
        obtain ⟨u, j⟩ := t
        obtain rfl : u = v := et
        have e' := G.pair_eq_iff.mp e
        rcases fin_three_cases i j with ej | ej | ej <;> rw [ej] at e e'
        · exact hS.notMem (u, i + 2) hA.1 (e'.symm ▸ hA')
        · exact hS.notMem (u, i + 2) hA.1 (e'.symm ▸ hB')
        · exact G.pair_ne _ e
    have hW : G.IsLiveClosed (R.erase v) [Sum.inl (v, i + 2)] := by
      rintro x (hx | ⟨s, hs, rfl⟩)
      · rw [List.mem_singleton.mp hx, et]
        exact Or.inr ⟨t, ht, rfl⟩
      · rcases hS.closed _ (Or.inr ⟨s, Finset.mem_of_mem_erase hs, rfl⟩) with e | ⟨u, hu, e⟩
        · exact absurd e (other s hs)
        · obtain ⟨u, j⟩ := u
          by_cases huv : u = v
          · subst huv
            rcases fin_three_cases i j with ej | ej | ej <;> rw [ej] at e
            · exact absurd e (nosite s hs _ hA')
            · exact absurd e (nosite s hs _ hB')
            · exact Or.inl (by simp [e])
          · exact Or.inr ⟨(u, j), Finset.mem_erase.mpr ⟨huv, hu⟩, e⟩
    have slide : ∀ (j : Fin 3), G.IsSite R ls (v, j) → ∀ q : HalfEdge V L,
        ([Sum.inl (v, i + 2), q] : List (HalfEdge V L)).Perm (newEnds (v, j)) →
        G.resolve k (R.erase v) (replaceEnd (G.pair (Sum.inl (v, j))) [Sum.inl (v, i + 2), q] ls) =
          G.resolve k (R.erase v)
            (replaceEnd (G.pair (Sum.inl (v, j))) [q, Sum.inl (v, i + 2)] ls) := by
      intro j hj q hq
      obtain ⟨A, B, hls, hA1, hA2⟩ := exists_split_of_mem hS.nodup hj.2
      have hst := (hS.resolve hj).perm (replaceEnd_perm_of_perm _ hq.symm _)
      rw [hls, replaceEnd_eq_append _ hA1 hA2, replaceEnd_eq_append _ hA1 hA2] at *
      have hst' : G.IsState (R.erase v) (A ++ [Sum.inl (v, i + 2)] ++ q :: B) := by
        simpa using hst
      simpa using resolve_slide hind hcard hst' (Finset.Subset.refl _) hW
    simp only [resolveAt, newEnds, e11, e12, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    rw [slide i hA (Sum.inl (v, i + 1)) (List.Perm.refl _),
      slide (i + 1) hB (Sum.inl (v, i)) (by
        simp only [newEnds, e11, e12]
        exact List.Perm.swap _ _ _)]
    abel

/-- The value of a state is the STU relation at any of its sites. -/
theorem independentUpTo : ∀ n, G.IndependentUpTo k n
  | 0 => fun R ls hR _ s hs => absurd (Finset.card_pos.mpr ⟨_, hs.1⟩) (by omega)
  | n + 1 => by
    intro R ls hR hS s hs
    have hind := independentUpTo n
    obtain ⟨t, ht, e⟩ := G.exists_resolve_eq_resolveAt k ⟨s, hs⟩
    rw [e]
    by_cases hne : t.1 = s.1
    swap
    · exact resolveAt_eq_of_ne hind hR hS ht hs hne
    by_cases h3 : ∃ r, G.IsSite R ls r ∧ r.1 ≠ t.1
    · obtain ⟨r, hr, hrt⟩ := h3
      exact (resolveAt_eq_of_ne hind hR hS ht hr hrt.symm).trans
        (resolveAt_eq_of_ne hind hR hS hr hs fun e => hrt (e.trans hne.symm))
    have hv : ∀ r, G.IsSite R ls r → r.1 = t.1 := fun r hr =>
      by_contra fun e => h3 ⟨r, hr, e⟩
    obtain ⟨v, i⟩ := t
    obtain ⟨u, j⟩ := s
    obtain rfl : v = u := hne
    rcases fin_three_cases i j with ej | ej | ej <;> rw [ej] at hs ⊢
    · exact resolveAt_eq_succ hind hR hS hv ht hs
    · have e' : i + 2 + 1 = i := (fin_three_shift i).2.2.1
      have h := resolveAt_eq_succ hind hR hS hv hs (e'.symm ▸ ht)
      rw [e'] at h
      exact h.symm

/-- The value of a state is the STU relation at any of its sites. -/
theorem resolve_eq_resolveAt {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls)
    {s : V × Fin 3} (hs : G.IsSite R ls s) : G.resolve k R ls = G.resolveAt k R ls s :=
  independentUpTo R.card R ls le_rfl hS s hs

end Diagram

end Jacobi
