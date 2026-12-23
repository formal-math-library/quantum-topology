/-
Operations that replace a block of chords of neighbouring heights.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Exchange
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Crossing

/-!
# Block operations on layered states

A block operation brings the chords at given positions to the top, replaces them by other chords,
applies a morphism to their factors and renames the ends of the others.  If the morphism is passed
by every other chord, the operation may be computed wherever the block stands.

* `HandleCalculus.FreeBP.SwapData.sink`: a chord descends through a block.
* `HandleCalculus.FreeBP.ExchangeData.blockOp`: the operation of a block rule.
* `HandleCalculus.FreeBP.ExchangeData.blockOp_cls`: the operation on a block in any place.
-/

universe v u

namespace HandleCalculus.FreeBP

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- The chord `c` in place `k` descends through the chords `B` below it. -/
def sink (c : Chord) : List Chord → ℕ → E → E
  | [], _, x => x
  | b :: B, k, x => sink c B (k + 1) (S.swap c b k x)

/-- A chord that descends through a block keeps the state. -/
theorem cls_sink : ∀ (pre : List Chord) (c : Chord) (B post : List Chord) (x : E),
    S.Valid (pre ++ c :: (B ++ post), x) →
    S.Valid (pre ++ B ++ c :: post, S.sink c B pre.length x) ∧
      S.cls (pre ++ c :: (B ++ post), x) =
        S.cls (pre ++ B ++ c :: post, S.sink c B pre.length x)
  | pre, c, [], post, x => fun h => by
    simp only [List.nil_append, List.append_nil, sink] at h ⊢
    exact ⟨h, trivial⟩
  | pre, c, b :: B, post, x => fun h => by
    simp only [List.cons_append] at h ⊢
    have hx := h.exchange
    have e := cls_sink (pre ++ [b]) c B post (S.swap c b pre.length x) (by simpa using hx)
    simp only [List.append_assoc, List.length_append, List.length_singleton, List.cons_append,
      List.nil_append] at e
    simp only [sink, List.append_assoc, List.cons_append]
    exact ⟨e.1, (S.cls_exchange h).trans e.2⟩

end SwapData

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A : C}

/-- A rule replacing a block of `a` chords by `b` chords. -/
structure BlockRule (X : C) (a b : ℕ) where
  /-- The positions whose chords are brought to the top. -/
  ends : List ℕ
  /-- The chords that replace the block. -/
  out : List Chord → List Chord
  /-- The renaming of another chord. -/
  shift : List Chord → Chord → Chord
  /-- The morphism on the factors of the block. -/
  map : List Chord → (pow X a ⟶ pow X b)

namespace ExchangeData

variable (d : ExchangeData X) {a b : ℕ} (R : BlockRule X a b)

/-- The replacement of the block standing on top. -/
def blockRaw (s : Raw (Elem A X)) : Raw (Elem A X) :=
  (R.out (s.1.take a) ++ (s.1.drop a).map (R.shift (s.1.take a)),
    place 0 (R.map (s.1.take a)) s.2)

/-- The operation of a block rule on states. -/
def blockOp (A : C) : (d.swapData A).State → (d.swapData A).State :=
  (d.swapData A).liftKey R.ends fun s => (d.swapData A).cls (blockRaw R s)

/-- A block `B` of the layout with the other chords `rest` fits the rule `R`. -/
structure Fits (A : C) (B rest : List Chord) : Prop where
  length : B.length = a
  out_length : (R.out B).length = b
  key_block : B.Pairwise fun u v => posKey R.ends u < posKey R.ends v
  key_rest : ∀ u ∈ B, ∀ v ∈ rest, posKey R.ends u < posKey R.ends v
  good : Good (R.out B ++ rest.map (R.shift B))
  config : ∀ u ∈ rest, ∀ v ∈ rest, u ≠ v → SameConfig u v (R.shift B u) (R.shift B v)
  sink : ∀ c ∈ rest, ∀ (k : ℕ) (x : Elem A X), k + a + 1 ≤ x.1 →
    place k (R.map B) ((d.swapData A).sink c B k x) =
      (d.swapData A).sink (R.shift B c) (R.out B) k (place (k + 1) (R.map B) x)

variable {d R}

/-- Fitting ignores the order of the other chords. -/
theorem Fits.of_perm {B rest rest' : List Chord} (h : Fits d R A B rest)
    (e : rest.Perm rest') : Fits d R A B rest' where
  length := h.length
  out_length := h.out_length
  key_block := h.key_block
  key_rest u hu v hv := h.key_rest u hu v (e.mem_iff.2 hv)
  good := h.good.of_perm ((e.map _).append_left _)
  config u hu v hv := h.config u (e.mem_iff.2 hu) v (e.mem_iff.2 hv)
  sink c hc := h.sink c (e.mem_iff.2 hc)

/-- The replaced layout is valid. -/
theorem Fits.valid {B pre post : List Chord} (h : Fits d R A B (pre ++ post)) {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ B ++ post, x)) :
    (d.swapData A).Valid (pre.map (R.shift B) ++ R.out B ++ post.map (R.shift B),
      place pre.length (R.map B) x) := by
  have hg : (pre.map (R.shift B) ++ R.out B ++ post.map (R.shift B)).Perm
      (R.out B ++ (pre ++ post).map (R.shift B)) := by
    rw [List.map_append, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have hl : x.1 = (pre ++ B ++ post).length := hx.len
  refine ⟨h.good.of_perm hg.symm, ?_⟩
  have := h.length
  have := h.out_length
  simp only [List.length_append] at hl
  have e := place_fst (A := A) (k := pre.length) (R.map B) (x := x) (by omega)
  show (place pre.length (R.map B) x).1 = _
  simp only [List.length_append, List.length_map]
  omega

/-- The operation on a block that stands on top. -/
theorem blockOp_top {B rest : List Chord} (h : Fits d R A B rest) {x : Elem A X}
    (hx : (d.swapData A).Valid (B ++ rest, x)) :
    d.blockOp R A ((d.swapData A).cls (B ++ rest, x)) =
      (d.swapData A).cls (R.out B ++ rest.map (R.shift B), place 0 (R.map B) x) := by
  refine ((d.swapData A).liftKey_cls (fun l => l.Perm (B ++ rest) ∧ l.take a = B) ?_ hx
    ⟨List.Perm.refl _, List.take_left' h.length⟩).trans ?_
  · intro pre u v post y hy hok hp
    obtain ⟨hperm, htake⟩ := hok
    have hswap : (pre ++ v :: u :: post).Perm (pre ++ u :: v :: post) :=
      (List.Perm.swap u v post).append_left pre
    have hrest' : ((pre ++ u :: v :: post).drop a).Perm rest := by
      refine (List.perm_append_left_iff B).1 ?_
      conv_lhs => rw [← htake, List.take_append_drop]
      exact hperm
    have ha : a ≤ pre.length := by
      by_contra hlt
      push Not at hlt
      have hu : u ∈ B := by
        rw [← htake, List.mem_take_iff_getElem]
        exact ⟨pre.length, by simp; omega, by simp⟩
      have hpw : (B ++ (pre ++ u :: v :: post).drop a).Pairwise fun p q =>
          p ∈ B → posKey R.ends p < posKey R.ends q := by
        refine List.pairwise_append.2 ⟨h.key_block.imp fun {p q} hk (_ : p ∈ B) => hk, ?_,
          fun p _ q hq hp => h.key_rest p hp q (hrest'.mem_iff.1 hq)⟩
        refine List.pairwise_of_forall_mem_list fun p hp q _ hpB => ?_
        have := h.key_rest p hpB p (hrest'.mem_iff.1 hp)
        omega
      have e : B ++ (pre ++ u :: v :: post).drop a = pre ++ u :: v :: post := by
        rw [← htake, List.take_append_drop]
      rw [e] at hpw
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 v (by simp) hu
      omega
    obtain ⟨i, hi⟩ : ∃ i, pre.length = i + a := ⟨pre.length - a, by omega⟩
    have htake' : (pre ++ v :: u :: post).take a = B := by
      rw [List.take_append_of_le_length ha] at htake ⊢
      exact htake
    refine ⟨⟨hswap.trans hperm, htake'⟩, ?_⟩
    have hpre : pre = B ++ pre.drop a := by
      rw [List.take_append_of_le_length ha] at htake
      conv_lhs => rw [← List.take_append_drop a pre, htake]
    have hrest : (pre.drop a ++ u :: v :: post).Perm rest := by
      rw [← List.drop_append_of_le_length ha]
      exact hrest'
    have hF := h.of_perm hrest.symm
    have hv : (d.swapData A).Valid
        ((R.out B ++ (pre.drop a).map (R.shift B)) ++
          R.shift B u :: R.shift B v :: post.map (R.shift B), place 0 (R.map B) y) := by
      have hy' : (d.swapData A).Valid ([] ++ B ++ (pre.drop a ++ u :: v :: post), y) := by
        rw [List.nil_append, ← List.append_assoc, ← hpre]
        exact hy
      simpa using hF.valid (pre := []) hy'
    simp only [blockRaw, htake, htake', List.drop_append_of_le_length ha, List.map_append,
      List.map_cons]
    simp only [← List.append_assoc]
    have hne : u ≠ v := by
      have := hy.good.nodup
      simp [List.nodup_append] at this
      tauto
    have hmu : u ∈ rest := hrest.mem_iff.1 (by simp)
    have hmv : v ∈ rest := hrest.mem_iff.1 (by simp)
    rw [(d.swapData A).cls_exchange hv]
    congr 1
    refine Prod.ext rfl ?_
    simp only [List.length_append, List.length_map, List.length_drop, hF.out_length]
    show place 0 (R.map B) (place pre.length (twoMap (d.exch u v)) y) =
      place _ (twoMap (d.exch (R.shift B u) (R.shift B v))) (place 0 (R.map B) y)
    have hpair : IsPair u v := hy.good.isPair (by simp) (by simp) hne
    have hpair' : IsPair (R.shift B u) (R.shift B v) := by
      refine hv.good.isPair (by simp) (by simp) ?_
      have := hv.good.nodup
      simp [List.nodup_append] at this
      tauto
    rw [d.exch_congr hpair hpair' (h.config u hmu v hmv hne), hi,
      show b + (i + a - a) = i + b + 0 by omega]
    have hlen : y.1 = (pre ++ u :: v :: post).length := hy.len
    simp only [List.length_append, List.length_cons] at hlen
    exact place_comm (i := i) (j := 0) (R.map B) _ (by omega)
  · simp only [blockRaw, List.take_left' h.length, List.drop_left' h.length]

/-- The operation may be computed wherever the block stands. -/
theorem blockOp_cls : ∀ (n : ℕ) {B pre post : List Chord}, pre.length = n →
    Fits d R A B (pre ++ post) →
    ∀ {x : Elem A X}, (d.swapData A).Valid (pre ++ B ++ post, x) →
    d.blockOp R A ((d.swapData A).cls (pre ++ B ++ post, x)) =
      (d.swapData A).cls (pre.map (R.shift B) ++ R.out B ++ post.map (R.shift B),
        place pre.length (R.map B) x)
  | 0, B, pre, post => fun hn h x hx => by
    obtain rfl := List.length_eq_zero_iff.1 hn
    simp only [List.nil_append] at h hx ⊢
    exact blockOp_top h hx
  | n + 1, B, pre, post => fun hn h x hx => by
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre, c, rfl⟩
    · simp at hn
    simp only [List.concat_eq_append] at hn h hx ⊢
    have hn' : pre.length = n := by simpa using hn
    have hx' : (d.swapData A).Valid (pre ++ c :: (B ++ post), x) := by simpa using hx
    obtain ⟨hs, e⟩ := (d.swapData A).cls_sink pre c B post x hx'
    have hF : Fits d R A B (pre ++ c :: post) := by simpa using h
    have hout := h.valid hx
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_append, List.length_singleton] at hout ⊢
    have e' := ((d.swapData A).cls_sink _ _ _ _ _ hout).2
    simp only [List.cons_append] at e' ⊢
    rw [show (pre ++ [c]).length = pre.length + 1 by simp] at *
    rw [e,
      blockOp_cls n hn' hF hs, e', List.length_map]
    congr 1
    refine Prod.ext (by simp) ?_
    refine h.sink c (by simp) pre.length x ?_
    have := hx'.len
    have := h.length
    simp only [List.length_append, List.length_cons] at *
    show pre.length + a + 1 ≤ (d.swapData A).len x
    omega

end ExchangeData

end HandleCalculus.FreeBP
