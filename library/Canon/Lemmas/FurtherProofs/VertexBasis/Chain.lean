/-
Chains of combinations of segments and of runs of vectors of norm two.
-/
import Canon.Lemmas.FurtherProofs.VertexBasis.Form

/-!
# Chains with linear ends

A list of combinations of segments and of runs of vectors of norm two, all with linear ends, is a
chain for all values of the parameters if finitely many comparisons of coefficients hold.

## Main definitions

* `FurtherProofs.VertexBasis.Item`: a combination or a run; `IsItems` reads a list of vectors.
* `FurtherProofs.VertexBasis.isChain`: the comparisons.

## Main statements

* `FurtherProofs.VertexBasis.isChainList_of_isChain`: they make the list a chain.
-/

namespace FurtherProofs.VertexBasis

open Greene Matrix

variable {n a b c : ℕ}

/-- Whether two forms are equal. -/
def Form.same (f g : Form) : Bool :=
  f.k.beq g.k && (f.a.beq g.a && (f.b.beq g.b && f.c.beq g.c))

/-- Equal forms have equal values. -/
theorem Form.eval_eq {f g : Form} (h : f.same g = true) : f.eval a b c = g.eval a b c := by
  simp only [same, Bool.and_eq_true, Nat.beq_eq] at h
  rw [eval, eval, h.1, h.2.1, h.2.2.1, h.2.2.2]

namespace Comb

/-- Whether two combinations of segments up to `N` have comparable ends. -/
def comparable (N : Form) (J K : Comb) : Bool :=
  J.all fun p => p.e.le N.succ && K.all fun q => fits p q

/-- Whether two combinations are orthogonal. -/
def orth (N : Form) (J K : Comb) : Bool :=
  comparable N J K && (count false J K).same (count true J K)

/-- Whether two combinations pair to `-1`. -/
def adj (N : Form) (J K : Comb) : Bool :=
  comparable N J K && (count false J K).succ.same (count true J K)

variable {N : Form} {J K : Comb}

/-- The pairing of comparable combinations. -/
theorem dotProduct_eq (hN : N.eval a b c = n) (h : comparable N J K = true) :
    (vec a b c J : Fin (n + 1) → ℤ) ⬝ᵥ vec a b c K =
      ((count false J K).eval a b c : ℤ) - (count true J K).eval a b c := by
  have h' := fun p hp => Bool.and_eq_true_iff.1 (List.all_eq_true.1 h p hp)
  refine vec_dotProduct_vec (List.all_eq_true.2 fun p hp => (h' p hp).2) fun p hp => ?_
  rw [← hN, ← Form.eval_succ]
  exact Form.eval_le (h' p hp).1

/-- Orthogonal combinations. -/
theorem dotProduct_eq_zero (hN : N.eval a b c = n) (h : orth N J K = true) :
    (vec a b c J : Fin (n + 1) → ℤ) ⬝ᵥ vec a b c K = 0 := by
  rw [orth, Bool.and_eq_true] at h
  rw [dotProduct_eq hN h.1, Form.eval_eq h.2, sub_self]

/-- Neighbours in a chain. -/
theorem dotProduct_eq_neg_one (hN : N.eval a b c = n) (h : adj N J K = true) :
    (vec a b c J : Fin (n + 1) → ℤ) ⬝ᵥ vec a b c K = -1 := by
  rw [adj, Bool.and_eq_true] at h
  rw [dotProduct_eq hN h.1, ← Form.eval_eq h.2, Form.eval_succ]
  push_cast
  ring

/-- How many pieces end before `t` (or start at `t`, with the other sign), for one sign. -/
def ends (sg : Bool) (t : Form) : Comb → ℕ
  | [] => 0
  | p :: J => (bif (bif p.neg ^^ sg then p.s else p.e).same t then 1 else 0) + ends sg t J

/-- Whether an end of a segment is `t` or lies outside the indices from `s` to `e`. -/
def avoids (t s e u : Form) : Bool := u.same t || (u.succ.le s || e.le u)

/-- Whether all ends of a combination are `t` or lie outside the indices from `s` to `e`. -/
def clear (t s e : Form) (J : Comb) : Bool :=
  J.all fun p => p.s.le p.e && (avoids t s e p.s && avoids t s e p.e)

/-- An end that is `t` or outside, as a value. -/
theorem ite_of_avoids {t s e u : Form} (h : avoids t s e u = true) {i : ℕ}
    (hs : s.eval a b c ≤ i) (he : i < e.eval a b c) :
    (if i = u.eval a b c then 1 else 0 : ℤ) =
      if i = t.eval a b c then bif u.same t then 1 else 0 else 0 := by
  rw [avoids, Bool.or_eq_true, Bool.or_eq_true] at h
  cases hu : u.same t
  · rw [hu] at h
    rw [cond_false, ite_self, if_neg]
    rintro rfl
    rcases h with h | h | h
    · cases h
    · have := Form.eval_le (a := a) (b := b) (c := c) h
      rw [Form.eval_succ] at this
      omega
    · have := Form.eval_le (a := a) (b := b) (c := c) h
      omega
  · rw [Form.eval_eq hu, cond_true]

/-- The pairing of a vector of norm two with a segment. -/
theorem stepVec_dotProduct_seg {i s e : ℕ} (hse : s ≤ e) (h1 : 1 ≤ i) (hin : i ≤ n) :
    (stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ seg s e =
      (if i = e then 1 else 0) - if i = s then 1 else 0 := by
  rw [stepVec, sub_dotProduct, unit_dotProduct_seg (by omega), unit_dotProduct_seg hin]
  split_ifs <;> omega

/-- **The pairing of the vectors of a run with a combination.** -/
theorem stepVec_dotProduct {t s e : Form} {i : ℕ} (h : clear t s e J = true)
    (hs : s.eval a b c ≤ i) (he : i < e.eval a b c) (h1 : 1 ≤ i) (hin : i ≤ n) :
    (stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ vec a b c J =
      if i = t.eval a b c then (ends false t J : ℤ) - ends true t J else 0 := by
  induction J with
  | nil => simp [vec, ends]
  | cons p J ih =>
    rw [clear, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have key := stepVec_dotProduct_seg (n := n) (Form.eval_le (a := a) (b := b) (c := c) h.1.1)
      h1 hin
    rw [ite_of_avoids h.1.2.1 hs he, ite_of_avoids h.1.2.2 hs he] at key
    rw [vec, dotProduct_add, ih h.2]
    obtain ⟨_ | _, s', e'⟩ := p <;>
      simp only [pieceVec, ends, cond_true, cond_false, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, dotProduct_neg] at key ⊢ <;> rw [key] <;>
      cases Form.same s' t <;> cases Form.same e' t <;> split_ifs <;> simp <;> ring

end Comb

/-- A run of vectors of norm two: its first index, its length, its direction and its sign. -/
structure Run where
  /-- The least index. -/
  s : Form
  /-- The number of vectors. -/
  len : Form
  /-- Whether the indices descend. -/
  rev : Bool
  /-- Whether the vectors are negated. -/
  neg : Bool

namespace Run

/-- The last index. -/
def top (r : Run) : Form := (r.s.add r.len).sub ⟨1, 0, 0, 0⟩

/-- The index of the first vector. -/
def first (r : Run) : Form := bif r.rev then r.top else r.s

/-- The index of the last vector. -/
def last (r : Run) : Form := bif r.rev then r.s else r.top

/-- The indices in their order. -/
def indices (a b c : ℕ) (r : Run) : List ℕ :=
  bif r.rev then (List.range' (r.s.eval a b c) (r.len.eval a b c)).reverse
  else List.range' (r.s.eval a b c) (r.len.eval a b c)

/-- The vector of an index. -/
def vec (r : Run) (i : ℕ) : Fin (n + 1) → ℤ := bif r.neg then -stepVec i else stepVec i

/-- The vectors of a run. -/
def list (a b c : ℕ) (r : Run) : List (Fin (n + 1) → ℤ) := (r.indices a b c).map r.vec

/-- Whether the indices lie between `1` and `N`. -/
def inside (N : Form) (r : Run) : Bool :=
  Form.le ⟨1, 0, 0, 0⟩ r.s && (r.s.add r.len).le N.succ

/-- Whether a run is orthogonal to a combination. -/
def orth (r : Run) (J : Comb) : Bool :=
  J.clear r.s r.s (r.s.add r.len) && (J.ends false r.s).beq (J.ends true r.s)

/-- Whether a combination pairs to `-1` with the vector of the index `t` of a run only. -/
def adj (r : Run) (t : Form) (J : Comb) : Bool :=
  J.clear t r.s (r.s.add r.len) && (J.ends r.neg t + 1).beq (J.ends (!r.neg) t)

/-- Whether two runs are not adjacent. -/
def apart (r r' : Run) : Bool :=
  (r.s.add r.len).succ.le r'.s || (r'.s.add r'.len).succ.le r.s

variable {r r' : Run} {N : Form} {J : Comb} {i j : ℕ}

/-- The indices of a run. -/
theorem mem_indices : i ∈ r.indices a b c ↔
    r.s.eval a b c ≤ i ∧ i < r.s.eval a b c + r.len.eval a b c := by
  rw [indices]
  cases r.rev <;> simp [List.mem_range'_1]

/-- The indices of a run inside. -/
theorem le_of_inside (hN : N.eval a b c = n) (h : r.inside N = true) (hi : i ∈ r.indices a b c) :
    1 ≤ i ∧ i ≤ n := by
  rw [inside, Bool.and_eq_true] at h
  have h1 := Form.eval_le (a := a) (b := b) (c := c) h.1
  have h2 := Form.eval_le (a := a) (b := b) (c := c) h.2
  rw [Form.eval_add, Form.eval_succ, hN] at h2
  rw [mem_indices] at hi
  simp only [Form.eval, Nat.zero_mul, Nat.add_zero] at h1 h2 hi ⊢
  omega

/-- An orthogonal combination. -/
theorem dotProduct_eq_zero (hN : N.eval a b c = n) (hr : r.inside N = true)
    (h : r.orth J = true) (hi : i ∈ r.indices a b c) :
    (r.vec i : Fin (n + 1) → ℤ) ⬝ᵥ J.vec a b c = 0 := by
  rw [orth, Bool.and_eq_true, Nat.beq_eq] at h
  have hi' := mem_indices.1 hi
  have hin := le_of_inside hN hr hi
  have := Comb.stepVec_dotProduct h.1 hi'.1 (by rw [Form.eval_add]; exact hi'.2) hin.1 hin.2
  rw [h.2, sub_self, ite_self] at this
  rw [vec]
  cases r.neg
  · exact this
  · rw [cond_true, neg_dotProduct, this, neg_zero]

/-- A combination next to a run. -/
theorem dotProduct_eq_ite (hN : N.eval a b c = n) (hr : r.inside N = true) {t : Form}
    (h : r.adj t J = true) (hi : i ∈ r.indices a b c) :
    (r.vec i : Fin (n + 1) → ℤ) ⬝ᵥ J.vec a b c = if i = t.eval a b c then -1 else 0 := by
  rw [adj, Bool.and_eq_true, Nat.beq_eq] at h
  have hi' := mem_indices.1 hi
  have hin := le_of_inside hN hr hi
  have := Comb.stepVec_dotProduct h.1 hi'.1 (by rw [Form.eval_add]; exact hi'.2) hin.1 hin.2
  have h2 := h.2
  rw [vec]
  cases hneg : r.neg <;> rw [hneg] at h2
  · rw [cond_false, this, show J.ends true t = _ from h2.symm]
    split_ifs
    · push_cast
      ring
    · rfl
  · rw [cond_true, neg_dotProduct, this, show J.ends false t = _ from h2.symm]
    split_ifs
    · push_cast
      ring
    · rfl

/-- Runs that are not adjacent. -/
theorem dotProduct_eq_zero_of_apart (hN : N.eval a b c = n) (hr : r.inside N = true)
    (hr' : r'.inside N = true) (h : r.apart r' = true) (hi : i ∈ r.indices a b c)
    (hj : j ∈ r'.indices a b c) : (r.vec i : Fin (n + 1) → ℤ) ⬝ᵥ r'.vec j = 0 := by
  have hi' := mem_indices.1 hi
  have hj' := mem_indices.1 hj
  have hin := le_of_inside hN hr hi
  have hjn := le_of_inside hN hr' hj
  have hij : i + 1 < j ∨ j + 1 < i := by
    rw [apart, Bool.or_eq_true] at h
    rcases h with h | h
    all_goals
      have := Form.eval_le (a := a) (b := b) (c := c) h
      rw [Form.eval_succ, Form.eval_add] at this
      omega
  have : (stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ stepVec j = 0 := by
    rw [stepVec, stepVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      unit_dotProduct_unit _ (by omega), unit_dotProduct_unit _ hjn.2,
      unit_dotProduct_unit _ (by omega), unit_dotProduct_unit _ hjn.2, if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]
  rw [vec, vec]
  cases r.neg <;> cases r'.neg <;> simp [this]

/-- The last index as a value. -/
theorem eval_top (h : Form.le ⟨1, 0, 0, 0⟩ r.s = true) :
    r.top.eval a b c = r.s.eval a b c + r.len.eval a b c - 1 := by
  rw [top, Form.eval_sub, Form.eval_add]
  · simp [Form.eval]
  · simp only [Form.le, Form.add, Bool.and_eq_true, Nat.ble_eq] at h ⊢
    omega

/-- The indices of a run that is not empty, by the first one. -/
theorem indices_eq_cons (h : r.inside N = true) (hr : 0 < r.len.eval a b c) :
    ∃ l, r.indices a b c = r.first.eval a b c :: l ∧ ∀ i ∈ l, i ≠ r.first.eval a b c := by
  have htop := eval_top (a := a) (b := b) (c := c) (Bool.and_eq_true_iff.1 h).1
  rw [indices, first]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  cases r.rev
  · refine ⟨List.range' (r.s.eval a b c + 1) m, ?_, fun i hi => ?_⟩
    · rw [cond_false, hm, List.range'_succ]
      rfl
    · rw [List.mem_range'_1] at hi
      rw [cond_false]
      omega
  · refine ⟨(List.range' (r.s.eval a b c) m).reverse, ?_, fun i hi => ?_⟩
    · rw [cond_true, cond_true, hm, Nat.succ_eq_add_one, List.range'_concat, List.reverse_append,
        htop, hm]
      simp
    · rw [List.mem_reverse, List.mem_range'_1] at hi
      rw [cond_true, htop]
      omega

/-- The indices of a run that is not empty, by the last one. -/
theorem indices_eq_append (h : r.inside N = true) (hr : 0 < r.len.eval a b c) :
    ∃ l, r.indices a b c = l ++ [r.last.eval a b c] ∧ ∀ i ∈ l, i ≠ r.last.eval a b c := by
  obtain ⟨l, hl, hne⟩ := indices_eq_cons (r := ⟨r.s, r.len, !r.rev, r.neg⟩) h hr
  refine ⟨l.reverse, ?_, fun i hi => ?_⟩
  · have : r.indices a b c = (indices a b c ⟨r.s, r.len, !r.rev, r.neg⟩).reverse := by
      rw [indices, indices]
      cases r.rev <;> simp
    rw [this, hl, List.reverse_cons]
    congr 2
    rw [first, last]
    cases r.rev <;> rfl
  · have := hne i (List.mem_reverse.1 hi)
    rw [first] at this
    rw [last]
    cases hrev : r.rev <;> rw [hrev] at this <;> exact this

/-- A run is a chain. -/
theorem isChainList_list (hN : N.eval a b c = n) (h : r.inside N = true) :
    IsChainList (r.list a b c : List (Fin (n + 1) → ℤ)) := by
  rw [inside, Bool.and_eq_true] at h
  have h1 := Form.eval_le (a := a) (b := b) (c := c) h.1
  have h2 := Form.eval_le (a := a) (b := b) (c := c) h.2
  rw [Form.eval_add, Form.eval_succ, hN] at h2
  have key := isChainList_stepRun (n := n) (r.len.eval a b c) (r.s.eval a b c)
    ((by simp [Form.eval] : 1 = Form.eval a b c ⟨1, 0, 0, 0⟩).trans_le h1) h2
  rw [stepRun] at key
  have hrev : IsChainList ((r.indices a b c).map (stepVec : ℕ → Fin (n + 1) → ℤ)) := by
    rw [indices]
    cases r.rev
    · exact key
    · rw [cond_true, List.map_reverse]
      exact key.reverse
  rw [list, show (r.vec : ℕ → Fin (n + 1) → ℤ) = fun i => r.vec i from rfl]
  unfold vec
  cases r.neg
  · exact hrev
  · simpa [List.map_map, Function.comp_def] using hrev.map_neg

end Run

/-! ### Where a run is empty, and where it is not -/

namespace Form

/-- A form where the parameters of `l` vanish. -/
def drop (l f : Form) : Form :=
  ⟨f.k, bif l.a.beq 0 then f.a else 0, bif l.b.beq 0 then f.b else 0, bif l.c.beq 0 then f.c else 0⟩

/-- A form in the parameters less the coefficients of `l`. -/
def shift (l f : Form) : Form := ⟨f.k + (f.a * l.a + f.b * l.b + f.c * l.c), f.a, f.b, f.c⟩

variable {l f : Form}

/-- The value where `l` vanishes. -/
theorem eval_drop (h : l.eval a b c = 0) : (l.drop f).eval a b c = f.eval a b c := by
  simp only [eval, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h
  obtain ⟨⟨⟨-, ha⟩, hb⟩, hc⟩ := h
  have key : ∀ {x y z : ℕ}, x = 0 ∨ y = 0 → (bif x.beq 0 then z else 0) * y = z * y := by
    rintro x y z (rfl | rfl)
    · rfl
    · simp
  simp only [drop, eval, key ha, key hb, key hc]

/-- The value in the smaller parameters. -/
theorem eval_shift (ha : l.a ≤ a) (hb : l.b ≤ b) (hc : l.c ≤ c) :
    (l.shift f).eval (a - l.a) (b - l.b) (c - l.c) = f.eval a b c := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [eval, shift, Nat.add_sub_cancel_left]
  ring

end Form

/-- A combination with other forms. -/
def Comb.mapForm (F : Form → Form) (J : Comb) : Comb := J.map fun p => ⟨p.neg, F p.s, F p.e⟩

/-- A combination with forms of the same values. -/
theorem Comb.vec_mapForm {a' b' c' : ℕ} {F : Form → Form}
    (hF : ∀ f, (F f).eval a' b' c' = f.eval a b c) (J : Comb) :
    (vec a' b' c' (J.mapForm F) : Fin (n + 1) → ℤ) = vec a b c J := by
  induction J with
  | nil => rfl
  | cons p J ih =>
    rw [vec, ← ih, ← show pieceVec a' b' c' ⟨p.neg, F p.s, F p.e⟩ = pieceVec a b c p by
      rw [pieceVec, pieceVec, hF, hF]]
    rfl

/-- Whether two combinations with only a run of length `l` between them pair to `-1` if it is
empty, and to zero if not. -/
def between (N l : Form) (J K : Comb) : Bool :=
  Nat.ble 1 l.k && J.orth N K || (l.k + l.a + l.b + l.c).beq 1 &&
    ((J.mapForm l.drop).adj (l.drop N) (K.mapForm l.drop) &&
      (J.mapForm l.shift).orth (l.shift N) (K.mapForm l.shift))

/-- The pairing of two combinations with only a run between them. -/
theorem dotProduct_of_between {N l : Form} {J K : Comb} (hN : N.eval a b c = n)
    (h : between N l J K = true) :
    (J.vec a b c : Fin (n + 1) → ℤ) ⬝ᵥ K.vec a b c = if l.eval a b c = 0 then -1 else 0 := by
  rw [between, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.beq_eq] at h
  rcases h with ⟨hk, h⟩ | ⟨hl, h0, h1⟩
  · rw [Comb.dotProduct_eq_zero hN h, if_neg]
    rw [Form.eval]
    omega
  · split_ifs with hz
    · have hd := fun f => Form.eval_drop (f := f) hz
      have := Comb.dotProduct_eq_neg_one (n := n) ((hd N).trans hN) h0
      rwa [Comb.vec_mapForm hd, Comb.vec_mapForm hd] at this
    · obtain ⟨ha, hb, hc⟩ : l.a ≤ a ∧ l.b ≤ b ∧ l.c ≤ c := by
        obtain ⟨k, x, y, z⟩ := l
        simp only [Form.eval, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hz hl ⊢
        refine ⟨?_, ?_, ?_⟩ <;> by_contra hlt <;> apply hz <;> omega
      have hs := fun f => Form.eval_shift (f := f) ha hb hc
      have := Comb.dotProduct_eq_zero (n := n) ((hs N).trans hN) h1
      rwa [Comb.vec_mapForm hs, Comb.vec_mapForm hs] at this

/-! ### Lists of combinations and runs -/

/-- A combination of segments or a run of vectors of norm two. -/
inductive Item
  /-- A combination. -/
  | vec (J : Comb)
  /-- A run. -/
  | run (r : Run)

/-- The vectors of an item. -/
def Item.list (a b c : ℕ) : Item → List (Fin (n + 1) → ℤ)
  | vec J => [J.vec a b c]
  | run r => r.list a b c

/-- The vectors of a list of items. -/
def vectors (a b c : ℕ) (I : List Item) : List (Fin (n + 1) → ℤ) := I.flatMap (Item.list a b c)

/-- Whether a combination is orthogonal to all items. -/
def orthAll (N : Form) (J : Comb) : List Item → Bool
  | [] => true
  | .vec K :: I => J.orth N K && orthAll N J I
  | .run r :: I => r.inside N && r.orth J && orthAll N J I

/-- Whether a run is orthogonal to all items. -/
def apartAll (N : Form) (r : Run) : List Item → Bool
  | [] => true
  | .vec K :: I => r.orth K && apartAll N r I
  | .run r' :: I => r'.inside N && r.apart r' && apartAll N r I

/-- Whether a combination continues a chain, across a run `r` that may be empty. -/
def joins (N : Form) (r : Run) (J : Comb) : List Item → Bool
  | [] => true
  | .vec K :: I => between N r.len J K && orthAll N J I
  | .run _ :: _ => false

/-- Whether a combination continues a chain. -/
def starts (N : Form) (J : Comb) : List Item → Bool
  | [] => true
  | .vec K :: I => J.adj N K && orthAll N J I
  | .run r :: I => r.inside N && r.adj r.first J && joins N r J I

/-- Whether a run continues a chain. -/
def runs (N : Form) (r : Run) : List Item → Bool
  | [] => true
  | .vec K :: I => r.adj r.last K && apartAll N r I
  | .run _ :: _ => false

/-- **The comparisons that make a list of items a chain.** -/
def isChain (N : Form) : List Item → Bool
  | [] => true
  | .vec J :: I => starts N J I && isChain N I
  | .run r :: I => r.inside N && runs N r I && isChain N I

variable {N : Form} {J : Comb} {r : Run} {I : List Item}

/-- A combination orthogonal to all items. -/
theorem dotProduct_of_orthAll (hN : N.eval a b c = n) (h : orthAll N J I = true) :
    ∀ y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ)), J.vec a b c ⬝ᵥ y = 0 := by
  induction I with
  | nil => exact fun y hy => absurd hy List.not_mem_nil
  | cons i I ih =>
    intro y hy
    rw [vectors, List.flatMap_cons, List.mem_append] at hy
    cases i with
    | vec K =>
      rw [orthAll, Bool.and_eq_true] at h
      rcases hy with hy | hy
      · rw [List.mem_singleton.1 hy]
        exact Comb.dotProduct_eq_zero hN h.1
      · exact ih h.2 y hy
    | run r =>
      rw [orthAll, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases hy with hy | hy
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        rw [dotProduct_comm]
        exact Run.dotProduct_eq_zero hN h.1.1 h.1.2 hi
      · exact ih h.2 y hy

/-- A run orthogonal to all items. -/
theorem dotProduct_of_apartAll (hN : N.eval a b c = n) (hr : r.inside N = true)
    (h : apartAll N r I = true) {i : ℕ} (hi : i ∈ r.indices a b c) :
    ∀ y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ)), r.vec i ⬝ᵥ y = 0 := by
  induction I with
  | nil => exact fun y hy => absurd hy List.not_mem_nil
  | cons j I ih =>
    intro y hy
    rw [vectors, List.flatMap_cons, List.mem_append] at hy
    cases j with
    | vec K =>
      rw [apartAll, Bool.and_eq_true] at h
      rcases hy with hy | hy
      · rw [List.mem_singleton.1 hy]
        exact Run.dotProduct_eq_zero hN hr h.1 hi
      · exact ih h.2 y hy
    | run r' =>
      rw [apartAll, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases hy with hy | hy
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        exact Run.dotProduct_eq_zero_of_apart hN hr h.1.1 h.1.2 hi hj
      · exact ih h.2 y hy

/-- A combination before a chain. -/
theorem IsChainList.cons_of_starts (hN : N.eval a b c = n) (h : starts N J I = true)
    (hI : IsChainList (vectors a b c I : List (Fin (n + 1) → ℤ))) :
    IsChainList (J.vec a b c :: vectors a b c I : List (Fin (n + 1) → ℤ)) := by
  match I, h, hI with
  | [], _, _ => exact isChainList_singleton _
  | .vec K :: I, h, hI =>
    rw [starts, Bool.and_eq_true] at h
    refine hI.cons (fun y hy => ?_) (dotProduct_of_orthAll hN h.2)
    obtain rfl : K.vec a b c = y := Option.some_inj.1 hy
    exact Comb.dotProduct_eq_neg_one hN h.1
  | .run r :: I, h, hI =>
    rw [starts, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hJ⟩, hj⟩ := h
    have key := fun i (hi : i ∈ r.indices a b c) => Run.dotProduct_eq_ite (n := n) hN hr hJ hi
    simp only [dotProduct_comm _ (J.vec a b c)] at key
    have hsplit : (vectors a b c (.run r :: I) : List (Fin (n + 1) → ℤ)) =
      (r.indices a b c).map r.vec ++ vectors a b c I := List.flatMap_cons ..
    rw [hsplit] at hI ⊢
    -- what follows the run
    have hrest : (r.len.eval a b c = 0 → ∀ y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ)).head?,
        J.vec a b c ⬝ᵥ y = -1) ∧ (0 < r.len.eval a b c →
          ∀ y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ)).head?, J.vec a b c ⬝ᵥ y = 0) ∧
        ∀ y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ)).tail, J.vec a b c ⬝ᵥ y = 0 := by
      match I, hj with
      | [], _ => simp [vectors]
      | .vec K :: I, hj =>
        rw [joins, Bool.and_eq_true] at hj
        have hK := dotProduct_of_between (n := n) hN hj.1
        refine ⟨fun h0 y hy => ?_, fun h0 y hy => ?_, dotProduct_of_orthAll hN hj.2⟩ <;>
          obtain rfl : K.vec a b c = y := Option.some_inj.1 hy
        · rw [hK, if_pos h0]
        · rw [hK, if_neg h0.ne']
    rcases Nat.eq_zero_or_pos (r.len.eval a b c) with h0 | h0
    · have hnil : r.indices a b c = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by
        have := Run.mem_indices.1 hi
        omega
      rw [hnil, List.map_nil, List.nil_append] at hI ⊢
      exact hI.cons (hrest.1 h0) hrest.2.2
    · obtain ⟨l, hl, hne⟩ := Run.indices_eq_cons hr h0
      rw [hl] at key hI ⊢
      refine hI.cons (fun y hy => ?_) fun y hy => ?_
      · obtain rfl : r.vec (r.first.eval a b c) = y := Option.some_inj.1 hy
        rw [key _ List.mem_cons_self, if_pos rfl]
      · rcases List.mem_append.1 (show y ∈ l.map r.vec ++ vectors a b c I from hy) with hy | hy
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
          rw [key i (List.mem_cons_of_mem _ hi), if_neg (hne i hi)]
        · generalize (vectors a b c I : List (Fin (n + 1) → ℤ)) = m at hrest hy
          cases m with
          | nil => cases hy
          | cons z m =>
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hrest.2.1 h0 y rfl
            · exact hrest.2.2 y hy

/-- A run before a chain. -/
theorem IsChainList.append_of_runs (hN : N.eval a b c = n) (hr : r.inside N = true)
    (h : runs N r I = true) (hI : IsChainList (vectors a b c I : List (Fin (n + 1) → ℤ))) :
    IsChainList (r.list a b c ++ vectors a b c I : List (Fin (n + 1) → ℤ)) := by
  rcases Nat.eq_zero_or_pos (r.len.eval a b c) with h0 | h0
  · have hnil : r.indices a b c = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by
      have := Run.mem_indices.1 hi
      omega
    rwa [Run.list, hnil, List.map_nil, List.nil_append]
  match I, h, hI with
  | [], _, _ =>
    rw [show (vectors a b c [] : List (Fin (n + 1) → ℤ)) = [] from rfl, List.append_nil]
    exact Run.isChainList_list hN hr
  | .vec K :: I, h, hI =>
    rw [runs, Bool.and_eq_true] at h
    obtain ⟨l, hl, hne⟩ := Run.indices_eq_append hr h0
    have key := fun i (hi : i ∈ r.indices a b c) => Run.dotProduct_eq_ite (n := n) hN hr h.1 hi
    have hlist : (r.list a b c : List (Fin (n + 1) → ℤ)) =
        l.map r.vec ++ [r.vec (r.last.eval a b c)] := by
      rw [Run.list, hl, List.map_append, List.map_singleton]
    refine (Run.isChainList_list hN hr).append hI (fun x hx y hy => ?_) (fun x hx y hy => ?_)
      fun x hx y hy => ?_
    · rw [hlist, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
      obtain rfl : r.vec (r.last.eval a b c) = x := Option.some_inj.1 hx
      obtain rfl : K.vec a b c = y := Option.some_inj.1 hy
      rw [key _ (by rw [hl]; exact List.mem_append_right _ (List.mem_singleton_self _)),
        if_pos rfl]
    · rw [hlist, List.dropLast_concat] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi' : i ∈ r.indices a b c := by rw [hl]; exact List.mem_append_left _ hi
      rcases List.mem_cons.1 (show y ∈ K.vec a b c :: vectors a b c I from hy) with rfl | hy
      · rw [key i hi', if_neg (hne i hi)]
      · exact dotProduct_of_apartAll hN hr h.2 hi' y hy
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact dotProduct_of_apartAll hN hr h.2 hi y hy

/-- **The comparisons make the vectors a chain.** -/
theorem isChainList_vectors (hN : N.eval a b c = n) (h : isChain N I = true) :
    IsChainList (vectors a b c I : List (Fin (n + 1) → ℤ)) := by
  induction I with
  | nil => exact isChainList_nil
  | cons i I ih =>
    cases i with
    | vec J =>
      rw [isChain, Bool.and_eq_true] at h
      exact IsChainList.cons_of_starts hN h.1 (ih h.2)
    | run r =>
      rw [isChain, Bool.and_eq_true, Bool.and_eq_true] at h
      exact IsChainList.append_of_runs hN h.1.1 h.1.2 (ih h.2)

/-! ### Reading a list of vectors -/

/-- A list of vectors that are those of a list of items. -/
class IsItems (a b c : ℕ) {n : ℕ} (l : List (Fin (n + 1) → ℤ)) (I : outParam (List Item)) :
    Prop where
  /-- The vectors of the items. -/
  eq : vectors a b c I = l

namespace IsItems

variable {l m : List (Fin (n + 1) → ℤ)} {x : Fin (n + 1) → ℤ} {K : List Item} {s t : ℕ}
  {f g : Form}

/-- The empty list. -/
instance : IsItems a b c ([] : List (Fin (n + 1) → ℤ)) [] := ⟨rfl⟩

/-- A list with a first vector. -/
instance [hx : IsComb a b c x J] [hl : IsItems a b c l I] : IsItems a b c (x :: l) (.vec J :: I) :=
  ⟨by rw [← hx.eq, ← hl.eq]; rfl⟩

/-- A concatenation. -/
instance [hl : IsItems a b c l I] [hm : IsItems a b c m K] : IsItems a b c (l ++ m) (I ++ K) :=
  ⟨by rw [← hl.eq, ← hm.eq]; exact List.flatMap_append⟩

/-- A run. -/
instance [hs : IsForm a b c s f] [ht : IsForm a b c t g] :
    IsItems a b c (stepRun s t : List (Fin (n + 1) → ℤ)) [.run ⟨f, g, false, false⟩] :=
  ⟨by rw [← hs.eq, ← ht.eq]; exact List.append_nil _⟩

/-- A descending run. -/
instance [hs : IsForm a b c s f] [ht : IsForm a b c t g] :
    IsItems a b c (stepRun s t : List (Fin (n + 1) → ℤ)).reverse [.run ⟨f, g, true, false⟩] :=
  ⟨by rw [← hs.eq, ← ht.eq, stepRun, ← List.map_reverse]; exact List.append_nil _⟩

/-- The opposite item. -/
def opp : Item → Item
  | .vec J => .vec J.opp
  | .run r => .run ⟨r.s, r.len, r.rev, !r.neg⟩

/-- The opposite vectors. -/
instance [hl : IsItems a b c l I] : IsItems a b c (l.map (-·)) (I.map opp) :=
  ⟨by
    rw [← hl.eq, vectors, vectors, List.flatMap_map, List.map_flatMap]
    congr 1
    funext i
    cases i with
    | vec J => exact congrArg (fun x => [x]) (Comb.vec_opp J)
    | run r =>
      rw [Item.list, opp, Item.list, Run.list, Run.list, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      rw [Function.comp_apply, Run.vec, Run.vec]
      cases r.neg
      · rfl
      · exact (neg_neg _).symm⟩

/-- An empty tail. -/
instance : IsItems a b c (tailList x t 0) [] := ⟨rfl⟩

/-- A tail by its first vector. -/
instance [hl : IsItems a b c (x :: stepRun (t + 1) s) I] :
    IsItems a b c (tailList x t (s + 1)) I := hl

end IsItems

/-- **A chain by comparison of the coefficients.** -/
theorem isChainList_of_isChain (a b c : ℕ) {l : List (Fin (n + 1) → ℤ)} [hn : IsForm a b c n N]
    [hl : IsItems a b c l I] (h : isChain N I = true) : IsChainList l :=
  hl.eq ▸ isChainList_vectors hn.eq h

end FurtherProofs.VertexBasis
