import Canon.Lemmas.LinkPoly.MortonCromwell.Digits
import Mathlib.Data.ZMod.Basic

/-!
# Sparse vectors and matrices modulo a natural number, evaluated by the kernel

A sparse vector is a list of pairs of an index and a natural number, read modulo `p`; a sparse
matrix is a function from column indices to sparse vectors.  All operations use only recursion on
lists, on numbers and on binary trees, so that the kernel evaluates them quickly, and each comes
with the lemma that says what it computes.
-/

namespace LinkPoly.MortonCromwell.Sparse

/-- The value at `k` of a sparse vector modulo `p`. -/
def vec (p : ℕ) (v : List (ℕ × ℕ)) (k : ℕ) : ZMod p :=
  (v.map fun e => if e.1 = k then (e.2 : ZMod p) else 0).sum

variable {p : ℕ}

/-- The empty sparse vector is zero. -/
theorem vec_nil (k : ℕ) : vec p [] k = 0 := rfl

/-- The value of a sparse vector with one more entry. -/
theorem vec_cons (e : ℕ × ℕ) (v : List (ℕ × ℕ)) (k : ℕ) :
    vec p (e :: v) k = (if e.1 = k then (e.2 : ZMod p) else 0) + vec p v k := by
  simp [vec]

/-- Concatenation adds the values. -/
theorem vec_append (u v : List (ℕ × ℕ)) (k : ℕ) : vec p (u ++ v) k = vec p u k + vec p v k := by
  simp [vec]

/-- A binary tree of values, indexed by the binary digits, lowest first. -/
inductive Trie where
  | empty
  | leaf (v : ℕ)
  | node (l r : Trie)

/-- The branch of the digit `0`. -/
noncomputable def Trie.left (t : Trie) : Trie :=
  Trie.rec .empty (fun _ => .empty) (fun l _ _ _ => l) t

/-- The branch of the digit `1`. -/
noncomputable def Trie.right (t : Trie) : Trie :=
  Trie.rec .empty (fun _ => .empty) (fun _ r _ _ => r) t

/-- The value stored at a leaf. -/
noncomputable def Trie.val (t : Trie) : ℕ := Trie.rec 0 (fun v => v) (fun _ _ _ _ => 0) t

/-- Adding a value at an index with `d` digits. -/
noncomputable def Trie.add (p d : ℕ) : ℕ → ℕ → Trie → Trie :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Trie → Trie) (fun _ v t => .leaf ((v + t.val) % p))
    (fun _ ih k v t => Bool.rec (.node t.left (ih (k / 2) v t.right))
      (.node (ih (k / 2) v t.left) t.right) (Nat.beq (k % 2) 0)) d

/-- The nonzero entries of a tree whose root is at the index `k` with step `m`, before `acc`. -/
noncomputable def Trie.entries (t : Trie) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  Trie.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)) (fun _ _ acc => acc)
    (fun v k _ acc => Bool.rec ((k, v) :: acc) acc (Nat.beq v 0))
    (fun _ _ a b k m acc => a k (2 * m) (b (k + m) (2 * m) acc)) t

/-- The total of the values of a tree at the index `j`. -/
noncomputable def Trie.total (p : ℕ) (t : Trie) : ℕ → ℕ → ℕ → ZMod p :=
  Trie.rec (motive := fun _ => ℕ → ℕ → ℕ → ZMod p) (fun _ _ _ => 0)
    (fun v k _ j => if k = j then (v : ZMod p) else 0)
    (fun _ _ a b k m j => a k (2 * m) j + b (k + m) (2 * m) j) t

/-- The listed entries have the values of the tree. -/
theorem Trie.vec_entries : ∀ (t : Trie) (k m : ℕ) (acc : List (ℕ × ℕ)) (j : ℕ),
    vec p (t.entries k m acc) j = t.total p k m j + vec p acc j
  | .empty, _, _, acc, j => (zero_add _).symm
  | .leaf v, k, m, acc, j => by
    show vec p (Bool.rec ((k, v) :: acc) acc (Nat.beq v 0)) j =
      (if k = j then (v : ZMod p) else 0) + vec p acc j
    cases h : Nat.beq v 0
    · exact vec_cons (k, v) acc j
    · simp [Nat.eq_of_beq_eq_true h]
  | .node l r, k, m, acc, j => by
    show vec p (l.entries k (2 * m) (r.entries (k + m) (2 * m) acc)) j =
      l.total p k (2 * m) j + r.total p (k + m) (2 * m) j + vec p acc j
    rw [Trie.vec_entries l, Trie.vec_entries r, add_assoc]

/-- A tree fits the depth `d` when its leaves are at the depth `d`. -/
def Trie.Fits : ℕ → Trie → Prop
  | 0, t => t = .empty ∨ ∃ v, t = .leaf v
  | d + 1, t => t = .empty ∨ ∃ l r, t = .node l r ∧ Trie.Fits d l ∧ Trie.Fits d r

/-- An empty tree fits every depth. -/
theorem Trie.fits_empty : ∀ d, Trie.Fits d .empty
  | 0 => Or.inl rfl
  | _ + 1 => Or.inl rfl

/-- Adding keeps the depth and adds to one total. -/
theorem Trie.add_spec : ∀ (d x v : ℕ) (t : Trie), x < 2 ^ d → t.Fits d →
    (Trie.add p d x v t).Fits d ∧ ∀ k m j,
      (Trie.add p d x v t).total p k m j = t.total p k m j + if k + m * x = j then (v : ZMod p) else 0
  | 0, x, v, t, hx, ht => by
    obtain rfl : x = 0 := by simpa using hx
    refine ⟨Or.inr ⟨_, rfl⟩, fun k m j => ?_⟩
    show (if k = j then (((v + t.val) % p : ℕ) : ZMod p) else 0) = _
    rcases ht with rfl | ⟨w, rfl⟩
    · simp [Trie.total, Trie.val]
    · simp [Trie.total, Trie.val]
      split_ifs <;> simp [add_comm]
  | d + 1, x, v, t, hx, ht => by
    have hx' : x / 2 < 2 ^ d := by rw [pow_succ] at hx; omega
    have hl : t.left.Fits d := by
      rcases ht with rfl | ⟨l, r, rfl, hl, hr⟩
      · exact Trie.fits_empty d
      · exact hl
    have hr : t.right.Fits d := by
      rcases ht with rfl | ⟨l, r, rfl, hl, hr⟩
      · exact Trie.fits_empty d
      · exact hr
    have htot : ∀ k m j, t.left.total p k (2 * m) j + t.right.total p (k + m) (2 * m) j =
        t.total p k m j := by
      rcases ht with rfl | ⟨l, r, rfl, -, -⟩ <;> intros <;> simp [Trie.total, Trie.left, Trie.right]
    have he : Trie.add p (d + 1) x v t = Bool.rec (.node t.left (Trie.add p d (x / 2) v t.right))
        (.node (Trie.add p d (x / 2) v t.left) t.right) (Nat.beq (x % 2) 0) := rfl
    rw [he]
    by_cases h0 : x % 2 = 0
    · rw [show Nat.beq (x % 2) 0 = true by simp [h0]]
      obtain ⟨h1, h2⟩ := Trie.add_spec d (x / 2) v _ hx' hl
      refine ⟨Or.inr ⟨_, _, rfl, h1, hr⟩, fun k m j => ?_⟩
      have e : k + 2 * m * (x / 2) = k + m * x := by
        conv_rhs => rw [← Nat.mod_add_div x 2, h0]
        ring
      show (Trie.add p d (x / 2) v t.left).total p k (2 * m) j + t.right.total p (k + m) (2 * m) j = _
      rw [h2, ← htot, e]
      ring
    · have h0' : x % 2 = 1 := by omega
      rw [show Nat.beq (x % 2) 0 = false by rw [h0']; rfl]
      obtain ⟨h1, h2⟩ := Trie.add_spec d (x / 2) v _ hx' hr
      refine ⟨Or.inr ⟨_, _, rfl, hl, h1⟩, fun k m j => ?_⟩
      have e : k + m + 2 * m * (x / 2) = k + m * x := by
        conv_rhs => rw [← Nat.mod_add_div x 2, h0']
        ring
      show t.left.total p k (2 * m) j + (Trie.add p d (x / 2) v t.right).total p (k + m) (2 * m) j = _
      rw [h2, ← htot, e]
      ring

/-- The indices of all entries are below `b`. -/
noncomputable def allBelow (b : ℕ) (v : List (ℕ × ℕ)) : Bool :=
  List.rec true (fun e _ ih => Bool.rec false ih (Nat.blt e.1 b)) v

/-- The entries of a sparse vector with indices below `2 ^ d` collected: equal indices are added
and zeros dropped. -/
noncomputable def norm (p d : ℕ) (v : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Bool.rec v ((List.rec Trie.empty (fun e _ t => Trie.add p d e.1 e.2 t) v : Trie).entries 0 1 [])
    (allBelow (2 ^ d) v)

/-- Collecting the entries does not change the values. -/
theorem vec_norm (d : ℕ) (v : List (ℕ × ℕ)) (k : ℕ) : vec p (norm p d v) k = vec p v k := by
  unfold norm
  cases h : allBelow (2 ^ d) v
  · rfl
  show vec p ((List.rec Trie.empty (fun e _ t => Trie.add p d e.1 e.2 t) v : Trie).entries 0 1 []) k =
    _
  have key : ∀ w, allBelow (2 ^ d) w = true →
      (List.rec Trie.empty (fun e _ t => Trie.add p d e.1 e.2 t) w : Trie).Fits d ∧
      (List.rec Trie.empty (fun e _ t => Trie.add p d e.1 e.2 t) w : Trie).total p 0 1 k =
        vec p w k := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨Trie.fits_empty d, rfl⟩
    | cons e w ih =>
      intro hw
      change Bool.rec false (allBelow (2 ^ d) w) (Nat.blt e.1 (2 ^ d)) = true at hw
      cases hb : Nat.blt e.1 (2 ^ d) <;> rw [hb] at hw
      · simp at hw
      obtain ⟨h1, h2⟩ := ih hw
      obtain ⟨h3, h4⟩ := Trie.add_spec (p := p) d e.1 e.2 _ (Nat.le_of_ble_eq_true hb) h1
      refine ⟨h3, ?_⟩
      show (Trie.add p d e.1 e.2 _).total p 0 1 k = _
      rw [h4, h2, vec_cons, zero_add, one_mul, add_comm]
  rw [Trie.vec_entries, (key v h).2, vec_nil, add_zero]

/-- Equality of two lists of entries. -/
noncomputable def beqList (u : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool) (fun v => List.rec true (fun _ _ _ => false) v)
    (fun a _ ih v => List.rec false (fun b w _ => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && ih w) v) u

/-- Lists found equal are equal. -/
theorem eq_of_beqList : ∀ {u v : List (ℕ × ℕ)}, beqList u v = true → u = v
  | [], [], _ => rfl
  | [], b :: v, h => by
    change false = true at h
    simp at h
  | a :: u, [], h => by
    change false = true at h
    simp at h
  | a :: u, b :: v, h => by
    change (Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && beqList u v) = true at h
    simp only [Bool.and_eq_true] at h
    rw [eq_of_beqList h.2,
      Prod.ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2)]

/-- Two sparse vectors have the same collected entries. -/
noncomputable def same (p d : ℕ) (u v : List (ℕ × ℕ)) : Bool := beqList (norm p d u) (norm p d v)

/-- Vectors with the same collected entries have the same values. -/
theorem vec_eq_of_same {d : ℕ} {u v : List (ℕ × ℕ)} (h : same p d u v = true) (k : ℕ) :
    vec p u k = vec p v k := by
  rw [← vec_norm d u, ← vec_norm d v, eq_of_beqList h]

/-- A scaled sparse vector before another one. -/
noncomputable def scaleAppend (p c : ℕ) (u w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec w (fun x _ ih => (x.1, c * x.2 % p) :: ih) u

/-- A sparse matrix applied to a sparse vector, of which only the indices below `N` are read. -/
noncomputable def app (p N : ℕ) (g : ℕ → List (ℕ × ℕ)) (v : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun e _ ih => Bool.rec ih (scaleAppend p e.2 (g e.1) ih) (Nat.blt e.1 N)) v

/-- The values of a scaled sparse vector. -/
theorem vec_scale (c : ℕ) (v : List (ℕ × ℕ)) (k : ℕ) :
    vec p (v.map fun x => (x.1, c * x.2 % p)) k = c * vec p v k := by
  induction v with
  | nil => simp [vec_nil]
  | cons e v ih =>
    rw [List.map_cons, vec_cons, ih, vec_cons, mul_add]
    split_ifs <;> simp

/-- The values of a scaled sparse vector before another one. -/
theorem vec_scaleAppend (c : ℕ) (u w : List (ℕ × ℕ)) (k : ℕ) :
    vec p (scaleAppend p c u w) k = c * vec p u k + vec p w k := by
  induction u with
  | nil => simp [vec_nil, scaleAppend]
  | cons e u ih =>
    show vec p ((e.1, c * e.2 % p) :: scaleAppend p c u w) k = _
    rw [vec_cons, ih, vec_cons]
    split_ifs <;> simp [mul_add, add_assoc]

/-- The values of a sparse matrix applied to a sparse vector. -/
theorem vec_app (N : ℕ) (g : ℕ → List (ℕ × ℕ)) (v : List (ℕ × ℕ)) (k : ℕ) :
    vec p (app p N g v) k = ∑ c : Fin N, vec p v c * vec p (g c) k := by
  induction v with
  | nil => simp [vec_nil, app]
  | cons e v ih =>
    show vec p (Bool.rec (app p N g v) (scaleAppend p e.2 (g e.1) (app p N g v))
      (Nat.blt e.1 N)) k = _
    simp only [vec_cons, add_mul, Finset.sum_add_distrib, ← ih]
    by_cases h : e.1 < N
    · rw [show Nat.blt e.1 N = true by simpa [Nat.blt, Nat.ble_eq] using h,
        Finset.sum_eq_single ⟨e.1, h⟩]
      · simp [vec_scaleAppend]
      · intro c _ hc
        rw [if_neg fun e' => hc (Fin.ext e'.symm), zero_mul]
      · simp
    · rw [show Nat.blt e.1 N = false from
          Bool.eq_false_iff.2 fun hb => h (Nat.le_of_ble_eq_true hb),
        Finset.sum_eq_zero (fun c _ => by rw [if_neg fun e' => h (by omega), zero_mul]), zero_add]

/-- The function `f` gives the columns of the matrix `M`. -/
def Col {a b : ℕ} (M : Matrix (Fin a) (Fin b) (ZMod p)) (f : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ (i : Fin a) (j : Fin b), M i j = vec p (f j) i

/-- The matrix with given sparse columns. -/
def ofCols (p a b : ℕ) (f : ℕ → List (ℕ × ℕ)) : Matrix (Fin a) (Fin b) (ZMod p) :=
  fun i j => vec p (f j) i

/-- A matrix given by its columns has these columns. -/
theorem col_ofCols (a b : ℕ) (f : ℕ → List (ℕ × ℕ)) : Col (ofCols p a b f) f := fun _ _ => rfl

/-- The columns of the identity. -/
theorem col_one {a : ℕ} : Col (1 : Matrix (Fin a) (Fin a) (ZMod p)) fun j => [(j, 1)] := by
  intro i j
  simp [vec, Matrix.one_apply, Fin.ext_iff, eq_comm]

/-- The columns of a product. -/
theorem Col.mul {a b c : ℕ} {M : Matrix (Fin a) (Fin b) (ZMod p)}
    {M' : Matrix (Fin b) (Fin c) (ZMod p)} {f f' : ℕ → List (ℕ × ℕ)} (h : Col M f)
    (h' : Col M' f') (d : ℕ) : Col (M * M') fun j => norm p d (app p b f (f' j)) := by
  intro i j
  rw [vec_norm, vec_app, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h i k, h' k j, mul_comm]

/-- The check that two sparse matrices have the same columns from `lo` to `lo + n - 1`. -/
noncomputable def checkCols (p d : ℕ) (f g : ℕ → List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => same p d (f lo) (g lo) && checkCols p d f g (lo + 1) n

/-- A passed check gives equal columns. -/
theorem of_checkCols {d : ℕ} {f g : ℕ → List (ℕ × ℕ)} : ∀ {lo n : ℕ},
    checkCols p d f g lo n = true → ∀ j, lo ≤ j → j < lo + n → ∀ k, vec p (f j) k = vec p (g j) k
  | lo, 0, _, j, h1, h2, _ => by omega
  | lo, n + 1, h, j, h1, h2, k => by
    simp only [checkCols, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact vec_eq_of_same h.1 k
    · exact of_checkCols h.2 j h1' (by omega) k

/-- Matrices whose columns pass the check are equal. -/
theorem Col.eq {a b : ℕ} {M M' : Matrix (Fin a) (Fin b) (ZMod p)} {f g : ℕ → List (ℕ × ℕ)}
    (h : Col M f) (h' : Col M' g) {d : ℕ} (hc : checkCols p d f g 0 b = true) : M = M' :=
  Matrix.ext fun i j => by
    rw [h i j, h' i j, of_checkCols hc j (Nat.zero_le _) (by omega)]

/-- A sparse operator acting on a block of digits. -/
noncomputable def lift (l q : ℕ) (g : ℕ → List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  List.rec [] (fun e _ ih => Bool.rec ih ((j % l + l * (e.1 + q * (j / (l * q))), e.2) :: ih)
    (Nat.blt e.1 q)) (g (j / l % q))

/-- The columns of the operator of a block. -/
theorem Col.digitOp {N q : ℕ} [NeZero q] {l : ℕ} (hl : 0 < l)
    {A : Matrix (Fin q) (Fin q) (ZMod p)} {g : ℕ → List (ℕ × ℕ)} (h : Col A g) :
    Col (MortonCromwell.digitOp N l A) (lift l q g) := by
  intro i j
  have key : ∀ v : List (ℕ × ℕ),
      vec p (List.rec [] (fun e _ ih => Bool.rec ih
        ((j.val % l + l * (e.1 + q * (j.val / (l * q))), e.2) :: ih) (Nat.blt e.1 q)) v) i.val =
        if i.val % l = j.val % l ∧ i.val / (l * q) = j.val / (l * q) then
          vec p v (i.val / l % q) else 0 := by
    intro v
    induction v with
    | nil => simp [vec_nil]
    | cons e v ih =>
      by_cases he : e.1 < q
      · obtain ⟨d1, d2, d3⟩ := digits_mk (l := l) (p := q) (q := j.val / (l * q))
          (Nat.mod_lt j.val hl) he
        simp only [show Nat.blt e.1 q = true by simpa [Nat.blt, Nat.ble_eq] using he]
        rw [vec_cons, ih, vec_cons]
        by_cases hk : j.val % l + l * (e.1 + q * (j.val / (l * q))) = i.val
        · rw [if_pos hk]
          rw [hk] at d1 d2 d3
          rw [if_pos ⟨d1, d3⟩, if_pos ⟨d1, d3⟩, if_pos d2.symm]
        · rw [if_neg hk, zero_add]
          split_ifs with hc he'
          · exact absurd (eq_of_digits (d1.trans hc.1.symm) (d2.trans he') (d3.trans hc.2.symm)) hk
          · rw [zero_add]
          · rfl
      · simp only [show Nat.blt e.1 q = false from
          Bool.eq_false_iff.2 fun hb => he (Nat.le_of_ble_eq_true hb)]
        rw [ih, vec_cons,
          if_neg fun e' : e.1 = i.val / l % q => he (e' ▸ Nat.mod_lt _ (by
            exact Nat.pos_of_ne_zero (NeZero.ne q))), zero_add]
  unfold MortonCromwell.digitOp lift
  rw [key]
  refine if_congr Iff.rfl ?_ rfl
  rw [h, Fin.val_ofNat, Fin.val_ofNat]

/-- The tensor product of two sparse vectors, numbered by `x + n y`. -/
def tens (p n : ℕ) (u v : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (u.filter fun a => Nat.blt a.1 n).flatMap fun a =>
    v.map fun b => (a.1 + n * b.1, a.2 * b.2 % p)

/-- The values of a tensor product of sparse vectors. -/
theorem vec_tens {n : ℕ} (hn : 0 < n) (u v : List (ℕ × ℕ)) (k : ℕ) :
    vec p (tens p n u v) k = vec p u (k % n) * vec p v (k / n) := by
  have hv : ∀ (a : ℕ × ℕ), a.1 < n →
      vec p (v.map fun b => (a.1 + n * b.1, a.2 * b.2 % p)) k =
        (if a.1 = k % n then (a.2 : ZMod p) else 0) * vec p v (k / n) := by
    intro a ha
    induction v with
    | nil => simp [vec_nil]
    | cons b v ih =>
      rw [List.map_cons, vec_cons, ih, vec_cons, mul_add]
      congr 1
      by_cases hk : a.1 + n * b.1 = k
      · subst hk
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hn,
          Nat.div_eq_of_lt ha]
      · rw [if_neg hk]
        split_ifs with h1 h2
        · exact absurd (by rw [h1, h2, Nat.mod_add_div]) hk
        all_goals simp
  unfold tens
  induction u with
  | nil => simp [vec_nil]
  | cons a u ih =>
    rw [vec_cons, add_mul]
    by_cases ha : a.1 < n
    · rw [List.filter_cons_of_pos (by simpa [Nat.blt, Nat.ble_eq] using ha), List.flatMap_cons,
        vec_append, ih, hv a ha]
    · rw [List.filter_cons_of_neg (by simpa [Nat.blt, Nat.ble_eq] using ha), ih,
        if_neg fun e : a.1 = k % n => ha (e ▸ Nat.mod_lt _ hn), zero_mul, zero_add]

end LinkPoly.MortonCromwell.Sparse
