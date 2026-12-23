/-
The maps counting empty rectangles, computed on lists of coded grid states.
-/
import Canon.Lemmas.Grid.MaskCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort

/-!
# Rectangle counts on coded states

A grid state of grid number at most sixteen is coded by the number whose digit `i` in base sixteen
is the value of the state at `i`, and a combination of states over the field with two elements by a
list of codes, read modulo two.  The images and preimages under the maps counting the rectangles
with no `O`, or with one given `O`, are then lists that the kernel evaluates, also when there are
too many states to number them.

* `Grid.CodedState.rectCount_codeVec`: the image of a combination.
* `Grid.CodedState.listFunctional_rectCount`: the functional of the preimages.
-/

namespace Grid.CodedState

/-- The combination with the codes of a list, read modulo two. -/
noncomputable def listVec (L : List ℕ) : ℕ →₀ ZMod 2 := (L.map fun k => Finsupp.single k 1).sum

theorem listVec_nil : listVec [] = 0 := rfl

theorem listVec_cons (k : ℕ) (L : List ℕ) : listVec (k :: L) = Finsupp.single k 1 + listVec L := by
  simp [listVec]

theorem listVec_append (L L' : List ℕ) : listVec (L ++ L') = listVec L + listVec L' := by
  simp [listVec]

theorem listVec_apply (L : List ℕ) (k : ℕ) : listVec L k = (L.count k : ZMod 2) := by
  induction L with
  | nil => simp [listVec_nil]
  | cons a L ih =>
    rw [listVec_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : a = k <;> simp [h, add_comm]

/-- Merging two increasing lists, dropping the codes that are in both; with too little fuel the
lists are put one after the other. -/
def toggleMerge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, l, [] => l
  | f + 1, a :: l, b :: r =>
    if a < b then a :: toggleMerge f l (b :: r)
    else if b < a then b :: toggleMerge f (a :: l) r
    else toggleMerge f l r

theorem listVec_toggleMerge (f : ℕ) (l r : List ℕ) :
    listVec (toggleMerge f l r) = listVec l + listVec r := by
  induction f generalizing l r with
  | zero => simp [toggleMerge, listVec_append]
  | succ f ih =>
    match l, r with
    | [], r => simp [toggleMerge, listVec_nil]
    | a :: l, [] => simp [toggleMerge, listVec_nil]
    | a :: l, b :: r =>
      rw [toggleMerge]
      split_ifs with h h'
      · rw [listVec_cons, ih, listVec_cons a l, add_assoc]
      · rw [listVec_cons, ih, listVec_cons b r]
        abel
      · obtain rfl : a = b := by omega
        have h2 : Finsupp.single a (1 : ZMod 2) + Finsupp.single a 1 = 0 := by
          rw [← Finsupp.single_add, show (1 : ZMod 2) + 1 = 0 from rfl, Finsupp.single_zero]
        rw [ih, listVec_cons, listVec_cons, add_add_add_comm, h2, zero_add]

/-- One round of merging neighbours. -/
def mergePairs : List (List ℕ) → List (List ℕ)
  | l :: r :: rest => toggleMerge (l.length + r.length) l r :: mergePairs rest
  | rest => rest

theorem sum_map_listVec_mergePairs (Ls : List (List ℕ)) :
    ((mergePairs Ls).map listVec).sum = (Ls.map listVec).sum := by
  induction Ls using mergePairs.induct with
  | case1 l r rest ih => simp [mergePairs, ih, listVec_toggleMerge, add_assoc]
  | case2 rest h => simp [mergePairs]

/-- Rounds of merging. -/
def mergeRounds : ℕ → List (List ℕ) → List ℕ
  | 0, Ls => Ls.flatten
  | f + 1, Ls => mergeRounds f (mergePairs Ls)

/-- A list of codes with the pairs of equal codes removed. -/
def cancelPairs (L : List ℕ) : List ℕ := mergeRounds (Nat.log2 L.length + 1) (L.map fun k => [k])

theorem listVec_cancelPairs (L : List ℕ) : listVec (cancelPairs L) = listVec L := by
  have h : ∀ f Ls, listVec (mergeRounds f Ls) = (Ls.map listVec).sum := by
    intro f
    induction f with
    | zero =>
      intro Ls
      simp only [mergeRounds]
      induction Ls with
      | nil => simp [listVec_nil]
      | cons l Ls ih => simp [listVec_append, ih]
    | succ f ih => intro Ls; rw [mergeRounds, ih, sum_map_listVec_mergePairs]
  rw [cancelPairs, h]
  simp [listVec, Function.comp_def]

/-- The digit `i` in base sixteen. -/
def digit (k i : ℕ) : ℕ := Nat.mod (Nat.shiftRight k (Nat.mul 4 i)) 16

/-- Evaluate a number before using it; kernel reduction is lazy otherwise. -/
@[reducible] def evaluated {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

theorem evaluated_eq {α : Type} (x : ℕ) (f : ℕ → α) : evaluated x f = f x := by cases x <;> rfl

/-- The columns `a + w` met on the way from `a` that close an empty rectangle with the required
`O`s: `P c` is the height of the point of the column `c` above the fixed corner, `O c` that of its
`O`, `M` the least height seen that an upper side must not exceed, and `hs` that of the `O` of the
column `s`. -/
noncomputable def scanFrom (n s a : ℕ) (P O : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec (fun _ _ _ => [])
    (fun _ rest w M hs =>
      evaluated (Nat.mod (Nat.add a w) n) fun c =>
      evaluated (P c) fun h =>
      evaluated (O c) fun q =>
      evaluated (cond (Nat.ble h M) h M) fun M' =>
      let next := cond (Nat.beq c s) (rest (Nat.succ w) M' q)
        (rest (Nat.succ w) (cond (Nat.ble q M') q M') hs)
      cond (Nat.ble h M && (Nat.beq s n || Nat.ble (Nat.succ hs) h)) (c :: next) next) fuel

/-- The columns that close an empty rectangle with the required `O`s together with column `a`. -/
noncomputable def scan (n s a : ℕ) (P O : ℕ → ℕ) : List ℕ :=
  cond (Nat.beq a s) (scanFrom n s a P O (n - 1) 1 n (O a))
    (scanFrom n s a P O (n - 1) 1 (O a) n)

/-- How far the value of the code `k` at `c` lies above `p`. -/
def heightAbove (n p k c : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add (digit k c) n) p) n

/-- How far the value of the code `k` at `c` lies below `q`. -/
def depthBelow (n q k c : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add q n) (digit k c)) n

/-- How far the upper edge of the cell of the value of the code `k` at `c` lies below `q`. -/
def edgeBelow (n q k c : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add q (Nat.sub n 1)) (digit k c)) n

/-- The code of a state with the values at `a` and `b` exchanged. -/
def exchange (k a b : ℕ) : ℕ :=
  Nat.sub
    (Nat.add k (Nat.add (Nat.shiftLeft (digit k b) (Nat.mul 4 a))
      (Nat.shiftLeft (digit k a) (Nat.mul 4 b))))
    (Nat.add (Nat.shiftLeft (digit k a) (Nat.mul 4 a)) (Nat.shiftLeft (digit k b) (Nat.mul 4 b)))

/-- The codes of the ends of the rectangles that leave the state with code `k`, for `O`s with code
`o`, and whose only `O` is that of the column `s`, or that have no `O` when `s = n`. -/
noncomputable def targets (n o s k : ℕ) : List ℕ :=
  (List.range n).flatMap fun a => evaluated (digit k a) fun p =>
    (scan n s a (heightAbove n p k) (heightAbove n p o)).flatMap fun b =>
      evaluated (exchange k a b) fun y => [y]

/-- The codes of the starts of the rectangles that end at the state with code `y`. -/
noncomputable def sources (n o s y : ℕ) : List ℕ :=
  (List.range n).flatMap fun a => evaluated (digit y a) fun q =>
    (scan n s a (depthBelow n q y) (edgeBelow n q o)).flatMap fun b =>
      evaluated (exchange y a b) fun x => cond (Nat.beq (exchange x a b) y) [x] []

variable {n : ℕ}

/-- The code of a state. -/
def code (x : Equiv.Perm (Fin n)) : ℕ := ∑ i : Fin n, (x i).val * 16 ^ i.val

theorem digit_sum : ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i, f i < 16) → ∀ j : Fin m,
    digit (∑ i : Fin m, f i * 16 ^ i.val) j = f j := by
  intro m
  induction m with
  | zero => exact fun _ _ j => j.elim0
  | succ m ih =>
    intro f hf j
    have hs : ∑ i : Fin (m + 1), f i * 16 ^ i.val =
        f 0 + 16 * ∑ i : Fin m, f i.succ * 16 ^ i.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hs, digit]
      change (_ >>> (4 * _)) % 16 = _
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [hs, digit]
      change (_ >>> (4 * _)) % 16 = _
      rw [Fin.val_succ, show 4 * (j.val + 1) = 4 + 4 * j.val by ring, Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow (f 0 + _) 4, show (2 : ℕ) ^ 4 = 16 from rfl,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun i => f i.succ) (fun i => hf i.succ) j

theorem digit_code (hn : n ≤ 16) (x : Equiv.Perm (Fin n)) (i : Fin n) :
    digit (code x) i = x i :=
  digit_sum (fun j => (x j).val) (fun j => lt_of_lt_of_le (x j).isLt hn) i

theorem code_injective (hn : n ≤ 16) : Function.Injective (code : Equiv.Perm (Fin n) → ℕ) :=
  fun x y h => Equiv.ext fun i => Fin.ext (by rw [← digit_code hn x, h, digit_code hn y])

theorem exchange_code (hn : n ≤ 16) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    exchange (code x) a b = code (x * Equiv.swap a b) := by
  rw [exchange, digit_code hn, digit_code hn]
  change code x + ((x b).val <<< (4 * (a : ℕ)) + (x a).val <<< (4 * (b : ℕ))) -
    ((x a).val <<< (4 * (a : ℕ)) + (x b).val <<< (4 * (b : ℕ))) = _
  simp only [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
  by_cases hab : a = b
  · subst hab
    rw [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
    omega
  · have hsplit : ∀ g : Fin n → ℕ, ∑ i, g i = g a + (g b + ∑ i ∈ {a, b}ᶜ, g i) := fun g => by
      rw [← add_assoc, ← Finset.sum_pair hab, Finset.sum_add_sum_compl]
    have hrest : ∑ i ∈ ({a, b} : Finset (Fin n))ᶜ, ((x * Equiv.swap a b) i).val * 16 ^ i.val =
        ∑ i ∈ ({a, b} : Finset (Fin n))ᶜ, (x i).val * 16 ^ i.val := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
    unfold code
    rw [hsplit, hsplit fun i => ((x * Equiv.swap a b) i).val * 16 ^ i.val, hrest,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    omega

theorem ble_eq_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

theorem beq_eq_decide (x y : ℕ) : Nat.beq x y = decide (x = y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem mod_cases {x m : ℕ} (h : x < 2 * m) : x < m ∧ x % m = x ∨ m ≤ x ∧ x % m = x - m :=
  (lt_or_ge x m).imp (fun h' => ⟨h', Nat.mod_eq_of_lt h'⟩)
    fun h' => ⟨h', by rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]⟩

/-- The rectangle that goes from column `a` over `w` columns is empty and has the required
`O`s, in the heights of a scan. -/
def IsClear (n s a : ℕ) (P O : ℕ → ℕ) (w : ℕ) : Prop :=
  (∀ u < w, 1 ≤ u → P ((a + w) % n) ≤ P ((a + u) % n)) ∧
    (∀ u < w, (a + u) % n ≠ s → P ((a + w) % n) ≤ O ((a + u) % n)) ∧
      (s = n ∨ ∃ u < w, (a + u) % n = s ∧ O ((a + u) % n) < P ((a + w) % n))

instance (n s a : ℕ) (P O : ℕ → ℕ) (w : ℕ) : Decidable (IsClear n s a P O w) := by
  unfold IsClear; infer_instance

theorem scanFrom_eq (n s a : ℕ) (P O : ℕ → ℕ) (hP : ∀ c, P c < n) : ∀ (fuel w M hs : ℕ),
    w + fuel = n →
    (∀ h < n, h ≤ M ↔ (∀ u < w, 1 ≤ u → h ≤ P ((a + u) % n)) ∧
      ∀ u < w, (a + u) % n ≠ s → h ≤ O ((a + u) % n)) →
    (∀ h < n, hs < h ↔ ∃ u < w, (a + u) % n = s ∧ O ((a + u) % n) < h) → 1 ≤ w →
    scanFrom n s a P O fuel w M hs =
      ((List.range' w fuel).filter fun u => decide (IsClear n s a P O u)).map
        fun u => (a + u) % n := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro w M hs hfuel hM hE hw
    set c := (a + w) % n with hc
    have hclear : (Nat.ble (P c) M && (Nat.beq s n || Nat.ble (Nat.succ hs) (P c))) =
        decide (IsClear n s a P O w) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
        Nat.ble_eq, Nat.succ_le_iff, decide_eq_true_eq, hM _ (hP c), hE _ (hP c), IsClear, ← hc,
        and_assoc]
    have hstep : scanFrom n s a P O (fuel + 1) w M hs =
        cond (decide (IsClear n s a P O w))
          (c :: (cond (Nat.beq c s)
            (scanFrom n s a P O fuel (w + 1) (cond (Nat.ble (P c) M) (P c) M) (O c))
            (scanFrom n s a P O fuel (w + 1)
              (cond (Nat.ble (O c) (cond (Nat.ble (P c) M) (P c) M)) (O c)
                (cond (Nat.ble (P c) M) (P c) M)) hs)))
          (cond (Nat.beq c s)
            (scanFrom n s a P O fuel (w + 1) (cond (Nat.ble (P c) M) (P c) M) (O c))
            (scanFrom n s a P O fuel (w + 1)
              (cond (Nat.ble (O c) (cond (Nat.ble (P c) M) (P c) M)) (O c)
                (cond (Nat.ble (P c) M) (P c) M)) hs)) := by
      rw [← hclear]
      simp only [scanFrom, evaluated_eq]
      rfl
    have hmin : ∀ x y h : ℕ, h ≤ cond (Nat.ble x y) x y ↔ h ≤ x ∧ h ≤ y := fun x y h => by
      rw [ble_eq_decide]
      by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
    have hrec : cond (Nat.beq c s)
        (scanFrom n s a P O fuel (w + 1) (cond (Nat.ble (P c) M) (P c) M) (O c))
        (scanFrom n s a P O fuel (w + 1)
          (cond (Nat.ble (O c) (cond (Nat.ble (P c) M) (P c) M)) (O c)
            (cond (Nat.ble (P c) M) (P c) M)) hs) =
        ((List.range' (w + 1) fuel).filter fun u => decide (IsClear n s a P O u)).map
          fun u => (a + u) % n := by
      by_cases hcs : c = s
      · rw [beq_eq_decide, decide_eq_true hcs, cond_true]
        refine ih _ _ _ (by omega) (fun h hh => ?_) (fun h hh => ?_) (by omega)
        · rw [hmin, hM h hh, Nat.forall_lt_succ_right (n := w), Nat.forall_lt_succ_right (n := w)]
          simp [← hc, hcs, hw]
          tauto
        · refine ⟨fun hlt => ⟨w, by omega, hcs, hlt⟩, fun ⟨u, hu, hus, hlt⟩ => ?_⟩
          rwa [hcs, ← hus]
      · rw [beq_eq_decide, decide_eq_false hcs, cond_false]
        refine ih _ _ _ (by omega) (fun h hh => ?_) (fun h hh => ?_) (by omega)
        · rw [hmin, hmin, hM h hh, Nat.forall_lt_succ_right (n := w),
            Nat.forall_lt_succ_right (n := w)]
          simp [← hc, hcs, hw]
          tauto
        · rw [hE h hh]
          refine ⟨fun ⟨u, hu, h'⟩ => ⟨u, by omega, h'⟩, fun ⟨u, hu, hus, h'⟩ => ?_⟩
          rcases (Nat.lt_succ_iff_lt_or_eq.1 hu) with hu | rfl
          · exact ⟨u, hu, hus, h'⟩
          · exact absurd hus hcs
    rw [hstep, hrec, List.range'_succ, List.filter_cons]
    by_cases hcl : IsClear n s a P O w
    · rw [decide_eq_true hcl, cond_true, if_pos rfl, List.map_cons]
    · rw [decide_eq_false hcl, cond_false, if_neg (by decide)]

/-- The scan lists the columns of the clear rectangles, ordered by width. -/
theorem scan_eq (n s : ℕ) (a : Fin n) (P O : ℕ → ℕ) (hP : ∀ c, P c < n) :
    scan n s a P O =
      ((List.range' 1 (n - 1)).filter fun u => decide (IsClear n s a P O u)).map
        fun u => (a + u) % n := by
  have h1 : ∀ (q : ℕ → Prop), (∀ u < 1, q u) ↔ q 0 := fun q =>
    ⟨fun h => h 0 Nat.one_pos, fun h u hu => by rwa [Nat.lt_one_iff.1 hu]⟩
  have ha : (a + 0 : ℕ) % n = a := Nat.mod_eq_of_lt a.isLt
  have hn : 1 + (n - 1) = n := by have := a.isLt; omega
  rw [scan]
  by_cases has : (a : ℕ) = s
  · rw [beq_eq_decide, decide_eq_true has, cond_true]
    refine scanFrom_eq n s a P O hP _ _ _ _ hn (fun h hh => ?_) (fun h hh => ?_) le_rfl
    · rw [h1, h1, ha]
      simp [has, hh.le]
    · exact ⟨fun hlt => ⟨0, Nat.one_pos, ha.trans has, by rwa [ha]⟩,
        fun ⟨u, hu, _, hlt⟩ => by rwa [Nat.lt_one_iff.1 hu, ha] at hlt⟩
  · rw [beq_eq_decide, decide_eq_false has, cond_false]
    refine scanFrom_eq n s a P O hP _ _ _ _ hn (fun h hh => ?_) (fun h hh => ?_) le_rfl
    · rw [h1, h1, ha]
      simp [has]
    · exact ⟨fun hlt => absurd hlt (by omega),
        fun ⟨u, hu, hus, _⟩ => absurd (by rwa [Nat.lt_one_iff.1 hu, ha] at hus) has⟩

/-- The set of columns with number `s`: one column, or none. -/
def marked (n s : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => (j : ℕ) = s

theorem add_gap_mod {a b : Fin n} :
    ∃ w < n, ((a : ℕ) + w) % n = b ∧ ∀ u < n, ((a : ℕ) + u) % n = b → u = w := by
  have := a.isLt
  have := b.isLt
  refine ⟨if (a : ℕ) ≤ b then (b : ℕ) - a else (b : ℕ) + n - a, by split_ifs <;> omega, ?_,
    fun u hu h => ?_⟩
  · rcases mod_cases (x := (a : ℕ) + if (a : ℕ) ≤ b then (b : ℕ) - a else (b : ℕ) + n - a)
      (m := n) (by split_ifs <;> omega) with ⟨h', e⟩ | ⟨h', e⟩ <;> rw [e] <;>
      split_ifs at h' ⊢ <;> omega
  · rcases mod_cases (x := (a : ℕ) + u) (m := n) (by omega) with ⟨h', e⟩ | ⟨h', e⟩ <;>
      rw [e] at h <;> split_ifs <;> omega

/-- **The scan finds the rectangles**: with heights that measure the open and the half-open side
of the rectangle at `a` and `b`, clearness is emptiness with the required `O`s. -/
theorem isClear_iff (G : Diagram n) (x : Equiv.Perm (Fin n)) {s : ℕ} (hs : s ≤ n) (a b : Fin n)
    {w : ℕ} (hw : w < n) (hw0 : 1 ≤ w) (hb : ((a : ℕ) + w) % n = b) (P O : ℕ → ℕ)
    (hP : ∀ c : Fin n, c ≠ a → c ≠ b →
      (InOpenArc (x a) (x b) (x c) ↔ P c < P b))
    (hO : ∀ c : Fin n, InArc (x a) (x b) (G.O c) ↔ O c < P b) :
    IsClear n s a P O w ↔
      G.RectCond (marked n s) x a b := by
  unfold Diagram.RectCond
  have ha := a.isLt
  -- the columns of the strip, by their distance from `a`
  have hcol : ∀ u < n, ∀ c : Fin n, ((a : ℕ) + u) % n = c →
      ((u < w ↔ InArc a b c) ∧ (1 ≤ u ∧ u < w ↔ InOpenArc a b c)) := by
    intro u hu c hc
    have := c.isLt
    have := b.isLt
    simp only [InArc, InOpenArc, Fin.le_def, Fin.lt_def]
    rcases mod_cases (x := (a : ℕ) + u) (m := n) (by omega) with ⟨h, e⟩ | ⟨h, e⟩ <;>
      rcases mod_cases (x := (a : ℕ) + w) (m := n) (by omega) with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e] at hc <;> rw [e'] at hb <;> constructor <;> constructor <;> omega
  have hab : a ≠ b := fun h => by
    rw [← h] at hb
    rcases mod_cases (x := (a : ℕ) + w) (m := n) (by omega) with ⟨h', e⟩ | ⟨h', e⟩ <;>
      rw [e] at hb <;> omega
  simp only [IsClear, hb, ne_eq, hab, not_false_eq_true, true_and, marked, Finset.mem_filter,
    Finset.mem_univ]
  constructor
  · rintro ⟨hemp, hother, hmark⟩
    refine ⟨fun i hi hi' => ?_, fun j => ⟨fun ⟨hj, hj'⟩ => ?_, fun hj => ?_⟩⟩
    · obtain ⟨u, hu, hui, -⟩ := add_gap_mod (a := a) (b := i)
      obtain ⟨h1, h2⟩ := (hcol u hu i hui).2.2 hi
      have hia : i ≠ a := fun e => by
        simp only [InOpenArc, e, Fin.lt_def] at hi
        omega
      have hib : i ≠ b := fun e => by
        simp only [InOpenArc, e, Fin.lt_def] at hi
        omega
      have := hemp u h2 h1
      rw [hui] at this
      exact absurd ((hP i hia hib).1 hi') (not_lt.2 this)
    · obtain ⟨u, hu, hui, -⟩ := add_gap_mod (a := a) (b := j)
      by_contra hne
      have := hother u ((hcol u hu j hui).1.2 hj) (by rwa [hui])
      rw [hui] at this
      exact absurd ((hO j).1 hj') (not_lt.2 this)
    · obtain h | ⟨u, hu, hus, hlt⟩ := hmark
      · exact absurd (hj.trans h) j.isLt.ne
      · have hui : ((a : ℕ) + u) % n = j := hus.trans hj.symm
        rw [hui] at hlt
        exact ⟨(hcol u (hu.trans hw) j hui).1.1 hu, (hO j).2 hlt⟩
  · rintro ⟨hemp, hO'⟩
    have hc : ∀ u, ∃ c : Fin n, ((a : ℕ) + u) % n = c :=
      fun u => ⟨⟨_, Nat.mod_lt _ (by omega)⟩, rfl⟩
    refine ⟨fun u hu hu1 => ?_, fun u hu hus => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hc u
      have hca := (hcol u (hu.trans hw) c hc).2.1 ⟨hu1, hu⟩
      have hne : c ≠ a := fun e => by
        simp only [InOpenArc, e, Fin.lt_def] at hca
        omega
      have hnb : c ≠ b := fun e => by
        simp only [InOpenArc, e, Fin.lt_def] at hca
        omega
      rw [hc, ← not_lt]
      exact fun h => hemp c hca ((hP c hne hnb).2 h)
    · obtain ⟨c, hc⟩ := hc u
      rw [hc] at hus ⊢
      rw [← not_lt]
      exact fun h => hus ((hO' c).1 ⟨(hcol u (hu.trans hw) c hc).1.1 hu, (hO c).2 h⟩)
    · rcases hs.eq_or_lt with h | h
      · exact Or.inl h
      · obtain ⟨hj, hj'⟩ := (hO' ⟨s, h⟩).2 rfl
        obtain ⟨u, hu, hui, -⟩ := add_gap_mod (a := a) (b := ⟨s, h⟩)
        exact Or.inr ⟨u, (hcol u hu _ hui).1.2 hj, hui, by rw [hui]; exact (hO _).1 hj'⟩

/-- A combination of states, on their codes. -/
noncomputable def codeVec (v : Equiv.Perm (Fin n) →₀ ZMod 2) : ℕ →₀ ZMod 2 :=
  Finsupp.mapDomain code v

theorem listVec_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    listVec (l.flatMap g) = (l.map fun k => listVec (g k)).sum := by
  induction l with
  | nil => simp [listVec_nil]
  | cons k l ih => simp [listVec_append, ih]

/-- Sums over a scan as sums over the pairs of columns. -/
theorem listVec_flatMap_scan (s : ℕ) (a : Fin n) (P O : ℕ → ℕ) (hP : ∀ c, P c < n)
    (good : Fin n → Prop) [DecidablePred good] (hgood : ¬good a)
    (hiff : ∀ b : Fin n, ∀ w < n, 1 ≤ w → ((a : ℕ) + w) % n = b →
      (IsClear n s a P O w ↔ good b))
    (f : ℕ → List ℕ) :
    listVec ((scan n s a P O).flatMap f) =
      ∑ b : Fin n, if good b then listVec (f b) else 0 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  let nx : ℕ → Fin n := fun w => ⟨((a : ℕ) + w) % n, Nat.mod_lt _ hn⟩
  rw [scan_eq n s a P O hP, List.flatMap_map, listVec_flatMap,
    ← List.sum_toFinset _ (List.Nodup.filter _ (List.nodup_range' (step := 1))),
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ => nx w) ?_ ?_ ?_ fun _ _ => rfl
  · intro w hw
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hw
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hiff (nx w) w (by omega) hw.1.1 rfl).1 hw.2⟩
  · intro w hw w' hw' h
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hw hw'
    obtain ⟨v, -, -, huniq⟩ := add_gap_mod (a := a) (b := nx w)
    rw [huniq w (by omega) rfl, huniq w' (by omega) (congrArg Fin.val h).symm]
  · intro b hb
    obtain ⟨v, hv, hvb, -⟩ := add_gap_mod (a := a) (b := b)
    have hv1 : 1 ≤ v := by
      by_contra h
      obtain rfl : v = 0 := by omega
      rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt] at hvb
      exact hgood (Fin.ext hvb ▸ (Finset.mem_filter.1 hb).2)
    refine ⟨v, ?_, Fin.ext hvb⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨by omega, (hiff b v hv hv1 hvb).2 (Finset.mem_filter.1 hb).2⟩

theorem rectCount_single_eq (G : Diagram n) (s : ℕ) (x : Equiv.Perm (Fin n)) :
    G.rectCount (marked n s) (Finsupp.single x 1) =
      ∑ a : Fin n, ∑ b : Fin n, if G.RectCond (marked n s) x a b then
        Finsupp.single (x * Equiv.swap a b) 1 else 0 := by
  rw [Diagram.rectCount_single, ← Finset.sum_filter, Finset.filter_filter,
    EmptyRectB.sum_filter_src x (fun r => G.rectContent r.rect = marked n s) _
      (fun a b => ∀ j, (InArc a b j ∧ InArc (x a) (x b) (G.O j)) ↔ j ∈ marked n s)
      (fun a b => Finsupp.single (x * Equiv.swap a b) 1) ?_ fun _ _ _ _ => rfl]
  · rfl
  · intro a b hab h
    rw [Finset.ext_iff]
    refine forall_congr' fun j => ?_
    rw [Diagram.rectContent, Finset.mem_filter, EmptyRectB.chain_ofCols]
    simp

theorem inOpenArc_iff_mod {p q v : Fin n} (hv : v ≠ p) :
    InOpenArc p q v ↔ ((v : ℕ) + n - p) % n < ((q : ℕ) + n - p) % n := by
  simp only [InOpenArc, Fin.lt_def]
  have := Fin.val_ne_of_ne hv
  have := p.isLt
  have := q.isLt
  have := v.isLt
  rcases mod_cases (x := (v : ℕ) + n - p) (m := n) (by omega) with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases mod_cases (x := (q : ℕ) + n - p) (m := n) (by omega) with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] <;> omega

theorem inArc_iff_mod {p q v : Fin n} :
    InArc p q v ↔ ((v : ℕ) + n - p) % n < ((q : ℕ) + n - p) % n := by
  simp only [InArc, Fin.lt_def, Fin.le_def]
  have := p.isLt
  have := q.isLt
  have := v.isLt
  rcases mod_cases (x := (v : ℕ) + n - p) (m := n) (by omega) with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases mod_cases (x := (q : ℕ) + n - p) (m := n) (by omega) with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] <;> omega

theorem inOpenArc_iff_mod_top {p q v : Fin n} (hv : v ≠ q) (hpq : p ≠ q) :
    InOpenArc p q v ↔ ((q : ℕ) + n - v) % n < ((q : ℕ) + n - p) % n := by
  simp only [InOpenArc, Fin.lt_def]
  have := Fin.val_ne_of_ne hv
  have := Fin.val_ne_of_ne hpq
  have := p.isLt
  have := q.isLt
  have := v.isLt
  rcases mod_cases (x := (q : ℕ) + n - v) (m := n) (by omega) with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases mod_cases (x := (q : ℕ) + n - p) (m := n) (by omega) with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] <;> omega

theorem inArc_iff_mod_top {p q v : Fin n} (hpq : p ≠ q) :
    InArc p q v ↔ ((q : ℕ) + (n - 1) - v) % n < ((q : ℕ) + n - p) % n := by
  simp only [InArc, Fin.lt_def, Fin.le_def]
  have := Fin.val_ne_of_ne hpq
  have := p.isLt
  have := q.isLt
  have := v.isLt
  rcases mod_cases (x := (q : ℕ) + (n - 1) - v) (m := n) (by omega) with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases mod_cases (x := (q : ℕ) + n - p) (m := n) (by omega) with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] <;> omega

/-- The sources with a given left column, at one state. -/
theorem sources_column (hn : n ≤ 16) (G : Diagram n) {s : ℕ} (hs : s ≤ n) (y : ℕ)
    (x : Equiv.Perm (Fin n)) (a : Fin n) :
    ∑ b : Fin n, Finsupp.linearCombination (ZMod 2)
        (fun z : Equiv.Perm (Fin n) => Finsupp.single y (1 : ZMod 2) (code z))
        (if G.RectCond (marked n s) x a b then
          (Finsupp.single (x * Equiv.swap a b) 1 : Equiv.Perm (Fin n) →₀ ZMod 2) else 0) =
      listVec ((scan n s a (depthBelow n (digit y a) y)
        (edgeBelow n (digit y a) (code G.O))).flatMap fun b => evaluated (exchange y a b) fun z =>
          cond (Nat.beq (exchange z a b) y) [z] []) (code x) := by
  by_cases hy : ∃ b, code (x * Equiv.swap a b) = y
  · obtain ⟨b₀, hb₀⟩ := hy
    obtain ⟨z, hz⟩ : ∃ z, x * Equiv.swap a b₀ = z := ⟨_, rfl⟩
    rw [← hb₀, hz]
    rw [listVec_flatMap_scan s a (depthBelow n (digit (code z) a) (code z))
      (edgeBelow n (digit (code z) a) (code G.O)) (fun _ => Nat.mod_lt _ a.pos)
      (fun b => G.RectCond (marked n s) (z * Equiv.swap a b) a b) (fun h => h.1 rfl)
      (fun b w hw hw0 hb => ?_), Finsupp.finsetSum_apply]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [evaluated_eq, exchange_code hn, exchange_code hn, mul_assoc, Equiv.swap_mul_self,
        mul_one, Nat.beq_refl, cond_true]
      by_cases hx : z * Equiv.swap a b = x
      · rw [hx]
        have hxz : x * Equiv.swap a b = z := by rw [← hx, mul_assoc, Equiv.swap_mul_self, mul_one]
        split_ifs <;> simp [hxz, listVec]
      · have hxz : x * Equiv.swap a b ≠ z := fun e => hx (by
          rw [← e, mul_assoc, Equiv.swap_mul_self, mul_one])
        have h1 : code (x * Equiv.swap a b) ≠ code z := fun e => hxz (code_injective hn e)
        have h2 : code (z * Equiv.swap a b) ≠ code x := fun e => hx (code_injective hn e)
        split_ifs <;> simp [listVec, Finsupp.single_apply, h1.symm, h2]
    · have hne : a ≠ b := fun h => by
        have := a.isLt
        rw [← h] at hb
        rcases mod_cases (x := (a : ℕ) + w) (m := n) (by omega) with ⟨h', e⟩ | ⟨h', e⟩ <;>
          rw [e] at hb <;> omega
      have hza : (z * Equiv.swap a b) a = z b := by simp
      have hzb : (z * Equiv.swap a b) b = z a := by simp
      refine isClear_iff G (z * Equiv.swap a b) hs a b hw hw0 hb _ _ (fun c hca hcb => ?_)
        fun c => ?_
      · change _ ↔ (digit (code z) a + n - digit (code z) c) % n <
          (digit (code z) a + n - digit (code z) b) % n
        rw [digit_code hn, digit_code hn, digit_code hn, hza, hzb, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hca hcb]
        exact inOpenArc_iff_mod_top (fun e => hca (z.injective e))
          fun e => hne (z.injective e).symm
      · change _ ↔ (digit (code z) a + (n - 1) - digit (code G.O) c) % n <
          (digit (code z) a + n - digit (code z) b) % n
        rw [digit_code hn, digit_code hn, digit_code hn, hza, hzb]
        exact inArc_iff_mod_top fun e => hne (z.injective e).symm
  · have hl : ∀ b, Finsupp.linearCombination (ZMod 2)
        (fun z : Equiv.Perm (Fin n) => Finsupp.single y (1 : ZMod 2) (code z))
        (if G.RectCond (marked n s) x a b then
          (Finsupp.single (x * Equiv.swap a b) 1 : Equiv.Perm (Fin n) →₀ ZMod 2) else 0) = 0 :=
      fun b => by
        split_ifs
        · simp [Ne.symm fun e => hy ⟨b, e⟩]
        · rw [map_zero]
    rw [Finset.sum_eq_zero fun b _ => hl b, listVec_apply, List.count_eq_zero.2, Nat.cast_zero]
    simp only [List.mem_flatMap, evaluated_eq, not_exists, not_and]
    intro b hb
    rcases hbeq : Nat.beq (exchange (exchange y a b) a b) y
    · simp
    · simp only [cond_true, List.mem_singleton]
      intro e
      rw [scan_eq n s a (depthBelow n (digit y a) y) (edgeBelow n (digit y a) (code G.O))
        (fun _ => Nat.mod_lt _ a.pos),
        List.mem_map] at hb
      obtain ⟨w, -, rfl⟩ := hb
      rw [← e] at hbeq
      exact hy ⟨⟨((a : ℕ) + w) % n, Nat.mod_lt _ a.pos⟩,
        (exchange_code hn x a ⟨_, Nat.mod_lt _ a.pos⟩).symm.trans (Nat.eq_of_beq_eq_true hbeq)⟩

/-- **Images**: the list of the targets codes the image. -/
theorem rectCount_codeVec (hn : n ≤ 16) (G : Diagram n) (s : ℕ) (hs : s ≤ n)
    {v : Equiv.Perm (Fin n) →₀ ZMod 2} {L : List ℕ} (hv : codeVec v = listVec L) :
    codeVec (G.rectCount (marked n s) v) =
      listVec (cancelPairs (L.flatMap (targets n (code G.O) s))) := by
  let T := Finsupp.linearCombination (ZMod 2) fun k => listVec (targets n (code G.O) s k)
  have h : ∀ v, codeVec (G.rectCount (marked n s) v) = T (codeVec v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp [codeVec]
    | add f g hf hg =>
      simp only [codeVec, map_add, Finsupp.mapDomain_add] at hf hg ⊢
      rw [hf, hg]
    | single x c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      simp only [codeVec, Finsupp.mapDomain_smul, map_smul]
      congr 1
      rw [rectCount_single_eq G s, Finsupp.mapDomain_single,
        Finsupp.linearCombination_single, one_smul, targets, listVec_flatMap,
        ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def,
        Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Function.comp_apply, evaluated_eq, digit_code hn,
        listVec_flatMap_scan s a (heightAbove n (x a) (code x))
        (heightAbove n (x a) (code G.O))
        (fun _ => Nat.mod_lt _ a.pos)
        (fun b => G.RectCond (marked n s) x a b) (fun h => h.1 rfl) (fun b w hw hw0 hb => ?_),
        Finsupp.mapDomain_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [evaluated_eq, Finsupp.mapDomain_single, exchange_code hn]
          simp [listVec]
        · rw [Finsupp.mapDomain_zero]
      · refine isClear_iff G x hs a b hw hw0 hb _ _ (fun c hca hcb => ?_) fun c => ?_
        · change _ ↔ (digit (code x) c + n - (x a : ℕ)) % n < (digit (code x) b + n - (x a : ℕ)) % n
          rw [digit_code hn, digit_code hn]
          exact inOpenArc_iff_mod (fun e => hca (x.injective e))
        · change _ ↔ (digit (code G.O) c + n - (x a : ℕ)) % n <
            (digit (code x) b + n - (x a : ℕ)) % n
          rw [digit_code hn, digit_code hn]
          exact inArc_iff_mod
  rw [h, hv, listVec_cancelPairs]
  induction L generalizing v with
  | nil => simp [listVec_nil]
  | cons k L ih =>
    clear hv
    rw [List.flatMap_cons, listVec_cons, listVec_append, map_add,
      Finsupp.linearCombination_single, one_smul]
    congr 1
    clear ih v
    induction L with
    | nil => simp [listVec_nil]
    | cons k L ih =>
      rw [List.flatMap_cons, listVec_cons, listVec_append, map_add,
        Finsupp.linearCombination_single, one_smul, ih]

/-- The functional of a list: how often, modulo two, a state is on it. -/
noncomputable def listFunctional (n : ℕ) (T : List ℕ) :
    (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x => listVec T (code x)

/-- **Preimages**: the functional of a list pulled back is that of the list of the sources. -/
theorem listFunctional_rectCount (hn : n ≤ 16) (G : Diagram n) (s : ℕ) (hs : s ≤ n)
    (T : List ℕ) (v : Equiv.Perm (Fin n) →₀ ZMod 2) :
    listFunctional n T (G.rectCount (marked n s) v) =
      listFunctional n (cancelPairs (T.flatMap (sources n (code G.O) s))) v := by
  refine LinearMap.congr_fun (f := (listFunctional n T).comp (G.rectCount (marked n s)))
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) v
  simp only [listFunctional, LinearMap.comp_apply, Finsupp.lsingle_apply,
    rectCount_single_eq G s, map_sum, Finsupp.linearCombination_single, one_smul,
    listVec_cancelPairs]
  induction T with
  | nil =>
    simp only [listVec_nil, List.flatMap_nil, Finsupp.zero_apply, Finsupp.linearCombination_apply,
      smul_zero, Finsupp.sum, Finset.sum_const_zero]
  | cons y T ih =>
    have h : ∀ z : Equiv.Perm (Fin n) →₀ ZMod 2, Finsupp.linearCombination (ZMod 2)
        (fun x => listVec (y :: T) (code x)) z = Finsupp.linearCombination (ZMod 2)
          (fun x => Finsupp.single y (1 : ZMod 2) (code x)) z + Finsupp.linearCombination (ZMod 2)
          (fun x => listVec T (code x)) z := fun z => by
      simp only [listVec_cons, Finsupp.linearCombination_apply, Finsupp.add_apply, smul_add]
      exact Finsupp.sum_add
    simp only [h, Finset.sum_add_distrib, ih, List.flatMap_cons, listVec_append, Finsupp.add_apply]
    congr 1
    rw [sources, listVec_flatMap, ← List.map_coe_finRange_eq_range, List.map_map,
      ← Fin.sum_univ_def, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.comp_apply, evaluated_eq]
    exact sources_column hn G hs y x a

/-- The value of the functional of `T` on the combination of the list `L`. -/
theorem listFunctional_of_codeVec (T : List ℕ) {v : Equiv.Perm (Fin n) →₀ ZMod 2} {L : List ℕ}
    (hv : codeVec v = listVec L) :
    listFunctional n T v = ((L.map fun k => T.count k).sum : ℕ) := by
  have h : listFunctional n T v =
      Finsupp.linearCombination (ZMod 2) (fun k => listVec T k) (codeVec v) := by
    rw [codeVec, Finsupp.linearCombination_mapDomain]
    rfl
  rw [h, hv]
  clear hv h
  induction L with
  | nil => simp [listVec_nil]
  | cons k L ih =>
    rw [listVec_cons, map_add, ih, Finsupp.linearCombination_single, one_smul, listVec_apply]
    simp

/-- The number of codes on both of two increasing lists. -/
def countCommon : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _, [] => 0
  | f + 1, a :: l, b :: r =>
    if a < b then countCommon f l (b :: r)
    else if b < a then countCommon f (a :: l) r
    else countCommon f l r + 1

/-- Whether a list of codes is increasing. -/
def isIncreasing : List ℕ → Bool
  | a :: b :: r => decide (a < b) && isIncreasing (b :: r)
  | _ => true

theorem pairwise_of_isIncreasing : ∀ {L : List ℕ}, isIncreasing L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: r, h => by
    rw [isIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' := pairwise_of_isIncreasing h.2
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, h'⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons h' hc)

theorem countCommon_eq : ∀ (f : ℕ) (L T : List ℕ), L.length + T.length < f →
    L.Pairwise (· < ·) → T.Pairwise (· < ·) →
    countCommon f L T = (L.map fun k => T.count k).sum := by
  intro f
  induction f with
  | zero => omega
  | succ f ih =>
    intro L T hlen hL hT
    match L, T with
    | [], T => simp [countCommon]
    | a :: l, [] => simp [countCommon]
    | a :: l, b :: r =>
      obtain ⟨hla, hl⟩ := List.pairwise_cons.1 hL
      obtain ⟨hrb, hr⟩ := List.pairwise_cons.1 hT
      simp only [List.length_cons] at hlen
      rw [countCommon]
      split_ifs with h h'
      · have h0 : (b :: r).count a = 0 := List.count_eq_zero.2 fun hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · omega
          · exact absurd (hrb a hm) (by omega)
        rw [ih l (b :: r) (by simp only [List.length_cons]; omega) hl hT, List.map_cons,
          List.sum_cons, h0, zero_add]
      · rw [ih (a :: l) r (by simp only [List.length_cons]; omega) hL hr]
        refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
        refine (List.count_cons_of_ne ?_).symm
        rcases List.mem_cons.1 hk with rfl | hk
        · omega
        · have := hla k hk
          omega
      · obtain rfl : a = b := by omega
        have h0 : r.count a = 0 := List.count_eq_zero.2 fun hm => by
          exact absurd (hrb a hm) (by omega)
        rw [ih l r (by omega) hl hr, List.map_cons, List.sum_cons, List.count_cons_self, h0]
        rw [show (l.map fun k => (a :: r).count k) = l.map fun k => r.count k from
          List.map_congr_left fun k hk => List.count_cons_of_ne (by have := hla k hk; omega)]
        omega

end Grid.CodedState
