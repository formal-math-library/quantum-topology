/-
Words of half twists of the first slots.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowPath
import Canon.Lemmas.Braid.StrandLayer
import Canon.Lemmas.Braid.ExponentSum

/-!
# Half twists of the first slots

The half twist of the slots `0, …, n - 1` is a word in which the strands of these slots cross
each other once.  It is layered, and so its strands at the proportional depth and the slots
turned rigidly by half a turn can be joined by two segments of configurations: first the second
coordinates are changed to those of the turned slots and then the first ones.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.halfTwistWord`: the word of the half twist.
* `FloerLinks.GrigsbyNi.Twisting.twistWord`: the word of `N` full twists.
* `FloerLinks.GrigsbyNi.Twisting.mixPoint`: the point between two configurations.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.strandPerm_twistWord`: full twists fix all slots.
* `FloerLinks.GrigsbyNi.Twisting.toAdd_exponentSum_twistWord`: the exponent sum.
* `FloerLinks.GrigsbyNi.Twisting.twistWord_pattern`: the common order patterns.
-/

open Braid Real

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m n : ℕ}

/-- The letters between the first `j + 1` slots, from the left to the right. -/
def runWord (m : ℕ) (b : Bool) (j : ℕ) : List (Fin (m - 1) × Bool) :=
  ((List.finRange (m - 1)).take j).map fun i => (i, b)

/-- The half twist of the first `n` slots. -/
def halfTwistWord (m : ℕ) (b : Bool) : ℕ → List (Fin (m - 1) × Bool)
  | 0 => []
  | n + 1 => runWord m b n ++ halfTwistWord m b n

/-- The word of `N` full twists of the first `n` of `m` slots. -/
def twistWord (n m : ℕ) (N : ℤ) : List (Fin (m - 1) × Bool) :=
  (List.replicate (2 * N.natAbs) (halfTwistWord m (decide (0 < N)) n)).flatten

/-- One more slot lengthens the run by one letter. -/
theorem runWord_succ (b : Bool) {j : ℕ} (hj : j < m - 1) :
    runWord m b (j + 1) = runWord m b j ++ [(⟨j, hj⟩, b)] := by
  rw [runWord, List.take_succ_eq_append_getElem (by simpa using hj), List.map_append, runWord]
  simp

/-- The slots of the letters of a run. -/
theorem val_lt_of_mem_runWord {b : Bool} {j : ℕ} {x : Fin (m - 1) × Bool}
    (hx : x ∈ runWord m b j) : x.1.val < j ∧ x.2 = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  simp only [List.length_take] at hk
  simp
  omega

/-- The letters of a half twist lie between the turned slots and have one sign. -/
theorem of_mem_halfTwistWord {b : Bool} {x : Fin (m - 1) × Bool}
    (hx : x ∈ halfTwistWord m b n) : x.1.val + 1 < n ∧ x.2 = b := by
  induction n with
  | zero => simp [halfTwistWord] at hx
  | succ n ih =>
    rcases List.mem_append.1 hx with h | h
    · exact ⟨by have := (val_lt_of_mem_runWord h).1; omega, (val_lt_of_mem_runWord h).2⟩
    · exact ⟨by have := (ih h).1; omega, (ih h).2⟩

/-- **The letters of the full twists lie between the first `n` slots.** -/
theorem val_lt_of_mem_twistWord {N : ℤ} {x : Fin (m - 1) × Bool} (hx : x ∈ twistWord n m N) :
    x.1.val + 1 < n := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
  rw [List.eq_of_mem_replicate hl] at hx
  exact (of_mem_halfTwistWord hx).1

/-- The permutation of a run: the first slot moves to the end, the others move back. -/
theorem strandPerm_runWord (b : Bool) {j : ℕ} (hj : j ≤ m - 1) (k : Fin m) :
    ((strandPerm (runWord m b j)) k).val =
      if k.val = 0 then j else if k.val ≤ j then k.val - 1 else k.val := by
  induction j with
  | zero =>
    simp only [runWord, List.take_zero, List.map_nil, strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ j ih =>
    rw [runWord_succ b (show j < m - 1 by omega), strandPerm_append, Equiv.Perm.mul_apply,
      strandPerm_cons, strandPerm_nil, one_mul, adjSwap_val, ih (by omega)]
    dsimp only
    split_ifs <;> omega

/-- The permutation of a half twist reverses the turned slots. -/
theorem strandPerm_halfTwistWord (b : Bool) (hn : n ≤ m) (k : Fin m) :
    ((strandPerm (halfTwistWord m b n)) k).val = if k.val < n then n - 1 - k.val else k.val := by
  induction n generalizing k with
  | zero => simp [halfTwistWord]
  | succ n ih =>
    rw [halfTwistWord, strandPerm_append, Equiv.Perm.mul_apply, ih (by omega),
      strandPerm_runWord b (by omega)]
    split_ifs <;> omega

/-- Two half twists bring every slot back. -/
theorem strandPerm_halfTwistWord_mul_self (b : Bool) (hn : n ≤ m) :
    strandPerm (halfTwistWord m b n) * strandPerm (halfTwistWord m b n) = 1 := by
  ext k
  rw [Equiv.Perm.mul_apply, strandPerm_halfTwistWord b hn, strandPerm_halfTwistWord b hn,
    Equiv.Perm.one_apply]
  split_ifs <;> omega

/-- The permutation of a repeated word is a power. -/
theorem strandPerm_flatten_replicate (u : List (Fin (m - 1) × Bool)) (j : ℕ) :
    strandPerm (List.replicate j u).flatten = strandPerm u ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.flatten_cons, strandPerm_append, ih, pow_succ]

/-- **Full twists bring every slot back.** -/
theorem strandPerm_twistWord (hn : n ≤ m) (N : ℤ) : strandPerm (twistWord n m N) = 1 := by
  rw [twistWord, strandPerm_flatten_replicate, pow_mul, pow_two,
    strandPerm_halfTwistWord_mul_self _ hn, one_pow]

/-- Twice the length of a half twist. -/
theorem two_mul_length_halfTwistWord (b : Bool) (hn : n ≤ m) :
    2 * (halfTwistWord m b n).length = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [halfTwistWord, List.length_append, runWord, List.length_map, List.length_take,
      List.length_finRange, min_eq_left (by omega), mul_add, ih (by omega), Nat.add_sub_cancel]
    rcases n with - | n
    · rfl
    · rw [Nat.add_sub_cancel]
      ring

/-- **The exponent sum of the full twists.** -/
theorem toAdd_exponentSum_twistWord (hn : n ≤ m) (N : ℤ) :
    Multiplicative.toAdd (BraidGroup.exponentSum m
      (BraidGroup.mk m (FreeGroup.mk (twistWord n m N)))) = N * n * ((n : ℤ) - 1) := by
  have hb : ∀ x ∈ twistWord n m N, x.2 = decide (0 < N) := fun x hx => by
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    rw [List.eq_of_mem_replicate hl] at hx
    exact (of_mem_halfTwistWord hx).2
  have hlen : ((twistWord n m N).length : ℤ) = |N| * n * ((n : ℤ) - 1) := by
    rw [twistWord, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      mul_right_comm, two_mul_length_halfTwistWord _ hn, Nat.cast_mul, Nat.cast_mul,
      Int.natCast_natAbs]
    rcases n with - | n
    · simp
    · push_cast
      ring
  rw [BraidGroup.toAdd_exponentSum_mk]
  by_cases hN : 0 < N
  · rw [List.countP_eq_length.2 fun x hx => by simp [hb x hx, hN],
      List.countP_eq_zero.2 fun x hx => by simp [hb x hx, hN], hlen, abs_of_pos hN]
    simp
  · rw [List.countP_eq_zero.2 fun x hx => by simp [hb x hx, hN],
      List.countP_eq_length.2 fun x hx => by simp [hb x hx, hN], hlen,
      abs_of_nonpos (not_lt.1 hN)]
    push_cast
    ring

/-- A concatenation is layered when its parts are, the ranking moved along. -/
theorem strictLayered_append (u v : List (Fin (m - 1) × Bool)) (ρ : Fin m → ℤ) :
    StrictLayered (u ++ v) ρ ↔
      StrictLayered u ρ ∧ StrictLayered v (ρ ∘ (strandPerm u).symm) := by
  induction u generalizing ρ with
  | nil =>
    rw [List.nil_append, strandPerm_nil]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a u ih =>
    rw [List.cons_append, StrictLayered, StrictLayered, ih, and_assoc]
    have h : (fun k => ρ (BraidGroup.adjSwap m a.1 k)) ∘ (strandPerm u).symm =
        ρ ∘ (strandPerm (a :: u)).symm := by
      funext k
      simp only [Function.comp_apply]
      congr 1
    rw [h]

/-- A run is layered when the first slot is the highest or the lowest, as the sign asks. -/
theorem strictLayered_runWord {b : Bool} {j : ℕ} (hj : j ≤ m - 1) {ρ : Fin m → ℤ}
    (hρ : ∀ k k' : Fin m, k.val = 0 → 0 < k'.val → k'.val ≤ j →
      if b then ρ k' < ρ k else ρ k < ρ k') : StrictLayered (runWord m b j) ρ := by
  induction j with
  | zero => exact trivial
  | succ j ih =>
    rw [runWord_succ b (show j < m - 1 by omega), strictLayered_append]
    refine ⟨ih (by omega) fun k k' h0 h1 h2 => hρ k k' h0 h1 (by omega),
      fun k k' hk hk' => ?_, trivial⟩
    dsimp only at hk hk'
    refine hρ _ _ ?_ ?_ ?_
    all_goals
      first
      | (have h := strandPerm_runWord b (show j ≤ m - 1 by omega)
          ((strandPerm (runWord m b j)).symm k)
         rw [Equiv.apply_symm_apply, hk] at h
         split_ifs at h <;> omega)
      | (have h := strandPerm_runWord b (show j ≤ m - 1 by omega)
          ((strandPerm (runWord m b j)).symm k')
         rw [Equiv.apply_symm_apply, hk'] at h
         split_ifs at h <;> omega)

/-- **A half twist is layered** by any ranking monotone on its slots as the sign asks. -/
theorem strictLayered_halfTwistWord {b : Bool} (hn : n ≤ m) {ρ : Fin m → ℤ}
    (hρ : ∀ k k' : Fin m, k.val < k'.val → k'.val < n →
      if b then ρ k' < ρ k else ρ k < ρ k') : StrictLayered (halfTwistWord m b n) ρ := by
  induction n generalizing ρ with
  | zero => exact trivial
  | succ n ih =>
    rw [halfTwistWord, strictLayered_append]
    refine ⟨strictLayered_runWord (by omega) fun k k' h0 h1 h2 => hρ k k' (by omega) (by omega),
      ih (by omega) fun k k' hk hk' => ?_⟩
    set e := strandPerm (runWord m b n) with he
    have h : ∀ i : Fin m, i.val < n → (e.symm i).val = i.val + 1 := fun i hi => by
      have := strandPerm_runWord b (show n ≤ m - 1 by omega) (e.symm i)
      rw [← he, Equiv.apply_symm_apply] at this
      split_ifs at this <;> omega
    refine hρ _ _ ?_ ?_ <;> simp only [h k (by omega), h k' hk'] <;> omega

/-- Letters between the first `n` slots leave the other strands alone and keep theirs on the
left. -/
theorem strand_range {u : List (Fin (m - 1) × Bool)} (hu : ∀ x ∈ u, x.1.val + 1 < n)
    (k : Fin m) (t : ℝ) :
    (n ≤ k.val → strand u k t = (k.val : ℂ)) ∧
      (k.val < n → (strand u k t).re ≤ (n : ℝ) - 1) := by
  induction u generalizing k t with
  | nil =>
    refine ⟨fun _ => strand_nil k t, fun h => ?_⟩
    rw [strand_nil, Complex.natCast_re]
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  | cons a u ih =>
    have ha : a.1.val + 1 < n := hu a List.mem_cons_self
    have ih' := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    rcases le_or_gt t 1 with ht | ht
    · rw [strand_cons_of_le a u k ht]
      refine ⟨fun h => halfTurn_other a (by omega) (by omega) t, fun h => ?_⟩
      have hR : (a.1.val : ℝ) + 2 ≤ n := by exact_mod_cast (show a.1.val + 2 ≤ n by omega)
      by_cases h1 : k.val = a.1.val
      · have := (halfTurn_left_re a h1 t).2
        linarith
      by_cases h2 : k.val = a.1.val + 1
      · have := (halfTurn_right_re a h2 t).2
        linarith
      rw [halfTurn_other a h1 h2, Complex.natCast_re]
      have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
    · rw [strand_cons_of_one_le a u k ht.le]
      have hv := adjSwap_val a.1 k
      refine ⟨fun h => ?_, fun h => (ih' _ _).2 ?_⟩
      · have e : BraidGroup.adjSwap m a.1 k = k := Fin.ext (by
          rw [hv]
          split_ifs <;> omega)
        rw [e]
        exact (ih' k _).1 h
      · rw [hv]
        split_ifs <;> omega

/-- The first coordinate of a turned slot. -/
theorem turnSlot_re (g : ℝ) (k : Fin m) :
    (turnSlot n g k).re = if k.val < n then
      ((n : ℝ) - 1) / 2 + ((k.val : ℝ) - ((n : ℝ) - 1) / 2) * cos (2 * π * g) else k.val := by
  unfold turnSlot
  split
  · simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, middle, Complex.div_ofNat_re, Complex.sub_re,
      Complex.natCast_re, Complex.one_re, Complex.sub_im, Complex.natCast_im,
      Complex.div_ofNat_im, Complex.one_im, cos_neg]
    ring
  · simp

/-- The second coordinate of a turned slot. -/
theorem turnSlot_im (g : ℝ) (k : Fin m) :
    (turnSlot n g k).im = if k.val < n then
      -(((k.val : ℝ) - ((n : ℝ) - 1) / 2) * sin (2 * π * g)) else 0 := by
  unfold turnSlot
  split
  · simp only [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, middle, Complex.div_ofNat_re, Complex.sub_re,
      Complex.natCast_re, Complex.one_re, Complex.sub_im, Complex.natCast_im,
      Complex.div_ofNat_im, Complex.one_im, sin_neg]
    ring
  · simp

/-- Half a turn reverses the turned slots. -/
theorem turnSlot_add_half (b : Bool) (hn : n ≤ m) (g : ℝ) (k : Fin m) :
    turnSlot n (g + cond b 1 (-1) / 2) k =
      turnSlot n g (strandPerm (halfTwistWord m b n) k) := by
  have hv := strandPerm_halfTwistWord b hn k
  have e : 2 * π * (g + cond b 1 (-1) / 2) = 2 * π * g + cond b π (-π) := by
    cases b <;> simp <;> ring
  have hc : cos (2 * π * (g + cond b 1 (-1) / 2)) = -cos (2 * π * g) := by
    rw [e]
    cases b <;> simp [← sub_eq_add_neg]
  have hs : sin (2 * π * (g + cond b 1 (-1) / 2)) = -sin (2 * π * g) := by
    rw [e]
    cases b <;> simp [← sub_eq_add_neg]
  by_cases hk : k.val < n
  · rw [if_pos hk] at hv
    have hk' : (strandPerm (halfTwistWord m b n) k).val < n := by omega
    have hcast : ((strandPerm (halfTwistWord m b n) k).val : ℝ) = (n : ℝ) - 1 - k.val := by
      rw [hv, Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    apply Complex.ext
    · rw [turnSlot_re, turnSlot_re, if_pos hk, if_pos hk', hc, hcast]
      ring
    · rw [turnSlot_im, turnSlot_im, if_pos hk, if_pos hk', hs, hcast]
      ring
  · rw [if_neg hk] at hv
    simp [turnSlot, hk, hv]

/-- The point with the first coordinate of one point and the second of another. -/
def mixPoint (p q : ℂ) : ℂ := (p.re : ℂ) + (q.im : ℂ) * Complex.I

/-- The first coordinate of the mixed point. -/
@[simp]
theorem mixPoint_re (p q : ℂ) : (mixPoint p q).re = p.re := by simp [mixPoint]

/-- The second coordinate of the mixed point. -/
@[simp]
theorem mixPoint_im (p q : ℂ) : (mixPoint p q).im = q.im := by simp [mixPoint]

/-- A point mixed with itself. -/
@[simp]
theorem mixPoint_self (p : ℂ) : mixPoint p p = p := Complex.ext (by simp) (by simp)

/-- One configuration of distinct points in the place of two is joined to itself. -/
theorem sameOrderPattern_mix_self {ι : Type*} {p q : ι → ℂ} (h : p = q)
    (hp : Function.Injective p) :
    SameOrderPattern p (fun k => mixPoint (p k) (q k)) ∧
      SameOrderPattern (fun k => mixPoint (p k) (q k)) q := by
  subst h
  simpa using And.intro (sameOrderPattern_self hp) (sameOrderPattern_self hp)

/-- **One half twist.**  At the proportion `y` of a half twist its strands and the slots turned
by that part of half a turn have the patterns of the mixed configuration. -/
theorem halfTwistWord_pattern (b : Bool) (hn : n ≤ m) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    SameOrderPattern (fun k => strand (halfTwistWord m b n) k
        ((halfTwistWord m b n).length * y))
      (fun k => mixPoint (strand (halfTwistWord m b n) k ((halfTwistWord m b n).length * y))
        (turnSlot n (cond b 1 (-1) * y / 2) k)) ∧
    SameOrderPattern (fun k => mixPoint (strand (halfTwistWord m b n) k
        ((halfTwistWord m b n).length * y)) (turnSlot n (cond b 1 (-1) * y / 2) k))
      (fun k => turnSlot n (cond b 1 (-1) * y / 2) k) := by
  set u := halfTwistWord m b n with hu
  rcases h0.eq_or_lt with rfl | h0
  · refine sameOrderPattern_mix_self (funext fun k => ?_) (strand_injective _ _)
    rw [mul_zero, mul_zero, zero_div, strand_of_nonpos _ _ le_rfl,
      show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, turnSlot_int]
  rcases h1.eq_or_lt with rfl | h1
  · refine sameOrderPattern_mix_self (funext fun k => ?_) (strand_injective _ _)
    rw [mul_one, mul_one, strand_of_length_le _ _ le_rfl, ← zero_add (cond b 1 (-1) / 2 : ℝ),
      turnSlot_add_half b hn, show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, turnSlot_int]
  set ρ : Fin m → ℤ := fun k => if b then -(k.val : ℤ) else k.val with hρdef
  have hlay : StrictLayered u ρ := strictLayered_halfTwistWord hn fun k k' h _ => by
    cases b <;> simp [hρdef] <;> omega
  have hrange := fun k => strand_range (fun x hx => (of_mem_halfTwistWord hx).1)
    (u := u) k (u.length * y)
  have hsin : 0 < sin (π * y) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (mul_lt_of_lt_one_right pi_pos h1)
  have him : ∀ k : Fin m, (turnSlot n (cond b 1 (-1) * y / 2) k).im = if k.val < n then
      cond b (-1) 1 * ((k.val : ℝ) - ((n : ℝ) - 1) / 2) * sin (π * y) else 0 := fun k => by
    rw [turnSlot_im]
    cases b <;> split_ifs <;>
      simp [show 2 * π * (-y / 2) = -(π * y) by ring, show 2 * π * (y / 2) = π * y by ring]
    ring
  have wlog_lt : ∀ P : Fin m → Fin m → Prop, (∀ k k', P k k' → P k' k) →
      (∀ k k' : Fin m, k.val < k'.val → P k k') → ∀ k k', k ≠ k' → P k k' := fun P hs h k k' hne =>
    (lt_or_gt_of_ne (fun e => hne (Fin.ext e))).elim (h k k') fun hlt => hs _ _ (h k' k hlt)
  constructor
  · refine wlog_lt _ (fun k k' h => h.imp (fun h => by linarith) fun h => by linarith)
      fun k k' hlt => ?_
    simp only [mixPoint_re, mixPoint_im]
    by_cases hre : (strand u k (u.length * y)).re = (strand u k' (u.length * y)).re
    swap
    · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hre))
    right
    have hne : (strand u k (u.length * y)).im ≠ (strand u k' (u.length * y)).im := fun h =>
      absurd (strand_injective u _ (Complex.ext hre h)) (Fin.ne_of_val_ne hlt.ne)
    have hk' : k'.val < n := by
      by_contra hk'
      rw [(hrange k').1 (by omega), Complex.natCast_re] at hre
      by_cases hk : k.val < n
      · have := (hrange k).2 hk
        have : (n : ℝ) ≤ k'.val := by exact_mod_cast not_lt.1 hk'
        linarith
      · rw [(hrange k).1 (by omega), Complex.natCast_re] at hre
        exact hlt.ne (by exact_mod_cast hre)
    have hlt' : (k.val : ℝ) < k'.val := by exact_mod_cast hlt
    rw [him k, him k', if_pos (by omega), if_pos hk']
    cases b
    · have := hlay.im_le_of_re_eq (k := k') (k' := k) (by simp [hρdef]; omega) _ hre.symm
      refine mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne this hne)) ?_
      simp only [cond_false, one_mul]
      nlinarith
    · have := hlay.im_le_of_re_eq (k := k) (k' := k') (by simp [hρdef]; omega) _ hre
      refine mul_pos (sub_pos.2 (lt_of_le_of_ne this (Ne.symm hne))) ?_
      simp only [cond_true]
      nlinarith
  · refine wlog_lt _ (fun k k' h => h.imp (fun h => by linarith) fun h => by linarith)
      fun k k' hlt => ?_
    simp only [mixPoint_re, mixPoint_im]
    set g : ℝ := cond b 1 (-1) * y / 2
    by_cases hi : (turnSlot n g k).im = (turnSlot n g k').im
    swap
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 hi))
    left
    have hlt' : (k.val : ℝ) < k'.val := by exact_mod_cast hlt
    rw [him k, him k'] at hi
    by_cases hk' : k'.val < n
    · rw [if_pos (by omega), if_pos hk'] at hi
      have := mul_right_cancel₀ hsin.ne' hi
      cases b <;> simp at this <;> linarith
    have hk'R : (n : ℝ) ≤ k'.val := by exact_mod_cast not_lt.1 hk'
    rw [(hrange k').1 (by omega), Complex.natCast_re, turnSlot_re, turnSlot_re, if_neg hk']
    by_cases hk : k.val < n
    · rw [if_pos hk, if_neg hk'] at hi
      have hmid : (k.val : ℝ) - ((n : ℝ) - 1) / 2 = 0 := by
        rcases mul_eq_zero.1 hi with h | h
        · cases b <;> simp at h <;> linarith
        · exact absurd h hsin.ne'
      rw [if_pos hk, hmid, zero_mul, add_zero]
      have := (hrange k).2 hk
      have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [if_neg hk, (hrange k).1 (by omega), Complex.natCast_re]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Repeated half twists, at the proportional depth, have the patterns of the mixed
configuration with the turned slots. -/
theorem replicate_pattern (b : Bool) (hn : n ≤ m) (j : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ j) :
    SameOrderPattern (fun k => strand (List.replicate j (halfTwistWord m b n)).flatten k
        ((halfTwistWord m b n).length * x))
      (fun k => mixPoint (strand (List.replicate j (halfTwistWord m b n)).flatten k
        ((halfTwistWord m b n).length * x)) (turnSlot n (cond b 1 (-1) * x / 2) k)) ∧
    SameOrderPattern (fun k => mixPoint (strand (List.replicate j (halfTwistWord m b n)).flatten k
        ((halfTwistWord m b n).length * x)) (turnSlot n (cond b 1 (-1) * x / 2) k))
      (fun k => turnSlot n (cond b 1 (-1) * x / 2) k) := by
  induction j generalizing x with
  | zero =>
    obtain rfl : x = 0 := le_antisymm (by simpa using h1) h0
    refine sameOrderPattern_mix_self (funext fun k => ?_) (strand_injective _ _)
    rw [mul_zero, mul_zero, zero_div, strand_of_nonpos _ _ le_rfl,
      show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, turnSlot_int]
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons]
    set u := halfTwistWord m b n with hu
    set v := (List.replicate j u).flatten
    rcases le_or_gt x 1 with hx | hx
    · simp only [strand_append_of_le u v _ (mul_le_of_le_one_right (Nat.cast_nonneg _) hx)]
      exact halfTwistWord_pattern b hn h0 hx
    · have hs : ∀ k, strand (u ++ v) k (u.length * x) =
          strand v (strandPerm u k) (u.length * (x - 1)) := fun k => by
        rw [strand_append_of_ge u v k (le_mul_of_one_le_right (Nat.cast_nonneg _) hx.le)]
        ring_nf
      have ht : ∀ k, turnSlot n (cond b 1 (-1) * x / 2) k =
          turnSlot n (cond b 1 (-1) * (x - 1) / 2) (strandPerm u k) := fun k => by
        rw [hu, ← turnSlot_add_half b hn]
        ring_nf
      simp only [hs, ht]
      obtain ⟨h, h'⟩ := ih (x := x - 1) (by linarith) (by push_cast at h1; linarith)
      exact ⟨fun k k' hne => h _ _ ((strandPerm u).injective.ne hne),
        fun k k' hne => h' _ _ ((strandPerm u).injective.ne hne)⟩

/-- **Full twists and whole turns.**  At the proportion `c` of `N` full twists their strands and
the slots turned `N * c` times have the patterns of the mixed configuration. -/
theorem twistWord_pattern (hn : n ≤ m) (N : ℤ) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    SameOrderPattern (fun k => strand (twistWord n m N) k ((twistWord n m N).length * c))
      (fun k => mixPoint (strand (twistWord n m N) k ((twistWord n m N).length * c))
        (turnSlot n (N * c) k)) ∧
    SameOrderPattern (fun k => mixPoint (strand (twistWord n m N) k
        ((twistWord n m N).length * c)) (turnSlot n (N * c) k))
      (fun k => turnSlot n (N * c) k) := by
  set b := decide (0 < N) with hb
  set M : ℕ := 2 * N.natAbs with hM
  have hlen : ((twistWord n m N).length : ℝ) * c =
      (halfTwistWord m b n).length * (M * c) := by
    rw [twistWord, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hM]
    push_cast
    ring
  have hg : (N : ℝ) * c = cond b 1 (-1) * (M * c) / 2 := by
    by_cases hN : 0 < N
    · simp [hb, hM, hN, Nat.cast_natAbs, abs_of_pos hN]
      ring
    · simp [hb, hM, hN, Nat.cast_natAbs, abs_of_nonpos (not_lt.1 hN)]
      ring
  rw [hlen, hg]
  exact replicate_pattern b hn M (by positivity) (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)

end FloerLinks.GrigsbyNi.Twisting
