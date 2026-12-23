/-
Curls of lines of unit squares.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.DirectedLines
import Canon.Lemmas.FurtherProofs.GraphManifold.WordClasses
import Canon.Lemmas.FurtherProofs.GraphManifold.WordSlopes
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Curls

A line has a curl where five consecutive steps turn the same way.  Two lines with curls pass over
each other both ways.  A line that passes over steep straight lines with one sign either has a curl
or never turns back to the left; and if it has a curl, then so has its reflection.

## Main definitions

* `Words.HasCurl`: lines with curls.
* `Words.reflect`: the reflected line.

## Main results

* `Words.passes_of_hasCurl`: two lines with curls.
* `Words.IsLine.ne_one`: lines without curls.
* `Words.forall_ne_one_or`: families of lines without curls.
-/

open Filter

namespace FurtherProofs.GraphManifold.Words

variable {a b : ℤ → ZMod 4} {t : ZMod 4}

/-- Five consecutive steps of the line `a` differ by `t`. -/
def HasCurl (t : ZMod 4) (a : ℤ → ZMod 4) : Prop :=
  ∃ n, ∀ i, n ≤ i → i < n + 4 → a (i + 1) = a i + t

/-- A curl that does not go on for ever is contained in a longest one. -/
theorem HasCurl.exists_max {N : ℤ} (hN : 0 < N) (ha : Function.Periodic a N) (h : HasCurl t a)
    (h' : ¬ ∀ n, a (n + 1) = a n + t) : ∃ m n, m + 5 ≤ n ∧ a (m + 1) ≠ a m + t ∧
      a (n + 1) ≠ a n + t ∧ ∀ i, m < i → i < n → a (i + 1) = a i + t := by
  obtain ⟨k, hk⟩ := h
  push Not at h'
  obtain ⟨p, hp⟩ := h'
  have hp' : ∀ c : ℤ, a (p + c * N + 1) ≠ a (p + c * N) + t := fun c => by
    rwa [add_right_comm, apply_add_mul_period ha, apply_add_mul_period ha]
  have hc : |p - k| ≤ |p - k| * N := le_mul_of_one_le_right (abs_nonneg _) hN
  have h1 := neg_abs_le (p - k)
  have h2 := le_abs_self (p - k)
  obtain ⟨m, ⟨hm, hm'⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun i => i < k ∧ a (i + 1) ≠ a i + t) ⟨k, fun i hi => hi.1.le⟩
      ⟨p + (-|p - k| - 1) * N, by rw [sub_mul, neg_mul]; omega, hp' _⟩
  obtain ⟨n, ⟨hn, hn'⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun i => k + 4 ≤ i ∧ a (i + 1) ≠ a i + t) ⟨k, fun i hi => by omega⟩
      ⟨p + (|p - k| + 4) * N, by rw [add_mul]; omega, hp' _⟩
  refine ⟨m, n, by omega, hm', hn', fun i hi hi' => ?_⟩
  by_contra hne
  rcases lt_or_ge i k with h3 | h3
  · have := hmax i ⟨h3, hne⟩
    omega
  · rcases lt_or_ge i (k + 4) with h4 | h4
    · exact hne (hk i h3 h4)
    · have := hmin i ⟨h4, hne⟩
      omega

/-- The letters of a run of one turn. -/
theorem apply_of_run {m n : ℤ} (h : ∀ i, m < i → i < n → a (i + 1) = a i + t) {i : ℕ}
    (hi : m + 1 + i ≤ n) : a (m + 1 + i) = a (m + 1) + i * t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc, h _ (by omega) (by push_cast at hi; omega),
      ih (by push_cast at hi; omega), Nat.cast_succ]
    ring

/-- Two lines with runs of one turn of at least five letters: the first one comes out of its run and
leaves it again while the second one goes on. -/
theorem passes_of_runs (ht : t = 1 ∨ t = -1) (ha : IsReducedLine a) (hb : IsReducedLine b)
    {m n m' n' : ℤ} (hn : m + 5 ≤ n) (h1 : a (n + 1) ≠ a n + t)
    (h2 : ∀ i, m < i → i < n → a (i + 1) = a i + t) (hn' : m' + 5 ≤ n')
    (h1' : b (m' + 1) ≠ b m' + t) (h2' : ∀ i, m' < i → i < n' → b (i + 1) = b i + t) :
    Passes (if t = 1 then 1 else -1) a b := by
  obtain ⟨o, ho1, ho2, ho3, ho⟩ : ∃ o : ℕ, 0 < o ∧ n - m - (n' - m') < o ∧ o < n - m ∧
      (o : ZMod 4) * t = b (m' + 1) - a (m + 1) := by
    set c := max 0 (n - m - (n' - m')) with hc
    set r := ((b (m' + 1) - a (m + 1)) * t).val with hr
    have h3 := Int.emod_nonneg (r - c - 1) (show (4 : ℤ) ≠ 0 by decide)
    have h4 := Int.emod_lt_of_pos (r - c - 1) (show (0 : ℤ) < 4 by decide)
    have h5 : ((c + 1 + (r - c - 1) % 4).toNat : ℤ) = c + 1 + (r - c - 1) % 4 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(c + 1 + (r - c - 1) % 4).toNat, by omega, by omega, by omega, ?_⟩
    have h6 : (((r - c - 1) % 4 : ℤ) : ZMod 4) = r - c - 1 := by
      rw [show (4 : ℤ) = (4 : ℕ) from rfl, ZMod.intCast_mod]
      push_cast
      rfl
    have h7 := congrArg (Int.cast : ℤ → ZMod 4) h5
    rw [Int.cast_natCast, Int.cast_add, h6, Int.cast_add, Int.cast_one] at h7
    have h8 : t * t = 1 := by rcases ht with rfl | rfl <;> decide
    have h9 : (r : ZMod 4) = (b (m' + 1) - a (m + 1)) * t := ZMod.natCast_zmod_val _
    rw [h7]
    linear_combination t * h9 + (b (m' + 1) - a (m + 1)) * h8
  obtain ⟨T, hT⟩ := Int.le.dest (show m + o ≤ n by omega)
  have hrun : ∀ i : ℕ, i < T → a (m + o + 1 + i) = b (m' + 1 + i) := fun i hi => by
    have h3 := apply_of_run h2 (i := o + i) (by push_cast; omega)
    rw [apply_of_run h2' (by omega), show m + o + 1 + i = m + 1 + (o + i : ℕ) by push_cast; ring, h3]
    push_cast
    linear_combination ho
  refine Or.inl ⟨m + o, m', T, hrun, ?_, ?_⟩
  · have key : ∀ x y t : ZMod 4, t = 1 ∨ t = -1 → x + t ≠ y + t → x + t ≠ y + 2 →
        turn (x + 2) (x + t) (y + 2) = -(if t = 1 then 1 else -1) := by decide
    have h3 := h2 (m + o) (by omega) (by omega)
    have h4 := hrun 0 (by omega)
    rw [Nat.cast_zero, add_zero, add_zero, h3] at h4
    rw [h3]
    exact key _ _ _ ht (h4 ▸ h1') (h4 ▸ hb m')
  · have key : ∀ x z t : ZMod 4, t = 1 ∨ t = -1 → z ≠ x + t → z ≠ x + 2 →
        turn (x + 2) z (x + t) = if t = 1 then 1 else -1 := by decide
    have h3 := h2' (m' + T) (by omega) (by omega)
    have h4 := hrun (T - 1) (by omega)
    rw [show m + o + 1 + ((T - 1 : ℕ) : ℤ) = n by omega,
      show m' + 1 + ((T - 1 : ℕ) : ℤ) = m' + T by omega] at h4
    rw [h3, hT, ← h4]
    exact key _ _ _ ht h1 (ha n)

/-- Curls of a line read backwards. -/
theorem HasCurl.backwards (h : HasCurl t a) : HasCurl (-t) (backwards a) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨-n - 4, fun i hi hi' => ?_⟩
  have h1 := hn (-i - 1) (by omega) (by omega)
  rw [sub_add_cancel] at h1
  rw [Words.backwards, Words.backwards, neg_add', h1]
  ring

/-- Lines that turn round a corner, read backwards. -/
theorem IsTurning.backwards (h : IsTurning a) : IsTurning (backwards a) := by
  refine h.symm.imp (fun h n => ?_) fun h n => ?_ <;> have h1 := h (-n - 1) <;>
    rw [sub_add_cancel] at h1 <;> rw [Words.backwards, Words.backwards, neg_add', h1] <;> ring

/-- **Lines with curls** pass over each other both ways, if they do not turn round a corner for
ever. -/
theorem passes_of_hasCurl {d e : Fin 2 → ℤ} {t' : ZMod 4} (ha : IsLine d a) (hb : IsLine e b)
    (ha' : ¬ IsTurning a) (hb' : ¬ IsTurning b) (ht : t = 1 ∨ t = -1) (ht' : t' = 1 ∨ t' = -1)
    (h : HasCurl t a) (h' : HasCurl t' b) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : Passes σ a b := by
  have hnot : ∀ {a : ℤ → ZMod 4} {t : ZMod 4}, t = 1 ∨ t = -1 → ¬ IsTurning a →
      ¬ ∀ n, a (n + 1) = a n + t := fun ht ha h => ha <| by
    rcases ht with rfl | rfl
    · exact Or.inl h
    · exact Or.inr fun n => (h n).trans (sub_eq_add_neg _ _).symm
  obtain ⟨hr, N, hN, hper, -⟩ := ha
  obtain ⟨hr', N', hN', hper', -⟩ := hb
  have key : ∀ {b : ℤ → ZMod 4} {σ : ℤ}, σ = 1 ∨ σ = -1 → IsReducedLine b →
      Function.Periodic b N' → ¬ IsTurning b → HasCurl t b → Passes σ a b := by
    intro b σ hσ hr' hper' hb' h'
    obtain ⟨m, n, hmn, h1, h2, h3⟩ := h.exists_max hN hper (hnot ht ha')
    obtain ⟨m', n', hmn', h1', h2', h3'⟩ := h'.exists_max hN' hper' (hnot ht hb')
    have e1 := passes_of_runs ht hr hr' hmn h2 h3 hmn' h1' h3'
    have e2 := passes_of_runs ht hr' hr hmn' h2' h3' hmn h1 h3
    rw [passes_symm (by split_ifs <;> simp)] at e2
    split_ifs at e1 e2 <;> rcases hσ with rfl | rfl <;> simpa using by assumption
  by_cases htt : t' = t
  · exact key hσ hr' hper' hb' (htt ▸ h')
  · have h1 : ∀ t t' : ZMod 4, t = 1 ∨ t = -1 → t' = 1 ∨ t' = -1 → t' ≠ t → -t' = t := by decide
    replace h1 := h1 t t' ht ht' htt
    have h2 := key (σ := -σ) (by omega) hr'.backwards (fun n => ?_)
      (fun h => hb' (backwards_backwards b ▸ h.backwards)) (h1 ▸ h'.backwards)
    · rwa [passes_backwards, neg_neg] at h2
    · rw [Words.backwards, Words.backwards, neg_add', hper'.sub_eq]

/-- A line whose shifts do not go to the left, and that goes to the left itself, has a curl. -/
theorem exists_hasCurl (hr : IsReducedLine a) (hw : IsWide a)
    (h : ∀ l j, (l, j) ∈ shifts a → 0 ≤ l ∧ (l = 0 → |j| ≤ 1)) {m : ℤ} (hm : a m = 1) :
    ∃ t : ZMod 4, (t = 1 ∨ t = -1) ∧ HasCurl t a := by
  have ha := isWalk_line a
  have h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1 := fun j hj => (h _ _ hj).2 rfl
  obtain ⟨n, hmn, hn, hn'⟩ := hw.exists_next m
  obtain ⟨p, hpm, hp, hp'⟩ := hw.exists_prev m
  obtain ⟨h1, e, he, h2, h3⟩ := hr.run hmn hn'
  obtain ⟨h1', e', he', h2', h3'⟩ := hr.run hpm hp'
  have hn3 : a n = 3 := hn.resolve_left fun hn => by
    have h4 := (h _ _ ⟨m, n, hmn, Or.inl hm, Or.inl hn, rfl⟩).1
    rw [column_of_one hm, column_of_one hn, h1, (ha.of_one hm).1] at h4
    omega
  have hp3 : a p = 3 := hp.resolve_left fun hp => by
    have h4 := (h _ _ ⟨p, m, hpm, Or.inl hp, Or.inl hm, rfl⟩).1
    rw [column_of_one hm, column_of_one hp, h1', (ha.of_one hp).1] at h4
    omega
  obtain ⟨c1, y1⟩ := hr.exists_turn hmn hn' (Or.inl hm) (by rw [hn3, hm]; rfl) h0
  obtain ⟨c2, y2⟩ := hr.exists_turn hpm hp' (Or.inr hp3) (by rw [hm, hp3]; rfl) h0
  have h5 := (h _ _ ⟨p, n, by omega, hp, hn, rfl⟩).2 (by rw [c1, c2, sub_self])
  rw [(ha.of_one hm).2] at h3
  rw [(ha.of_three hp3).2] at h3'
  have s0 : stepY 0 = -1 := rfl
  have s2 : stepY 2 = 1 := rfl
  rw [abs_le] at h5
  have h6 : e' = e + 2 ∧ n = m + 2 ∧ m = p + 2 := by
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp only [s0, s2] at h3 h3' <;>
      first
      | (exfalso; omega)
      | exact ⟨rfl, by omega, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ := h6
  have h7 := h2 (p + 2 + 1) (by omega) (by omega)
  have h8 := h2' (p + 1) (by omega) (by omega)
  refine ⟨e + 3, by rcases he with rfl | rfl <;> decide, p, fun i hi hi' => ?_⟩
  obtain rfl | rfl | rfl | rfl : i = p ∨ i = p + 1 ∨ i = p + 2 ∨ i = p + 2 + 1 := by omega
  · rw [h8, hp3]; rcases he with rfl | rfl <;> rfl
  · rw [show p + 1 + 1 = p + 2 by ring, hm, h8]; rcases he with rfl | rfl <;> rfl
  · rw [h7, hm]; rcases he with rfl | rfl <;> rfl
  · rw [show p + 2 + 1 + 1 = p + 2 + 2 by ring, hn3, h7]; rcases he with rfl | rfl <;> rfl

/-- The shifts of a line that passes over steep lines with one sign only. -/
theorem IsWide.shifts_of_not_passes (hw : IsWide a) (hr : IsReducedLine a)
    (h₁ : ∀ᶠ n : ℤ in atTop, ¬ Passes 1 a (ray ![n, 1]))
    (h₂ : ∀ᶠ n : ℤ in atTop, ¬ Passes (-1) a (ray ![-n, 1])) {l j : ℤ} (h : (l, j) ∈ shifts a) :
    0 ≤ l ∧ (l = 0 → |j| ≤ 1) := by
  obtain ⟨n, hn, h1, h2⟩ := ((eventually_ge_atTop (|j| + 2)).and (h₁.and h₂)).exists
  rw [hw.passes_ray_iff hr isCoprime_one_right (Or.inl rfl)] at h1
  rw [hw.passes_ray_iff hr isCoprime_one_right (Or.inr rfl)] at h2
  push Not at h1 h2
  have h3 := h1 l j h
  have h4 := h2 l j h
  simp at h3 h4
  have h5 := neg_abs_le j
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra hl
    have h6 := abs_nonneg j
    have h7 := mul_le_mul_of_nonneg_left (show l ≤ -1 by omega) (show 0 ≤ n by omega)
    omega
  · rw [h0] at h3 h4
    rw [abs_le]
    constructor <;> linarith

/-- The line reflected in the diagonal from the upper left to the lower right. -/
def reflect (a : ℤ → ZMod 4) (n : ℤ) : ZMod 4 :=
  3 - a n

/-- Curls of the reflected line. -/
theorem HasCurl.reflect (h : HasCurl t a) : HasCurl (-t) (reflect a) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun i hi hi' => ?_⟩
  rw [Words.reflect, Words.reflect, hn i hi hi']
  ring

/-- The class of the reflected line. -/
theorem IsLine.reflect {d : Fin 2 → ℤ} (h : IsLine d a) : IsLine ![-d 1, -d 0] (reflect a) := by
  obtain ⟨hr, N, hN, hper, h0, h1⟩ := h
  have key : ∀ d : ZMod 4, stepX (3 - d) = -stepY d ∧ stepY (3 - d) = -stepX d := by decide
  refine ⟨fun n h => hr n ?_, N, hN, fun n => by rw [Words.reflect, hper, Words.reflect], ?_, ?_⟩
  · have key' : ∀ x y : ZMod 4, 3 - x = 3 - y + 2 → x = y + 2 := by decide
    exact key' _ _ h
  · rw [lineY]
    simp only [Words.reflect, key, primitive_neg]
    exact congrArg Neg.neg h1
  · rw [lineX]
    simp only [Words.reflect, key, primitive_neg]
    exact congrArg Neg.neg h0

/-- Lines that turn round a corner have class zero. -/
theorem IsLine.not_isTurning {d : Fin 2 → ℤ} (h : IsLine d a) (hd : d ≠ 0) : ¬ IsTurning a := by
  intro ht
  have h0 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra! h0
    exact hd (by ext i; fin_cases i <;> simp [h0])
  have h1 : 0 < d 0 * d 0 + d 1 * d 1 := by
    rcases h0 with h0 | h0 <;> have := mul_self_pos.2 h0
    · nlinarith [mul_self_nonneg (d 1)]
    · nlinarith [mul_self_nonneg (d 0)]
  refine ht.not_passes (Or.inl rfl) (h.passes_of_pos (isLine_ray (v := ![-d 1, d 0]) fun h2 => ?_)
    (Or.inl rfl) (by simpa using h1))
  have h3 := congrFun h2 0
  have h4 := congrFun h2 1
  simp at h3 h4
  rcases h0 with h0 | h0 <;> exact h0 ‹_›

/-- **A line without curls**: it goes to the right if its passages over steep lines and over its
reflection have one sign. -/
theorem IsLine.ne_one {d : Fin 2 → ℤ} (ha : IsLine d a) (hd : 0 < d 1)
    (h₁ : ∀ᶠ n : ℤ in atTop, ¬ (Passes 1 a (ray ![n, 1]) ∧ Passes (-1) a (ray ![n, 1])) ∧
      ¬ (Passes 1 a (ray ![-n, 1]) ∧ Passes (-1) a (ray ![-n, 1])))
    (h : ¬ (Passes 1 a (Words.reflect a) ∧ Passes (-1) a (Words.reflect a))) (n : ℤ) : a n ≠ 1 := by
  have hd0 : d ≠ 0 := fun e => hd.ne' (by rw [e]; rfl)
  have hw : IsWide a := ha.isWide_or.resolve_right <| by
    rintro ⟨v, hv, h1⟩
    obtain ⟨k, -, rfl⟩ := h1.exists_eq_smul ha
    simp [hv] at hd
  have hs : ∀ᶠ n : ℤ in atTop, ¬ Passes 1 a (ray ![n, 1]) ∧ ¬ Passes (-1) a (ray ![-n, 1]) := by
    filter_upwards [h₁, eventually_gt_atTop |d 0|] with n hn hn'
    have h2 := abs_lt.1 hn'
    have h3 : n ≤ n * d 1 := le_mul_of_one_le_right (by omega) hd
    refine ⟨fun h4 => hn.1 ⟨h4, ha.passes_of_pos (isLine_ray fun e => ?_) (Or.inr rfl) ?_⟩,
      fun h4 => hn.2 ⟨ha.passes_of_pos (isLine_ray fun e => ?_) (Or.inl rfl) ?_, h4⟩⟩
    · simpa using congrFun e 1
    · simp
      linarith
    · simpa using congrFun e 1
    · simp
      linarith
  intro hn
  obtain ⟨t, ht, hc⟩ := exists_hasCurl ha.1 hw (fun l j hlj =>
    hw.shifts_of_not_passes ha.1 (hs.mono fun _ => And.left) (hs.mono fun _ => And.right) hlj) hn
  have h1 := ha.not_isTurning hd0
  have h2 := ha.reflect.not_isTurning fun e => hd.ne' (by simpa using congrFun e 0)
  exact h ⟨passes_of_hasCurl ha ha.reflect h1 h2 ht (by rcases ht with rfl | rfl <;> simp) hc
      hc.reflect (Or.inl rfl),
    passes_of_hasCurl ha ha.reflect h1 h2 ht (by rcases ht with rfl | rfl <;> simp) hc
      hc.reflect (Or.inr rfl)⟩

/-- The class of a line read backwards. -/
theorem IsLine.backwards {d : Fin 2 → ℤ} (h : IsLine d a) : IsLine (-d) (backwards a) := by
  obtain ⟨hr, N, hN, hper, h0, h1⟩ := h
  have hw := (isWalk_line a).backwards
  refine ⟨hr.backwards, N, hN, fun n => by rw [Words.backwards, Words.backwards, neg_add',
    hper.sub_eq], ?_, ?_⟩
  · rw [lineY, primitive_eq (g := fun n => lineY a (1 - n) - lineY a 1) (by simp)
      fun n => by rw [hw.y_succ]; ring]
    have h2 := lineY_add_mul_period hper 1 (-1)
    rw [neg_one_mul, ← sub_eq_add_neg, h0] at h2
    simp [h2]
  · rw [lineX, primitive_eq (g := fun n => lineX a (1 - n) - lineX a 1) (by simp)
      fun n => by rw [hw.x_succ]; ring]
    have h2 := lineX_add_mul_period hper 1 (-1)
    rw [neg_one_mul, ← sub_eq_add_neg, h1] at h2
    simp [h2]

/-- **Families of lines without curls**: if the lines pass with one sign over steep lines and over
their reflections, then all of them go to the right, or all of them go to the left. -/
theorem forall_ne_one_or {S : Set (ℤ → ZMod 4)} {u : Fin 2 → ℤ} (hu : u 1 ≠ 0)
    (hS : ∀ a ∈ S, ¬ IsTurning a ∧ ∃ k : ℤ, IsLine (k • u) a) {ε : ℤˣ}
    (hself : IsOneWay ε S (reflect '' S)) (hray : ∀ᶠ n : ℤ in atTop,
      (∃ ε, IsOneWay ε S {ray ![n, 1]}) ∧ ∃ ε, IsOneWay ε S {ray ![-n, 1]}) :
    (∀ a ∈ S, ∀ n, a n ≠ 1) ∨ ∀ a ∈ S, ∀ n, a n ≠ 3 := by
  have hone : ∀ {ε : ℤˣ} {T : Set (ℤ → ZMod 4)}, IsOneWay ε S T → ∀ a ∈ S, ∀ b ∈ T,
      ¬ (Passes 1 a b ∧ Passes (-1) a b) := fun {ε T} h a ha b hb h' => by
    have h1 := h.1 a ha b hb 1 (by simpa using h'.1)
    have h2 := h.1 a ha b hb (-1) (by simpa using h'.2)
    exact absurd (h1.trans h2.symm) (by decide)
  have hray' : ∀ a ∈ S, ∀ᶠ n : ℤ in atTop,
      ¬ (Passes 1 a (ray ![n, 1]) ∧ Passes (-1) a (ray ![n, 1])) ∧
        ¬ (Passes 1 a (ray ![-n, 1]) ∧ Passes (-1) a (ray ![-n, 1])) := fun a ha =>
    hray.mono fun n h => ⟨hone h.1.choose_spec a ha _ rfl, hone h.2.choose_spec a ha _ rfl⟩
  have hne : ∀ n : ℤ, (![n, 1] : Fin 2 → ℤ) ≠ 0 := fun n e => by simpa using congrFun e 1
  obtain ⟨n, ⟨⟨ε₁, h1⟩, ε₂, h2⟩, hn⟩ := (hray.and (eventually_gt_atTop |u 0|)).exists
  have hn0 : 0 < n := (abs_nonneg _).trans_lt hn
  have hclass : ∀ a ∈ S, ∃ d : Fin 2 → ℤ, IsLine d a ∧ (0 < d 1 ∧ ε₁ = -1 ∨ d 1 < 0 ∧ ε₁ = 1) := by
    intro a ha
    obtain ⟨ht, k, hk⟩ := hS a ha
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hk
      obtain ⟨σ, hσ, h3⟩ := hk.exists_passes_ray ht (v := ![n, 1]) (w := ![-n, 1])
        isCoprime_one_right isCoprime_one_right (by simp; omega)
      have h4 : ∀ n : ℤ, Passes σ a (ray ![n, 1]) → Passes 1 a (ray ![n, 1]) ∧
          Passes (-1) a (ray ![n, 1]) := fun n h => by
        have h5 := hk.passes_iff_of_eq_zero (isLine_ray (hne n)) (by simp)
        rcases hσ with rfl | rfl
        · exact ⟨h, h5.1 h⟩
        · exact ⟨h5.2 h, h⟩
      rcases h3 with h3 | h3
      · exact hone h1 a ha _ rfl (h4 _ h3)
      · exact hone h2 a ha _ rfl (h4 _ h3)
    have h3 : |k * u 0| < n * |k * u 1| := by
      rw [abs_mul, abs_mul]
      have h4 := mul_lt_mul_of_pos_left hn (abs_pos.2 hk0)
      have h5 := mul_le_mul_of_nonneg_left (Int.one_le_abs hu) (mul_pos (abs_pos.2 hk0) hn0).le
      linarith
    have h4 := abs_lt.1 h3
    refine ⟨_, hk, ?_⟩
    rcases lt_or_gt_of_ne (mul_ne_zero hk0 hu) with h5 | h5
    · refine Or.inr ⟨h5, (h1.1 a ha _ rfl 1 ?_).symm⟩
      rw [abs_of_neg h5] at h4
      exact hk.passes_of_pos (isLine_ray (hne n)) (Or.inl rfl) (by simp; linarith)
    · refine Or.inl ⟨h5, (h1.1 a ha _ rfl (-1) ?_).symm⟩
      rw [abs_of_pos h5] at h4
      exact hk.passes_of_pos (isLine_ray (hne n)) (Or.inr rfl) (by simp; linarith)
  rcases Int.units_eq_one_or ε₁ with rfl | rfl
  · refine Or.inr fun a ha m hm => ?_
    obtain ⟨d, hd, h3⟩ := hclass a ha
    have h4 : d 1 < 0 := (h3.resolve_left fun h => absurd h.2 (by decide)).1
    refine hd.backwards.ne_one (by simpa using h4) ((hray' a ha).mono fun n h => ?_) ?_ (-m) ?_
    · simp only [passes_backwards_left, neg_neg]
      exact ⟨fun h' => h.1 h'.symm, fun h' => h.2 h'.symm⟩
    · have e : reflect (backwards a) = backwards (reflect a) := by
        ext1 i
        have key : ∀ x : ZMod 4, 3 - (x + 2) = 3 - x + 2 := by decide
        exact key _
      simp only [e, passes_backwards_left, passes_backwards,
        neg_neg]
      exact hone hself a ha _ ⟨a, ha, rfl⟩
    · rw [backwards, neg_neg, hm]
      rfl
  · refine Or.inl fun a ha => ?_
    obtain ⟨d, hd, h3⟩ := hclass a ha
    have h4 : 0 < d 1 := (h3.resolve_right fun h => absurd h.2 (by decide)).1
    exact hd.ne_one h4 (hray' a ha) (hone hself a ha _ ⟨a, ha, rfl⟩)

end FurtherProofs.GraphManifold.Words
