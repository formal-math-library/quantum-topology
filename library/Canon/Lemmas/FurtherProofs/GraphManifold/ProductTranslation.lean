/-
The translation number of a product.
-/
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# The translation number of a product

For monotone maps `f` and `g` of the line that commute with the translation by one, the translation
number of `f * g` is at most the supremum of the numbers `(a + b + 1) / n`, where the fractions
`a / n` and `b / n` are at most the translation numbers of `f` and `g`.

## Main results

* `CircleDeg1Lift.exists_le_translationNumber_mul`: the bound when `f * g` moves a point by `p` in
  `q` steps.
* `CircleDeg1Lift.exists_mul_translationNumber_mul_le`: the supremum is attained if the translation
  number of `f * g` is larger than the sum of those of `f` and `g`.
-/

open Filter Function Set Topology

noncomputable section

namespace CircleDeg1Lift

/-- A map that moves some point by `p` in `q` steps moves the points of a sequence with `q` members
in each unit interval by `p` places. -/
theorem exists_seq_le_map (h : CircleDeg1Lift) {q : ℕ} (hq : 0 < q) {p : ℤ} {t : ℝ}
    (ht : t + p ≤ (h ^ q) t) :
    ∃ x : ℤ → ℝ, Monotone x ∧ (∀ i, x (i + q) = x i + 1) ∧ ∀ i, x (i + p) ≤ h (x i) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hne : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.2 hq⟩
  set m : ℤ → ℕ → ℤ := fun i k => ⌈((i - k * p : ℤ) : ℝ) / q⌉ with hm
  have hmq : ∀ i k, m (i + q) k = m i k + 1 := fun i k => by
    simp only [hm]
    rw [← Int.ceil_add_one]
    congr 1
    push_cast
    field_simp
    ring
  set x : ℤ → ℝ := fun i => (Finset.range q).inf' hne fun k => (h ^ k) t + m i k with hx
  have hle : ∀ i, ∀ k < q, x i ≤ (h ^ k) t + m i k := fun i k hk =>
    Finset.inf'_le _ (Finset.mem_range.2 hk)
  have hex : ∀ i, ∃ k < q, x i = (h ^ k) t + m i k := fun i => by
    obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_inf' hne fun k => (h ^ k) t + (m i k : ℝ)
    exact ⟨k, Finset.mem_range.1 hk, e⟩
  refine ⟨x, fun i j hij => ?_, fun i => le_antisymm ?_ ?_, fun i => ?_⟩
  · obtain ⟨k, hk, e⟩ := hex j
    rw [e]
    refine (hle i k hk).trans ?_
    gcongr
    simp only [hm]
    gcongr
  · obtain ⟨k, hk, e⟩ := hex i
    rw [e]
    refine (hle _ k hk).trans_eq ?_
    rw [hmq]
    push_cast
    ring
  · obtain ⟨k, hk, e⟩ := hex (i + q)
    rw [e, hmq]
    push_cast
    linarith [hle i k hk]
  · obtain ⟨k, hk, e⟩ := hex i
    have h0 : m (i + p) (k + 1) = m i k := by
      simp only [hm]
      congr 2
      push_cast
      ring
    rw [e, map_add_int, ← mul_apply, ← pow_succ', ← h0]
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with h1 | h1
    · exact hle _ _ h1
    · rw [← Nat.succ_eq_add_one, h1]
      have h2 : m (i + p) 0 = m (i + p) q + p := by
        simp only [hm]
        rw [← Int.ceil_add_intCast]
        congr 1
        push_cast
        field_simp
        ring
      refine (hle _ 0 hq).trans ?_
      rw [h2, pow_zero, coe_one, id]
      push_cast
      linarith

/-- The members of a sequence that repeats itself after `q` places. -/
theorem seq_add_mul {A : Type*} [AddCommGroup A] {x : ℤ → A} {q : ℕ} {c : A}
    (hxq : ∀ i, x (i + q) = x i + c) (i m : ℤ) : x (i + m * q) = x i + m • c := by
  simpa using AddConstMapClass.map_add_zsmul (⟨x, hxq⟩ : AddConstMap ℤ A (q : ℤ) c) i m

/-- A sequence with `q` members in each unit interval has a last member up to each number. -/
theorem exists_forall_le_iff {x : ℤ → ℝ} (hx : Monotone x) {q : ℕ}
    (hxq : ∀ i, x (i + q) = x i + 1) : ∃ ι : ℝ → ℤ, ∀ i s, i ≤ ι s ↔ x i ≤ s := by
  have h : ∀ s, ∃ j, x j ≤ s ∧ ∀ i, x i ≤ s → i ≤ j := fun s => by
    have h0 : ∀ m : ℤ, x (0 + m * q) = x 0 + m := fun m => by simpa using seq_add_mul hxq 0 m
    refine Int.exists_greatest_of_bdd ⟨0 + (⌊s - x 0⌋ + 1) * q, fun i hi => ?_⟩
      ⟨0 + ⌊s - x 0⌋ * q, ?_⟩
    · refine le_of_not_gt fun h => ?_
      have h1 := hx h.le
      rw [h0] at h1
      push_cast at h1
      linarith [Int.lt_floor_add_one (s - x 0)]
    · rw [h0]
      linarith [Int.floor_le (s - x 0)]
  choose ι h1 h2 using h
  exact ⟨ι, fun i s => ⟨fun hi => (hx hi).trans (h1 s), h2 s i⟩⟩

/-- A map that moves the members of a sequence with `q` members in each unit interval by `a` places
has at least the translation number `a / q`. -/
theorem le_mul_translationNumber (f : CircleDeg1Lift) {x : ℤ → ℝ} {q : ℕ}
    (hxq : ∀ i, x (i + q) = x i + 1) {a : ℤ} (h : ∀ i, x (i + a) ≤ f (x i)) :
    a ≤ q * f.translationNumber := by
  have h1 : ∀ n : ℕ, x (n * a) ≤ (f ^ n) (x 0) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply]
      push_cast
      rw [add_mul, one_mul]
      exact (h _).trans (f.monotone ih)
  rw [← translationNumber_pow]
  have h2 : x (q * a) = x 0 + a := by simpa [mul_comm] using seq_add_mul hxq 0 a
  exact le_translationNumber_of_add_int_le (f ^ q) (h2.ge.trans (h1 q))

/-- **The translation number of a product.**  If `f * g` moves a point by at least `p` in `q` steps,
then `p / q` is at most `(a + b + 1) / n` for some fractions `a / n` and `b / n` that are at most
the translation numbers of `f` and `g`. -/
theorem exists_le_translationNumber_mul (f g : CircleDeg1Lift) {q : ℕ} (hq : 0 < q) {p : ℤ} {t : ℝ}
    (ht : t + p ≤ ((f * g) ^ q) t) :
    ∃ n : ℕ, 0 < n ∧ ∃ a b : ℤ, a ≤ n * f.translationNumber ∧ b ≤ n * g.translationNumber ∧
      p * n ≤ (a + b + 1) * q := by
  induction q using Nat.strong_induction_on generalizing g p t with
  | _ q ih =>
  obtain ⟨x, hx, hxq, hxp⟩ := exists_seq_le_map _ hq ht
  obtain ⟨ι, hι⟩ := exists_forall_le_iff hx hxq
  -- the place of `g (x i)` among the members of the sequence
  set φ : ℤ → ℤ := fun i => ι (g (x i)) with hφ
  have hφ1 : ∀ i, x (φ i) ≤ g (x i) := fun i => (hι _ _).1 le_rfl
  have hφ2 : ∀ i, g (x i) < x (φ i + 1) := fun i => lt_of_not_ge fun h =>
    (Int.lt_add_one_iff.2 le_rfl).not_ge ((hι _ _).2 h)
  have hιm : Monotone ι := fun s s' h => (hι _ _).2 (((hι _ _).1 le_rfl).trans h)
  have hφm : Monotone φ := hιm.comp (g.monotone.comp hx)
  have hι1 : ∀ s, ι (s + 1) = ι s + q := fun s => eq_of_forall_le_iff fun i => by
    have := hxq (i - q)
    rw [sub_add_cancel] at this
    rw [hι, this, add_le_add_iff_right, ← hι]
    omega
  have hφq : ∀ i, φ (i + q) = φ i + q := fun i => by
    simp only [hφ]
    rw [hxq, map_add_one, hι1]
  by_cases hinj : ∀ i, φ i < φ (i + 1)
  · -- `g` moves the members by a fixed number of places
    have h0 : ∀ i, ∀ k : ℕ, φ i + k ≤ φ (i + k) := fun i k => by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [← add_assoc, ← add_assoc]
        exact (add_le_add_left ih 1).trans (hinj _)
    have h1 : ∀ i, φ (i + 1) = φ i + 1 := fun i => by
      refine le_antisymm ?_ (hinj i)
      have := h0 (i + 1) (q - 1)
      rw [Nat.cast_sub hq, show i + 1 + ((q : ℤ) - (1 : ℕ)) = i + q by push_cast; ring, hφq] at this
      push_cast at this
      linarith
    have h1 : ∀ i, φ i = i + φ 0 := fun i => by
      induction i with
      | zero => simp
      | succ n ih => rw [h1, ih]; ring
      | pred n ih =>
        have := h1 (-n - 1)
        rw [sub_add_cancel, ih] at this
        linarith
    refine ⟨q, hq, p - φ 0 - 1, φ 0, le_mul_translationNumber f hxq fun i => ?_,
      le_mul_translationNumber g hxq fun i => ?_, ?_⟩
    · have h2 := hφ2 (i - φ 0 - 1)
      rw [h1 (i - φ 0 - 1), show i - φ 0 - 1 + φ 0 + 1 = i by ring] at h2
      have h3 := (hxp (i - φ 0 - 1)).trans (f.monotone h2.le)
      rwa [show i - φ 0 - 1 + p = i + (p - φ 0 - 1) by ring] at h3
    · rw [← h1]
      exact hφ1 i
    · exact le_of_eq (by ring)
  · -- `g` can be made larger without a change of its translation number, and `q` falls
    push Not at hinj
    obtain ⟨i₀, hi₀⟩ := hinj
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
    obtain ⟨κ, hκ⟩ : ∃ κ : ℤ → ℤ, ∀ i j, i ≤ κ j ↔ φ i ≤ j := by
      obtain ⟨κ, hκ⟩ := exists_forall_le_iff (x := fun i => (φ i : ℝ) / q) (q := q)
        (fun i j hij => div_le_div_of_nonneg_right (Int.cast_le.2 (hφm hij)) hq0.le)
        fun i => by
          rw [hφq]
          push_cast
          rw [add_div, div_self hq0.ne']
      exact ⟨fun j => κ (j / q), fun i j => by
        rw [hκ, div_le_div_iff_of_pos_right hq0, Int.cast_le]⟩
    have hκm : Monotone κ := fun j j' h => (hκ _ _).2 (((hκ _ _).1 le_rfl).trans h)
    have hκq : ∀ j, κ (j + q) = κ j + q := fun j => eq_of_forall_le_iff fun i => by
      have := hφq (i - q)
      rw [sub_add_cancel] at this
      rw [hκ, this, add_le_add_iff_right, ← hκ]
      omega
    set G : CircleDeg1Lift :=
      ⟨⟨fun s => g (x (κ (φ (ι s)))), g.monotone.comp (hx.comp (hκm.comp (hφm.comp hιm)))⟩,
        fun s => by simp only [hι1, hφq, hκq, hxq, map_add_one]⟩ with hG
    have hGτ : G.translationNumber ≤ g.translationNumber := by
      have h1 : ∀ (n : ℕ) s, ι ((G ^ n) s) ≤ φ^[n] (ι s) := fun n s => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply, iterate_succ_apply']
          exact ((hκ _ _).1 le_rfl).trans (hφm ih)
      have h2 : ∀ (n : ℕ) i, x (φ^[n] i) ≤ (g ^ n) (x i) := fun n i => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply, iterate_succ_apply']
          exact (hφ1 _).trans (g.monotone ih)
      have h3 : ∀ n : ℕ, (G ^ n) 0 ≤ (g ^ n) 0 + 1 := fun n => by
        have h4 : (G ^ n) 0 < x (φ^[n] (ι 0) + 1) := lt_of_not_ge fun h =>
          (h1 n 0).not_gt (Int.lt_iff_add_one_le.2 ((hι _ _).2 h))
        refine h4.le.trans ((hx (show _ ≤ φ^[n] (ι 0) + q by gcongr; exact_mod_cast hq)).trans ?_)
        rw [hxq]
        exact add_le_add_left ((h2 n _).trans ((g ^ n).monotone ((hι _ _).1 le_rfl))) 1
      refine le_of_tendsto_of_tendsto' G.tendsto_translation_number₀
        (by simpa using g.tendsto_translation_number₀.add (tendsto_const_div_atTop_nhds_zero_nat 1))
        fun n => ?_
      rw [← one_div, ← add_div]
      exact div_le_div_of_nonneg_right (h3 n) n.cast_nonneg
    obtain ⟨i, k, hk0, hkq, l, hl, hkl⟩ : ∃ (i : ℤ) (k : ℕ), 0 < k ∧ k < q ∧ ∃ l : ℤ,
        p * k ≤ l * q ∧ x i + l ≤ ((f * G) ^ k) (x i) := by
      set h : ℤ → ℤ := fun i => κ (φ i) + p with hh
      have h1 : ∀ i, i + p ≤ h i := fun i => by
        simp only [hh]
        gcongr
        exact (hκ _ _).2 le_rfl
      have h2 : ∀ (k : ℕ) i, i + k * p ≤ h^[k] i := fun k i => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [iterate_succ_apply']
          refine le_trans ?_ (h1 _)
          push_cast
          linarith
      have h3 : ∀ (k : ℕ) i, x (h^[k] i) ≤ ((f * G) ^ k) (x i) := fun k i => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply, iterate_succ_apply']
          refine ((hxp _).trans ?_).trans ((f * G).monotone ih)
          exact f.monotone (g.monotone (hx (hκm (hφm ((hι _ _).2 le_rfl)))))
      have h4 : ∀ i, h i % q ≠ (i₀ + p) % q := fun i e => by
        obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e)
        have h5 : κ (φ i) = i₀ + m * q := by
          simp only [hh] at hm
          linarith
        have h6 := (hκ _ _).1 h5.ge
        refine (Int.lt_add_one_iff.2 h5.le).not_ge ((hκ _ _).2 (le_trans ?_ h6))
        rw [add_right_comm, seq_add_mul hφq, seq_add_mul hφq]
        exact add_le_add_left hi₀ _
      obtain ⟨a, b, hab, hb, e⟩ : ∃ a b : ℕ, a < b ∧ b < q ∧ h^[b + 1] 0 % q = h^[a + 1] 0 % q := by
        have hq1 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
        have hq2 : (0 : ℤ) < q := by exact_mod_cast hq
        have h5 : ((Finset.Ico 0 (q : ℤ)).erase ((i₀ + p) % q)).card < (Finset.range q).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hq1,
            Int.emod_lt_of_pos _ hq2⟩)]
          simpa using hq
        obtain ⟨a, ha, b, hb, hab, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to h5
          (f := fun n => h^[n + 1] 0 % q) fun n _ => Finset.mem_erase.2
            ⟨by simpa only [iterate_succ_apply'] using h4 _,
              Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hq1, Int.emod_lt_of_pos _ hq2⟩⟩
        rcases hab.lt_or_gt with h6 | h6
        · exact ⟨a, b, h6, Finset.mem_range.1 hb, e.symm⟩
        · exact ⟨b, a, h6, Finset.mem_range.1 ha, e⟩
      obtain ⟨l, hl⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e)
      have h5 : h^[b + 1] 0 = h^[b - a] (h^[a + 1] 0) := by
        rw [← iterate_add_apply, show b - a + (a + 1) = b + 1 by omega]
      refine ⟨h^[a + 1] 0, b - a, by omega, by omega, l, ?_, ?_⟩
      · have := h2 (b - a) (h^[a + 1] 0)
        rw [← h5] at this
        linarith
      · refine le_trans (le_of_eq ?_) (h3 (b - a) (h^[a + 1] 0))
        rw [← h5, show h^[b + 1] 0 = h^[a + 1] 0 + l * q by linarith, seq_add_mul hxq]
        simp
    obtain ⟨n, hn, a, b, ha, hb, hab⟩ := ih k hkq G hk0 hkl
    refine ⟨n, hn, a, b, ha, hb.trans (by gcongr), ?_⟩
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    refine le_of_mul_le_mul_right ?_ hk0'
    nlinarith

/-- **The translation number of a product.**  If it is larger than the sum of the translation
numbers of the factors, then for some `n` it is at most `(a + b + 1) / n`, where `a` and `b` are the
integral parts of `n` times these numbers. -/
theorem exists_mul_translationNumber_mul_le (f g : CircleDeg1Lift)
    (h : f.translationNumber + g.translationNumber < (f * g).translationNumber) :
    ∃ n : ℕ, 0 < n ∧ n * (f * g).translationNumber ≤
      ⌊n * f.translationNumber⌋ + ⌊n * g.translationNumber⌋ + 1 := by
  set c := (f * g).translationNumber with hc
  set d := c - (f.translationNumber + g.translationNumber) with hd
  have hd0 : 0 < d := sub_pos.2 h
  set N := ⌈2 / d⌉₊ with hN
  -- a rational number below `c` and above the smaller fractions with small denominators
  obtain ⟨r₀, ⟨hr1, hr2⟩, hr3⟩ : ∃ r : ℝ, (c - d / 2 < r ∧
      ∀ n ∈ Finset.Icc 1 N, (⌈n * c⌉ - 1) / n < r) ∧ r < c := by
    refine Eventually.exists (f := 𝓝[<] c) (.and (.filter_mono nhdsWithin_le_nhds (.and
      (lt_mem_nhds (by linarith)) ((Finset.Icc 1 N).eventually_all.2 fun n hn =>
        lt_mem_nhds ?_))) self_mem_nhdsWithin)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Finset.mem_Icc.1 hn).1
    rw [div_lt_iff₀ hn0]
    linarith [Int.ceil_lt_add_one (n * c)]
  obtain ⟨r, hr, hrc⟩ := exists_rat_btwn hr3
  have hq0 : (0 : ℝ) < r.den := Nat.cast_pos.2 r.den_pos
  have hr' : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
  obtain ⟨n, hn, a, b, ha, hb, hab⟩ := exists_le_translationNumber_mul f g r.den_pos
    (lt_map_of_int_lt_translationNumber ((f * g) ^ r.den) (n := r.num) (by
      rw [translationNumber_pow, ← hr', mul_comm]
      exact mul_lt_mul_of_pos_left hrc hq0) 0).le
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hab' : (r : ℝ) * n ≤ a + b + 1 := by
    have : ((r.num * n : ℤ) : ℝ) ≤ ((a + b + 1) * r.den : ℤ) := Int.cast_le.2 hab
    push_cast at this
    rw [← hr', mul_right_comm] at this
    exact le_of_mul_le_mul_right this hq0
  have hnN : n ∈ Finset.Icc 1 N := by
    refine Finset.mem_Icc.2 ⟨hn, Nat.cast_le.1 (LE.le.trans ?_ (Nat.le_ceil (2 / d)))⟩
    rw [le_div_iff₀ hd0]
    nlinarith
  refine ⟨n, hn, ?_⟩
  have h1 := (hr2 n hnN).trans hr
  rw [div_lt_iff₀ hn0] at h1
  have h2 : ⌈n * c⌉ ≤ a + b + 1 := by
    have : ((⌈n * c⌉ - 1 : ℤ) : ℝ) < (a + b + 1 : ℤ) := by
      push_cast
      exact h1.trans_le hab'
    linarith [Int.cast_lt.1 this]
  have h3 : ((⌈n * c⌉ : ℤ) : ℝ) ≤ (⌊n * f.translationNumber⌋ + ⌊n * g.translationNumber⌋ + 1 : ℤ) :=
    Int.cast_le.2 (h2.trans (by gcongr <;> exact Int.le_floor.2 ‹_›))
  push_cast at h3
  exact (Int.le_ceil _).trans h3

end CircleDeg1Lift
