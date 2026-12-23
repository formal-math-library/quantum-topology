/-
Actions on the line of the groups of spheres with three exceptional fibres.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CoherentSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.FareyCorners
import Canon.Lemmas.FurtherProofs.GraphManifold.LineOrder

/-!
# Three rotations with product one

Let three homeomorphisms of the line that commute with the translation by one be conjugate to
translations and have product one.  If the sum of their translation numbers is positive, then the
integral parts of some multiple of these numbers have sum at most minus two.  So the slopes of a
sphere with three exceptional fibres whose group acts on the line fit together.

Otherwise the numbers lie above a corner, which is given by neighbours in a Farey sequence.  This is
impossible even for elements of a group with a left order: there the points of each orbit of one of
them are moved by the others in the same way as by a translation, and two of them would have to
commute.

## Main results

* `GraphManifold.false_of_pow_mul_le`: left orders.
* `GraphManifold.hasUnitBound_univ_of_conj`: homeomorphisms of the line.
-/

open CircleDeg1Lift

namespace FurtherProofs.GraphManifold

/-- A map of the integers is a shift if two of its iterates are bounded by numbers that belong to
neighbours in a Farey sequence. -/
theorem eq_add_of_iterate {κ : ℤ → ℤ} {m m' x x' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : x' * m = x * m' + 1) (h1 : ∀ i, i + ((m + m') * x : ℕ) < κ^[m] i)
    (h2 : ∀ i, κ^[m'] i < i + ((m + m') * x' : ℕ)) (j : ℤ) : κ j = j + (x + x' : ℕ) := by
  have h' : (x' * m : ℤ) = x * m' + 1 := by exact_mod_cast h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (x + x' : ℕ) := ⟨_, rfl⟩
  have ha : m * k = ((m + m') * x : ℕ) + 1 := by
    rw [hk]
    push_cast
    linear_combination h'
  have hb : m' * k = ((m + m') * x' : ℕ) - 1 := by
    rw [hk]
    push_cast
    linear_combination -h'
  have h3 : ∀ (n : ℕ) i, i + n * (m * k) ≤ κ^[m * n] i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [mul_add_one, Function.iterate_add_apply]
      have := h1 i
      refine le_trans ?_ (ih _)
      push_cast
      linarith
  have h4 : ∀ (n : ℕ) i, κ^[m' * n] i ≤ i + n * (m' * k) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [mul_add_one, Function.iterate_add_apply]
      have := h2 i
      refine (ih _).trans ?_
      push_cast
      linarith
  have h5 : ∀ i, κ^[m] i = i + m * k := fun i => by
    refine le_antisymm ?_ (by linarith [h1 i])
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
    have h6 := h3 n (κ^[m] i)
    rw [← Function.iterate_add_apply, ← mul_add_one, ← Nat.succ_eq_add_one, ← hn, mul_comm m] at h6
    have h7 : (m' : ℤ) = n + 1 := by exact_mod_cast hn
    linear_combination h6 + h4 m i + m * k * h7
  have h6 : ∀ i, κ^[m'] i = i + m' * k := fun i => by
    refine le_antisymm (by linarith [h2 i]) ?_
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h6 := h4 n (κ^[m'] i)
    rw [← Function.iterate_add_apply, ← mul_add_one, ← Nat.succ_eq_add_one, ← hn, mul_comm m'] at h6
    have h7 : (m : ℤ) = n + 1 := by exact_mod_cast hn
    linear_combination h6 + h3 m' i - m' * k * h7
  have h7 : ∀ (n : ℕ) i, κ^[m * n] i = i + n * (m * k) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [mul_add_one, Function.iterate_add_apply, h5, ih]
      push_cast
      ring
  have h8 : ∀ (n : ℕ) i, κ^[m' * n] i = i + n * (m' * k) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [mul_add_one, Function.iterate_add_apply, h6, ih]
      push_cast
      ring
  have h9 := h7 x' (j - x * (m' * k))
  rw [mul_comm m, h, mul_comm x, Function.iterate_succ_apply', h8, sub_add_cancel] at h9
  rw [h9, ← hk]
  linear_combination k * h'

/-- The denominators of neighbours in a Farey sequence between zero and one. -/
theorem two_le_denominators {m m' x x' : ℕ} (hx : 0 < x) (hx' : x' < m')
    (h : x' * m = x * m' + 1) : 2 ≤ m ∧ 2 ≤ m' ∧ (3 ≤ m ∨ 3 ≤ m') := by
  have h1 : 2 ≤ m := by
    by_contra!
    interval_cases m <;> nlinarith
  have h2 : m' ≠ 1 := by
    rintro rfl
    obtain rfl := Nat.lt_one_iff.1 hx'
    omega
  refine ⟨h1, by omega, ?_⟩
  by_contra!
  obtain ⟨rfl, rfl⟩ : m = 2 ∧ m' = 2 := by omega
  omega

section LeftOrder

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] {A C : G} {m m' x x' : ℕ}

/-- The orbit of a point under an element that moves all points up. -/
theorem strictMono_zpow_mul (hC : ∀ y, y < C * y) (y : G) : StrictMono fun i : ℤ => C ^ i * y :=
  strictMono_int_of_lt_succ fun i => by
    rw [zpow_add_one, mul_assoc]
    exact mul_lt_mul_right (hC y) _

/-- The elements at a corner are not powers of each other. -/
theorem zpow_ne_of_pow_mul_le (hC : ∀ y, y < C * y) (h1 : ∀ y, C ^ ((m + m') * x) * y ≤ A ^ m * y)
    (h2 : ∀ y, (C * A) ^ m' * y ≤ C ^ ((m + m') * x') * y) (hx : 0 < x) (hx' : x' < m')
    (h : x' * m = x * m' + 1) (j : ℤ) : C ^ j ≠ A := by
  rintro rfl
  have h3 := h1 1
  have h4 := h2 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, (strictMono_zpow_mul hC 1).le_iff_le] at h3
  rw [← zpow_one_add, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    (strictMono_zpow_mul hC 1).le_iff_le] at h4
  obtain ⟨h5, h6, h7⟩ := two_le_denominators hx hx' h
  have h8 : (x' * m : ℤ) = x * m' + 1 := by exact_mod_cast h
  push_cast at h3 h4
  have h9 : (m * m' : ℤ) ≤ m + m' := by
    linear_combination (m' : ℤ) * h3 + (m : ℤ) * h4 + (m + m' : ℤ) * h8
  zify at h5 h6 h7
  rcases h7 with h7 | h7 <;> nlinarith

/-- At a corner each point is moved by less than a power of `C`, but by more if `C` follows. -/
theorem lt_pow_mul_and_pow_mul_lt (hC : ∀ y, y < C * y)
    (hcof : ∀ a b : G, ∃ l : ℕ, b < C ^ l * a)
    (h1 : ∀ y, C ^ ((m + m') * x) * y ≤ A ^ m * y)
    (h2 : ∀ y, (C * A) ^ m' * y ≤ C ^ ((m + m') * x') * y) (hx : 0 < x) (hx' : x' < m')
    (h : x' * m = x * m' + 1) (y : G) :
    A * y < C ^ (x + x') * y ∧ C ^ (x + x') * y < C * (A * y) := by
  have hu := strictMono_zpow_mul hC y
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have hκ : ∀ i : ℤ, ∃ l : ℤ, A * (C ^ i * y) < C ^ l * y ∧ C ^ l * y < C * (A * (C ^ i * y)) :=
    fun i => by
    obtain ⟨a, ha⟩ := hcof y (A * (C ^ i * y))
    obtain ⟨b, hb⟩ := hcof (A * (C ^ i * y)) y
    obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd (P := fun l : ℤ => A * (C ^ i * y) ≤ C ^ l * y)
      ⟨-b, fun z hz => hu.le_iff_le.1 (le_trans (by
        rw [zpow_neg, zpow_natCast, inv_mul_le_iff_le_mul]
        exact hb.le) hz)⟩ ⟨a, by simpa using ha.le⟩
    refine ⟨l, hl.lt_of_ne fun h0 => zpow_ne_of_pow_mul_le hC h1 h2 hx hx' h (l - i) ?_, ?_⟩
    · rw [← mul_assoc, mul_right_cancel_iff] at h0
      rw [zpow_sub, ← h0, mul_inv_cancel_right]
    · have h3 := lt_of_not_ge fun h0 => (sub_one_lt l).not_ge (hmin _ h0)
      have h4 := mul_lt_mul_right h3 C
      rwa [← mul_assoc, ← zpow_one_add, add_sub_cancel] at h4
  choose κ hκ1 hκ2 using hκ
  have h3 : ∀ n : ℕ, 0 < n → ∀ i, A ^ n * (C ^ i * y) < C ^ κ^[n] i * y ∧
      C ^ κ^[n] i * y < (C * A) ^ n * (C ^ i * y) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => simpa [mul_assoc] using fun i => ⟨hκ1 i, hκ2 i⟩
    | succ n hn ih =>
      intro i
      rw [Function.iterate_succ_apply', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
      exact ⟨(mul_lt_mul_right (ih i).1 _).trans (hκ1 _), (hκ2 _).trans
        (mul_lt_mul_right (mul_lt_mul_right (ih i).2 _) _)⟩
  have h4 := eq_add_of_iterate hm (Nat.zero_lt_of_lt hx') h (κ := κ) (fun i => ?_) (fun i => ?_) 0
  · have h5 := hκ1 0
    have h6 := hκ2 0
    rw [h4, zero_add, zpow_natCast, zpow_zero, one_mul] at h5 h6
    exact ⟨h5, h6⟩
  · have h5 := (h1 _).trans_lt (h3 m hm i).1
    rwa [← mul_assoc, ← zpow_natCast, ← zpow_add, hu.lt_iff_lt, add_comm] at h5
  · have h5 := (h3 m' (Nat.zero_lt_of_lt hx') i).2.trans_le (h2 _)
    rwa [← mul_assoc, ← zpow_natCast, ← zpow_add, hu.lt_iff_lt, add_comm _ i] at h5

/-- Powers of an element that moves each point by less than another one. -/
theorem pow_mul_le_pow_mul {a b : G} (h : ∀ y, a * y < b * y) (n : ℕ) (y : G) :
    a ^ n * y ≤ b ^ n * y ∧ (0 < n → a ^ n * y < b ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := (mul_le_mul_right ih.1 a).trans_lt (h _)
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ'] at h1
    exact ⟨h1.le, fun _ => h1⟩

/-- **No elements of a group with a left order are at a corner.** -/
theorem false_of_pow_mul_le (hC : ∀ y, y < C * y) (hcof : ∀ a b : G, ∃ l : ℕ, b < C ^ l * a)
    (h1 : ∀ y, C ^ ((m + m') * x) * y ≤ A ^ m * y)
    (h2 : ∀ y, (C * A) ^ m' * y ≤ C ^ ((m + m') * x') * y) (hx : 0 < x) (hx' : x' < m')
    (h : x' * m = x * m' + 1) : False := by
  have hk := lt_pow_mul_and_pow_mul_lt hC hcof h1 h2 hx hx' h
  obtain ⟨h3, h4, h5⟩ := two_le_denominators hx hx' h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' h4
  obtain ⟨k, hk'⟩ : ∃ k, x + x' = k + 1 := ⟨x + x' - 1, by omega⟩
  rw [hk'] at hk
  have h6 : ∀ y, C ^ (2 * k + 1) * y ≤ A * (A * y) ∧
      (3 ≤ n + 2 → C ^ (2 * k + 1) * y < A * (A * y)) := fun y => by
    have h7 := h1 y
    have h8 := pow_mul_le_pow_mul (fun y => (hk y).1) n (A * (A * y))
    have h9 : (n + 2 + (n' + 2)) * x = (k + 1) * n + (2 * k + 1) := by
      zify at h hk' ⊢
      linear_combination (n + 2 : ℤ) * hk' - h
    rw [h9, pow_add C, pow_mul, pow_add A, sq, mul_assoc, mul_assoc, mul_assoc] at h7
    exact ⟨le_of_mul_le_mul_left' (h7.trans h8.1), fun h =>
      lt_of_mul_lt_mul_left' (h7.trans_lt (h8.2 (by omega)))⟩
  have h7 : ∀ y, A * (C * (A * y)) ≤ C ^ (2 * k + 2) * y ∧
      (3 ≤ n' + 2 → A * (C * (A * y)) < C ^ (2 * k + 2) * y) := fun y => by
    have h7 := h2 y
    have h8 := pow_mul_le_pow_mul (a := C ^ (k + 1)) (b := C * A) (fun y => by
      rw [mul_assoc]
      exact (hk y).2) n' (C * (A * (C * (A * y))))
    have h9 : (n + 2 + (n' + 2)) * x' = (k + 1) * n' + (2 * k + 2 + 1) := by
      zify at h hk' ⊢
      linear_combination (n' + 2 : ℤ) * hk' + h
    rw [h9, pow_add C ((k + 1) * n'), pow_mul, pow_succ' C (2 * k + 2), pow_add, sq] at h7
    simp only [mul_assoc] at h7
    exact ⟨le_of_mul_le_mul_left' (le_of_mul_le_mul_left' (h8.1.trans h7)), fun h =>
      lt_of_mul_lt_mul_left' (lt_of_mul_lt_mul_left' ((h8.2 (by omega)).trans_le h7))⟩
  have h8 : ∀ y, C * (C ^ (2 * k + 1) * y) = C ^ (2 * k + 2) * y := fun y => by
    rw [← mul_assoc, ← pow_succ']
  have h9 : ∀ y, C ^ (2 * k + 1) * (C * y) = C ^ (2 * k + 2) * y := fun y => by
    rw [← mul_assoc, ← pow_succ]
  have h10 : ∀ y, A * (C * (A * y)) < C * (A * (A * y)) ∧ A * (C * (A * y)) < A * (A * (C * y)) :=
    fun y => by
    rcases h5 with h5 | h5
    · exact ⟨(h7 y).1.trans_lt (h8 y ▸ mul_lt_mul_right ((h6 y).2 h5) C),
        (h7 y).1.trans_lt (h9 y ▸ (h6 (C * y)).2 h5)⟩
    · exact ⟨((h7 y).2 h5).trans_le (h8 y ▸ mul_le_mul_right (h6 y).1 C),
        ((h7 y).2 h5).trans_le (h9 y ▸ (h6 (C * y)).1)⟩
  exact lt_asymm (h10 1).1 (lt_of_mul_lt_mul_left' (h10 (A * 1)).2)

end LeftOrder

/-- No homeomorphisms of the line are at a corner, as they have a left order. -/
theorem false_of_pow_apply_le {A C : CircleDeg1Liftˣ} {m m' x x' : ℕ}
    (hN : C ^ (m + m') = translate (.ofAdd 1)) (h1 : ∀ z, x + z ≤ (A ^ m : CircleDeg1Liftˣ) z)
    (h2 : ∀ z, ((C * A) ^ m' : CircleDeg1Liftˣ) z ≤ x' + z) (hx : 0 < x) (hx' : x' < m')
    (h : x' * m = x * m' + 1) : False := by
  have hpow : ∀ (n : ℕ) z, (C ^ ((m + m') * n) : CircleDeg1Liftˣ) z = n + z := fun n z => by
    rw [pow_mul, hN, ← map_pow, ← ofAdd_nsmul, translate_apply, nsmul_one]
  have hle : ∀ f g : CircleDeg1Liftˣ, (∀ z, f z ≤ g z) → denseValues f ≤ denseValues g :=
    fun f g h => Pi.toLex_monotone fun n => h _
  have hlt : ∀ f g : CircleDeg1Liftˣ, (∀ z, f z < g z) → denseValues f < denseValues g :=
    fun f g h => Pi.toLex_strictMono <| Pi.lt_def.2 ⟨fun n => (h _).le, 0, h _⟩
  refine @false_of_pow_mul_le CircleDeg1Liftˣ _ (.lift' denseValues denseValues_injective)
    ⟨fun f g g' h => ?_⟩ A C m m' x x' (fun y => hlt _ _ fun z => ?_) (fun a b => ?_)
    (fun y => hle _ _ fun z => ?_) (fun y => hle _ _ fun z => ?_) hx hx' h
  · rcases eq_or_lt_of_le (α := Lex (ℕ → ℝ)) h with h | h
    · exact (congrArg (fun g => denseValues (f * g)) (denseValues_injective h)).le
    · exact le_of_lt (α := Lex (ℕ → ℝ)) (denseValues_mul_lt f h)
  · change y z < C (y z)
    by_contra! hle
    have h3 := (C : CircleDeg1Lift).iterate_le_of_map_le_add_int (m := 0) (by simpa using hle)
      (m + m')
    rw [← coe_pow, ← Units.val_pow_eq_pow_val, hN, translate_apply] at h3
    simp at h3
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt (translationNumber b - translationNumber a + 2)
    refine ⟨(m + m') * n, hlt _ _ fun z => ?_⟩
    have h3 := map_lt_add_translationNumber_add_one b z
    have h4 := map_lt_add_translationNumber_add_one (a⁻¹ : CircleDeg1Liftˣ) (a z)
    rw [units_inv_apply_apply, translationNumber_units_inv] at h4
    exact lt_of_lt_of_eq (by linarith) (hpow n (a z)).symm
  · exact (hpow x (y z)).trans_le (h1 _)
  · exact (h2 _).trans_eq (hpow x' (y z)).symm

theorem conj_translate_pow_apply (g : CircleDeg1Liftˣ) (s : ℝ) (n : ℕ) (z : ℝ) :
    ((g * translate (.ofAdd s) * g⁻¹) ^ n : CircleDeg1Liftˣ) z = g (n * s + g⁻¹ z) := by
  rw [conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  rfl

/-- The case of numbers between zero and one. -/
theorem false_of_mul_mul_eq_translate {f₀ f₁ f₂ : CircleDeg1Liftˣ} {s₀ s₁ s₂ : ℝ}
    (h : f₀ * f₁ * f₂ = translate (.ofAdd 1))
    (h₀ : ∃ g : CircleDeg1Liftˣ, f₀ = g * translate (.ofAdd s₀) * g⁻¹)
    (h₁ : ∃ g : CircleDeg1Liftˣ, f₁ = g * translate (.ofAdd s₁) * g⁻¹)
    (h₂ : ∃ g : CircleDeg1Liftˣ, f₂ = g * translate (.ofAdd s₂) * g⁻¹)
    (hs : 0 ≤ s₂) (hs₀ : s₂ ≤ s₀) (hs₁ : s₂ ≤ s₁) (hlt : s₀ < 1) (hsum : s₀ + s₁ + s₂ ≠ 1)
    (hn : ∀ n : ℕ, 0 < n → (n : ℤ) - 1 ≤ ⌊n * s₀⌋ + ⌊n * s₁⌋ + ⌊n * s₂⌋) : False := by
  obtain ⟨g₀, hg₀⟩ := h₀
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₂, hg₂⟩ := h₂
  have hc : ∀ g : CircleDeg1Liftˣ, Commute (translate (.ofAdd 1)) g := fun g =>
    Units.ext <| CircleDeg1Lift.ext fun x => ((g : CircleDeg1Lift).map_one_add x).symm
  have h2 : f₂ * f₀ = g₁ * translate (.ofAdd (1 - s₁)) * g₁⁻¹ := by
    have h3 : f₁ * (f₂ * f₀) = translate (.ofAdd 1) := by
      rw [← mul_right_inj f₀, ← mul_assoc, ← mul_assoc, h, (hc f₀).eq]
    rw [eq_inv_mul_of_mul_eq h3, hg₁, sub_eq_neg_add, ofAdd_add, map_mul, ofAdd_neg, map_inv]
    simp only [mul_inv_rev, inv_inv, mul_assoc, (hc g₁⁻¹).eq]
  have hpos : 0 < s₂ := hs.lt_of_ne fun h0 => hsum (by
    have h3 := congrArg (fun f : CircleDeg1Liftˣ => translationNumber f) h2
    rw [← h0] at hg₂
    simp only [hg₂, hg₀, Units.val_mul, translationNumber_conj_eq, ofAdd_zero, map_one, mul_one,
      mul_inv_cancel, one_mul, translationNumber_translate] at h3
    linarith)
  obtain ⟨x, m, x', m', hx, hx', hxm, h3, h4, h5⟩ := exists_farey_corner hpos hs₀ hs₁ hlt hn
  have hN : (0 : ℝ) < m + m' := by
    have : (0 : ℝ) < m' := Nat.cast_pos.2 (Nat.zero_lt_of_lt hx')
    positivity
  refine false_of_pow_apply_le (A := f₀) (C := g₂ * translate (.ofAdd (1 / (m + m') : ℝ)) * g₂⁻¹)
    ?_ (fun z => ?_) (fun z => ?_) hx hx' hxm
  · refine Units.ext <| CircleDeg1Lift.ext fun z => ?_
    rw [conj_translate_pow_apply, Nat.cast_add, mul_one_div_cancel hN.ne', map_one_add,
      units_apply_inv_apply, translate_apply]
  · rw [hg₀, conj_translate_pow_apply, ← units_apply_inv_apply g₀ z, ← map_nat_add,
      units_apply_inv_apply]
    exact (g₀ : CircleDeg1Lift).monotone (by linarith)
  · have h6 : ((g₂ * translate (.ofAdd (1 / (m + m') : ℝ)) * g₂⁻¹ * f₀ : CircleDeg1Liftˣ) :
        CircleDeg1Lift) ≤ (f₂ * f₀ : CircleDeg1Liftˣ) := fun w => by
      rw [hg₂]
      refine (g₂ : CircleDeg1Lift).monotone (add_le_add_left ?_ _)
      exact (div_le_iff₀' hN).2 h5
    have h7 := CircleDeg1Lift.pow_mono h6 m' z
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h2, conj_translate_pow_apply] at h7
    refine h7.trans ?_
    rw [← units_apply_inv_apply g₁ z, ← map_nat_add, units_apply_inv_apply]
    exact (g₁ : CircleDeg1Lift).monotone (by linarith)

theorem add_add_eq_sum_univ {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) :
    ∀ j, g (j + 1) + g (j + 2) + g j = ∑ i, g i
  | 0 => by rw [Fin.sum_univ_three, add_comm, ← add_assoc]; rfl
  | 1 => by rw [Fin.sum_univ_three, add_assoc, add_comm]; rfl
  | 2 => by rw [Fin.sum_univ_three]; rfl

/-- **Three rotations with product one**: if their translation numbers have a positive sum, a
multiple of these is bounded strictly by integers with sum one. -/
theorem hasUnitBound_univ_of_conj {f : Fin 3 → CircleDeg1Liftˣ} {t : Fin 3 → ℝ}
    (hf : f 0 * f 1 * f 2 = 1)
    (ht : ∀ j, ∃ g : CircleDeg1Liftˣ, f j = g * translate (.ofAdd (t j)) * g⁻¹)
    (h0 : 0 < ∑ j, t j) : HasUnitBound Set.univ t := by
  by_contra hno
  rw [hasUnitBound_univ_iff] at hno
  push Not at hno
  have hf' : ∀ j, f (j + 1) * f (j + 2) * f j = 1
    | 0 => mul_eq_one_comm.1 ((mul_assoc _ _ _).symm.trans hf)
    | 1 => (mul_assoc _ _ _).trans (mul_eq_one_comm.1 hf)
    | 2 => hf
  have hc : ∀ (n : ℤ) (g : CircleDeg1Liftˣ), Commute (translate (.ofAdd (n : ℝ))) g := fun n g =>
    Units.ext <| CircleDeg1Lift.ext fun x => ((g : CircleDeg1Lift).map_int_add n x).symm
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 → ℤ, ∀ j, k j = -⌊t j⌋ := ⟨_, fun j => rfl⟩
  let e : Fin 3 → CircleDeg1Liftˣ := fun j => translate (.ofAdd (k j : ℝ)) * f j
  have he : ∀ j, ∃ g : CircleDeg1Liftˣ, e j = g * translate (.ofAdd (Int.fract (t j))) * g⁻¹ :=
    fun j => by
    obtain ⟨g, hg⟩ := ht j
    refine ⟨g, ?_⟩
    have h1 : Int.fract (t j) = k j + t j := by
      rw [hk, Int.cast_neg, neg_add_eq_sub]
      rfl
    rw [h1, ofAdd_add, map_mul, ← mul_assoc, ← (hc _ g).eq, mul_assoc, mul_assoc, ← mul_assoc g,
      ← hg]
  have hprod : ∀ j, e (j + 1) * e (j + 2) * e j = translate (.ofAdd ((∑ j, k j : ℤ) : ℝ)) :=
    fun j => by
    simp only [e]
    rw [(hc _ (f (j + 1))).symm.mul_mul_mul_comm, (hc _ (f (j + 1) * _)).symm.mul_mul_mul_comm, hf',
      mul_one, ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add, ← add_add_eq_sum_univ k j]
    push_cast
    rfl
  have ht' : ∑ j, t j = ∑ j, Int.fract (t j) - (∑ j, k j : ℤ) := by
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk, Int.cast_neg, sub_neg_eq_add, Int.fract_add_floor]
  have hsum : ∑ j, k j = 1 := by
    have h1 : ∑ j, k j ≤ 1 := by
      have h2 := hno 1 one_pos
      simp only [Nat.cast_one, one_mul] at h2
      simp only [hk, Finset.sum_neg_distrib]
      omega
    refine h1.antisymm (not_lt.1 fun h2 => ?_)
    have h3 : ∀ j z, z ≤ e j z := fun j z => by
      obtain ⟨g, hg⟩ := he j
      rw [hg]
      exact (units_apply_inv_apply g z).symm.trans_le ((g : CircleDeg1Lift).monotone
        (le_add_of_nonneg_left (Int.fract_nonneg _)))
    have h4 : ∀ j z, e j z ≤ (∑ j, k j : ℤ) + z := fun j z => by
      have h5 := congrArg (fun f : CircleDeg1Liftˣ => f z) (hprod j)
      rw [translate_apply] at h5
      exact ((h3 _ _).trans (h3 _ _)).trans_eq h5
    have h5 : ∀ j, Int.fract (t j) ≤ 0 := fun j => by
      obtain ⟨g, hg⟩ := he j
      have h6 : g (Int.fract (t j) + g⁻¹ 0) ≤ g (g⁻¹ 0) := by
        have h7 := h4 j 0
        rw [hg] at h7
        refine h7.trans ?_
        rw [units_apply_inv_apply, add_zero]
        exact_mod_cast Int.lt_add_one_iff.1 h2
      have h7 := (toOrderIso g).le_iff_le.1 h6
      linarith
    have h6 : (0 : ℝ) ≤ (∑ j, k j : ℤ) := by
      have := (h3 0 0).trans (h4 0 0)
      rwa [add_zero] at this
    have h7 : ∑ j, Int.fract (t j) ≤ 0 := Finset.sum_nonpos fun j _ => h5 j
    linarith
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => Int.fract (t j)
  refine false_of_mul_mul_eq_translate (f₀ := e (j + 1)) (f₁ := e (j + 2)) (f₂ := e j) ?_ (he _)
    (he _) (he _) (Int.fract_nonneg _) (hj _) (hj _) (Int.fract_lt_one _) ?_ fun n hn => ?_
  · rw [hprod, hsum, Int.cast_one]
  · rw [hsum, Int.cast_one] at ht'
    rw [add_add_eq_sum_univ fun j => Int.fract (t j)]
    linarith
  · rw [add_add_eq_sum_univ fun j => ⌊n * Int.fract (t j)⌋]
    have h1 : ∀ j, ⌊n * t j⌋ = ⌊n * Int.fract (t j)⌋ - n * k j := fun j => by
      rw [← Int.floor_sub_intCast, hk, Int.fract]
      push_cast
      ring_nf
    have h2 := hno n hn
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at h2
    linarith

end FurtherProofs.GraphManifold
