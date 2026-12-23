/-
Blocks close up to the braid of their letters.
-/
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Blocks

/-!
# The closure of some blocks

The strands that follow the letters of some blocks form a loop of configurations.  The knots along
these strands are closures of the braid of the letters.

## Main results

* `KnotContact.Thin.Blocks.isConfLoop`
* `KnotContact.Thin.Blocks.isClosure`
-/

open scoped ContDiff

namespace KnotContact.Thin.Blocks

open Braid Braid.ClosedBraid Set

variable {n : ℕ} {δ : ℝ}

/-! ### The strands in the picture plane -/

/-- Below the blocks the strands rest. -/
theorem place_of_length_le (β : Blocks n) (k : Fin n) {t : ℝ} (ht : β.length ≤ t) :
    β.place δ k t = (β.slot β.length k).val := by
  have h := Nat.le_floor ht
  rw [place, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none, slot,
    List.take_of_length_le h, slot, List.take_length]

/-- The strands begin in their slots. -/
theorem place_zero (hδ : 0 ≤ δ) (β : Blocks n) (k : Fin n) : β.place δ k 0 = k.val := by
  rw [place, Nat.floor_zero, Int.fract_zero]
  obtain _ | ⟨_ | a, β⟩ := β
  exacts [rfl, rfl, halfTurn_of_nonpos a k (by linarith)]

variable {β : Blocks n} {a : Fin (n - 1) × Bool} {k : Fin n} {t : ℝ}

private theorem place_none_cons_of_one_le (h : 1 ≤ t) :
    place δ (none :: β) k t = β.place δ k (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by ring⟩
  rw [add_sub_cancel_right, place, place, Int.fract_add_one, Nat.floor_add_one (by linarith)]
  rfl

private theorem place_some_cons_of_one_le (h : 1 ≤ t) :
    place δ (some a :: β) k t = β.place δ (BraidGroup.adjSwap n a.1 k) (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by ring⟩
  rw [add_sub_cancel_right, place, place, Int.fract_add_one, Nat.floor_add_one (by linarith)]
  rfl

/-- In a block without a letter the strands rest. -/
private theorem place_none_cons_of_le_one (hδ : 0 ≤ δ) (h : t ≤ 1) :
    place δ (none :: β) k t = k.val := by
  obtain h | rfl := h.lt_or_eq
  · rw [place, Nat.floor_eq_zero.2 h]
    rfl
  · rw [place_none_cons_of_one_le le_rfl, sub_self, place_zero hδ]

/-- In a block with a letter two strands turn about each other. -/
private theorem place_some_cons_of_le_one (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (h₀ : 0 ≤ t) (h : t ≤ 1) :
    place δ (some a :: β) k t = halfTurn a k (3 * t - δ) := by
  obtain h | rfl := h.lt_or_eq
  · rw [place, Nat.floor_eq_zero.2 h, Int.fract_eq_self.2 ⟨h₀, h⟩]
    rfl
  · rw [place_some_cons_of_one_le le_rfl, sub_self, place_zero (by linarith [hδ.1]),
      halfTurn_of_one_le a k (by linarith [hδ.2])]

/-- The strands are smooth: they rest where two blocks meet. -/
private theorem exists_contDiff_place (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) :
    ∃ P : Fin n → ℝ → ℂ, ∀ k, ContDiff ℝ ∞ (P k) ∧ (∀ t ≤ 0, P k t = k.val) ∧
      ∀ t, 0 ≤ t → P k t = β.place δ k t := by
  have hδ₀ : 0 ≤ δ := by linarith [hδ.1]
  induction β with
  | nil =>
    refine ⟨fun k _ => k.val, fun k => ⟨contDiff_const, fun _ _ => rfl, fun t ht => ?_⟩⟩
    rw [place_of_length_le _ _ (by simpa using ht)]
    rfl
  | cons o β ih =>
    obtain ⟨P, hP⟩ := ih
    cases o with
    | none =>
      refine ⟨fun k t => P k (t - 1), fun k => ⟨(hP k).1.comp (contDiff_id.sub contDiff_const),
        fun t ht => (hP k).2.1 _ (by linarith), fun t ht => ?_⟩⟩
      obtain h | h := le_total t 1
      · rw [place_none_cons_of_le_one hδ₀ h]
        exact (hP k).2.1 _ (by linarith)
      · rw [place_none_cons_of_one_le h]
        exact (hP k).2.2 _ (by linarith)
    | some a =>
      refine ⟨fun k t => halfTurn a k (3 * t - δ) + (P (BraidGroup.adjSwap n a.1 k) (t - 1) -
        (BraidGroup.adjSwap n a.1 k).val), fun k => ⟨((contDiff_halfTurn a k).comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
            (((hP _).1.comp (contDiff_id.sub contDiff_const)).sub contDiff_const),
        fun t ht => ?_, fun t ht => ?_⟩⟩
      · beta_reduce
        rw [(hP _).2.1 _ (by linarith), halfTurn_of_nonpos a k (by linarith), sub_self, add_zero]
      · beta_reduce
        obtain h | h := le_total t 1
        · rw [place_some_cons_of_le_one hδ ht h, (hP _).2.1 _ (by linarith), sub_self, add_zero]
        · rw [place_some_cons_of_one_le h, (hP _).2.2 _ (by linarith),
            halfTurn_of_one_le a k (by linarith [hδ.2]), add_sub_cancel]

/-- At each depth the strands are at different places. -/
private theorem place_injective (β : Blocks n) (t : ℝ) :
    Function.Injective fun k => β.place δ k t := by
  intro k l h
  simp only [place] at h
  split at h
  · exact (β.slot ⌊t⌋₊).injective (Fin.ext (by exact_mod_cast h))
  · exact (β.slot ⌊t⌋₊).injective (halfTurn_injective _ _ h)

/-- The strands stay near the slots. -/
theorem place_re_mem (β : Blocks n) (k : Fin n) (t : ℝ) :
    0 ≤ (β.place δ k t).re ∧ (β.place δ k t).re ≤ n - 1 ∧ |(β.place δ k t).im| ≤ 1 / 2 := by
  rw [place]
  split
  · refine ⟨by simp, ?_, by simp⟩
    have : ((β.slot ⌊t⌋₊ k).val : ℝ) + 1 ≤ n := by exact_mod_cast (β.slot ⌊t⌋₊ k).isLt
    rw [Complex.natCast_re]
    linarith
  · exact ⟨(halfTurn_re_mem _ _ _).1, (halfTurn_re_mem _ _ _).2, halfTurn_abs_im_le _ _ _⟩

/-! ### The strands around the axis -/

/-- After a full turn a strand is where another one began. -/
theorem turn_add_two_pi (β : Blocks n) (k : Fin n) (θ : ℝ) :
    β.turn δ k (θ + 2 * Real.pi) = β.turn δ (β.slot β.length k) θ := by
  rw [turn, turn, add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one, Int.floor_add_one,
    zpow_add_one, Equiv.Perm.mul_apply]

/-- In the first turn the strands follow the blocks. -/
theorem turn_of_mem_Icc (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) : β.turn δ k θ = β.place δ k (β.length * (θ / Real.pi)) := by
  have h₁ (l : Fin n) (s : ℝ) (h₀ : 0 ≤ s) (h : s < 2 * Real.pi) :
      β.turn δ l s = β.place δ l (β.length * (s / Real.pi)) := by
    have h₁ : s / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2 h⟩
    rw [turn, Int.floor_eq_zero_iff.2 h₁, Int.fract_eq_self.2 h₁, zpow_zero]
    congr 1
    field_simp
  obtain h | h := hθ.2.lt_or_eq
  · exact h₁ k θ hθ.1 h
  · have h₂ := turn_add_two_pi (δ := δ) β k 0
    rw [zero_add, h₁ _ _ le_rfl Real.two_pi_pos, zero_div, mul_zero,
      place_zero (by linarith [hδ.1])] at h₂
    rw [h, h₂, place_of_length_le]
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero]
    linarith [(Nat.cast_nonneg β.length : (0 : ℝ) ≤ β.length)]

private theorem contDiff_turn (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (k : Fin n) :
    (ContDiff ℝ ∞ fun θ => (β.turn δ k θ).re) ∧ ContDiff ℝ ∞ fun θ => (β.turn δ k θ).im := by
  obtain ⟨P, hP⟩ := exists_contDiff_place hδ β
  have hl : (0 : ℝ) ≤ β.length := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have key (f : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ fun θ => f (β.turn δ k θ) := by
    have h := contDiff_monodromyExtend (π := β.slot β.length)
      (g := fun a θ => f (P a (β.length * (θ / Real.pi))))
      (fun a => f.contDiff.comp ((hP a).1.comp (by fun_prop))) (fun a => f (a.val : ℂ))
      (fun a θ hθ => ?_) (fun a θ hθ => ?_) k
    · refine (funext fun θ => ?_ : (fun θ => f (β.turn δ k θ)) = _) ▸ h
      rw [monodromyExtend, (hP _).2.2, turn, turns, Int.fract]
      · congr 2
        field_simp
      · have h := Int.floor_le (θ / (2 * Real.pi))
        rw [le_div_iff₀ Real.two_pi_pos] at h
        exact mul_nonneg hl (div_nonneg (sub_nonneg.2 h) hpi.le)
    · rw [(hP a).2.1 _ (mul_nonpos_of_nonneg_of_nonpos hl
        (div_nonpos_of_nonpos_of_nonneg hθ hpi.le))]
    · have h : 1 ≤ θ / Real.pi := (one_le_div hpi).2 (by linarith)
      rw [(hP a).2.2 _ (by positivity), place_of_length_le _ _ (le_mul_of_one_le_right hl h)]
  exact ⟨key Complex.reCLM, key Complex.imCLM⟩

/-! ### Turning the picture plane -/

section

variable {A : Type*} {π : Equiv.Perm A} {x y : A → ℝ → ℝ} {m : ℝ}

/-- The strip at one time of the next theorem. -/
private theorem isConfLoop_of_strip (hx : ∀ a, ContDiff ℝ ∞ (x a)) (hy : ∀ a, ContDiff ℝ ∞ (y a))
    (h₀ : ∀ a θ, 0 ≤ x a θ ∧ x a θ ≤ m - 1 ∧ |y a θ| ≤ 1 / 2)
    (hi : ∀ θ a b, x a θ = x b θ → y a θ = y b θ → a = b)
    (hsx : ∀ a θ, x a (θ + 2 * Real.pi) = x (π a) θ)
    (hsy : ∀ a θ, y a (θ + 2 * Real.pi) = y (π a) θ) {q C S : ℝ} (hq : q ∈ Icc 0 1) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (hCS : S ^ 2 + C ^ 2 = 1) :
    IsConfLoop π (fun a θ => m ^ 2 - q * x a θ ^ 2 + (C * y a θ - S * x a θ))
      fun a θ => -(C * x a θ + S * y a θ) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a θ => ?_, fun θ a b h₁ h₂ => ?_,
    fun a θ => by rw [hsx, hsy], fun a θ => by rw [hsx, hsy]⟩
  · have := hx a
    have := hy a
    fun_prop
  · have := hx a
    have := hy a
    fun_prop
  · obtain ⟨h₁, h₂, h₃⟩ := h₀ a θ
    have h₄ := neg_le_of_abs_le h₃
    have hC1 : C ≤ 1 := by nlinarith
    have hS1 : S ≤ 1 := by nlinarith
    have h₅ : q * x a θ ^ 2 ≤ x a θ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hq.2
    have h₆ : S * x a θ ≤ x a θ := mul_le_of_le_one_left h₁ hS1
    have h₇ : -(1 / 2) ≤ C * y a θ := by nlinarith
    nlinarith
  · obtain ⟨d, hd⟩ : ∃ d, d = C * (y a θ - y b θ) - S * (x a θ - x b θ) := ⟨_, rfl⟩
    have e₁ : x a θ - x b θ = -S * d := by
      linear_combination S * hd - C * h₂ - (x a θ - x b θ) * hCS
    have e₂ : y a θ - y b θ = C * d := by
      linear_combination -C * hd - S * h₂ - (y a θ - y b θ) * hCS
    have e₃ : d * (1 + q * S * (x a θ + x b θ)) = 0 := by
      linear_combination h₁ + hd + q * (x a θ + x b θ) * e₁
    have h₃ : 0 ≤ q * S * (x a θ + x b θ) :=
      mul_nonneg (mul_nonneg hq.1 hS) (add_nonneg (h₀ a θ).1 (h₀ b θ).1)
    obtain rfl := (mul_eq_zero.1 e₃).resolve_right (by positivity)
    exact hi θ a b (by linarith) (by linarith)

/-- Points of a strip in the right half plane, bent away and seen from the side: the strip may be
turned by a quarter turn and made flat. -/
private theorem confHomotopic_of_strip (hx : ∀ a, ContDiff ℝ ∞ (x a)) (hy : ∀ a, ContDiff ℝ ∞ (y a))
    (h₀ : ∀ a θ, 0 ≤ x a θ ∧ x a θ ≤ m - 1 ∧ |y a θ| ≤ 1 / 2)
    (hi : ∀ θ a b, x a θ = x b θ → y a θ = y b θ → a = b)
    (hsx : ∀ a θ, x a (θ + 2 * Real.pi) = x (π a) θ)
    (hsy : ∀ a θ, y a (θ + 2 * Real.pi) = y (π a) θ) :
    ConfHomotopic π (fun a θ => m ^ 2 - x a θ ^ 2 + y a θ) (fun a θ => -x a θ)
      (fun a θ => m ^ 2 - x a θ) fun a θ => -y a θ := by
  refine ⟨fun u a θ => m ^ 2 - (1 - u) * x a θ ^ 2 +
      (Real.cos (Real.pi / 2 * u) * y a θ - Real.sin (Real.pi / 2 * u) * x a θ),
    fun u a θ => -(Real.cos (Real.pi / 2 * u) * x a θ + Real.sin (Real.pi / 2 * u) * y a θ),
    fun a => ?_, fun a => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · have := hx a
    have := hy a
    fun_prop
  · have := hx a
    have := hy a
    fun_prop
  · have h₁ : 0 ≤ Real.pi / 2 * u := mul_nonneg Real.pi_div_two_pos.le hu.1
    have h₂ : Real.pi / 2 * u ≤ Real.pi / 2 := mul_le_of_le_one_right Real.pi_div_two_pos.le hu.2
    exact isConfLoop_of_strip hx hy h₀ hi hsx hsy ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h₂⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi h₁ (by linarith)) (Real.sin_sq_add_cos_sq _)
  all_goals
    funext a θ
    simp
  ring

end

/-! ### The letters -/

/-- Strands that follow some blocks read their letters. -/
private theorem readsOn_of_place (hδ : δ ∈ Icc (1 / 2) (3 / 2)) {A : Type*} {r z : A → ℝ → ℝ}
    (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ (β : Blocks n) (e : A ≃ Fin n) {α γ : ℝ}, α + d * β.length < γ →
      (∀ θ ∈ Icc α γ, ∀ a, r a θ = c - (β.place δ (e a) ((θ - α) / d)).re ∧
        z a θ = -(β.place δ (e a) ((θ - α) / d)).im) → ReadsOn r z β.reduceOption e α γ
  | [], e, α, γ, h, hr => by
    have h₁ (θ) (hθ : θ ∈ Icc α γ) (a) : place δ [] (e a) ((θ - α) / d) = (e a).val :=
      place_of_length_le _ _ (by simpa using div_nonneg (sub_nonneg.2 hθ.1) hd.le)
    refine readsOn_of_strand c one_pos [] e (by simpa using h) (by simpa using h.le)
      (fun θ hθ a => ?_) fun θ hθ a => ?_
    · rw [(hr θ hθ a).1, h₁ θ hθ, strand_nil]
    · rw [(hr θ hθ a).2, h₁ θ hθ, strand_nil]
  | o :: β, e, α, γ, h, hr => by
    have hδ₀ : 0 ≤ δ := by linarith [hδ.1]
    have h₁ : 0 ≤ d * β.length := mul_nonneg hd.le (Nat.cast_nonneg _)
    rw [List.length_cons, Nat.cast_succ, mul_add, mul_one] at h
    have h₂ {θ : ℝ} (hθ : θ ∈ Icc (α + d) γ) : 1 ≤ (θ - α) / d ∧
        (θ - (α + d)) / d = (θ - α) / d - 1 ∧ θ ∈ Icc α γ := by
      refine ⟨(one_le_div hd).2 (by linarith [hθ.1]), ?_, by linarith [hθ.1], hθ.2⟩
      field_simp
      ring
    have h₃ {θ : ℝ} (hθ : θ ∈ Icc α (α + d)) : 0 ≤ (θ - α) / d ∧ (θ - α) / d ≤ 1 ∧ θ ∈ Icc α γ :=
      ⟨div_nonneg (sub_nonneg.2 hθ.1) hd.le, (div_le_one hd).2 (by linarith [hθ.2]), hθ.1,
        by linarith [hθ.2]⟩
    cases o with
    | none =>
      have ih := readsOn_of_place hδ (r := r) (z := z) c hd β e (α := α + d) (γ := γ) (by linarith)
        fun θ hθ a => ?_
      · refine ih.extend_left (by linarith) fun θ hθ a b hab => ?_
        obtain ⟨-, h₄, h₅⟩ := h₃ hθ
        rw [(hr θ h₅ a).1, (hr θ h₅ b).1, place_none_cons_of_le_one hδ₀ h₄,
          place_none_cons_of_le_one hδ₀ h₄, Complex.natCast_re, Complex.natCast_re]
        exact sub_lt_sub_left (Nat.cast_lt.2 hab) c
      · obtain ⟨h₄, h₅, h₆⟩ := h₂ hθ
        rw [h₅, ← place_none_cons_of_one_le h₄]
        exact hr θ h₆ a
    | some l =>
      have ih := readsOn_of_place hδ (r := r) (z := z) c hd β (e.trans (slotSwap l.1)) (α := α + d)
        (γ := γ) (by linarith) fun θ hθ a => ?_
      · have h₄ {θ : ℝ} (hθ : θ ∈ Icc α (α + d)) (a : A) :
            r a θ = c - (strand [l] (e a) ((θ - (α + d * (δ / 3))) / (d / 3))).re ∧
              z a θ = -(strand [l] (e a) ((θ - (α + d * (δ / 3))) / (d / 3))).im := by
          obtain ⟨h₅, h₆, h₇⟩ := h₃ hθ
          have h₈ := hr θ h₇ a
          rw [place_some_cons_of_le_one hδ h₅ h₆] at h₈
          have h₉ : (θ - (α + d * (δ / 3))) / (d / 3) = 3 * ((θ - α) / d) - δ := by
            field_simp
            ring
          rw [h₉]
          obtain h | h := le_total (3 * ((θ - α) / d) - δ) 1
          · rwa [strand_cons_of_le _ _ _ h]
          · rwa [strand_cons_of_one_le _ _ _ h, strand_nil, ← halfTurn_of_one_le l _ h]
        have h₅ : d * (δ / 3) + d / 3 < d := by nlinarith [hδ.2]
        have h₆ : 0 < d * (δ / 3) := mul_pos hd (by linarith [hδ.1])
        refine ReadsOn.append (w := [l]) (ReadsOn.extend_left (α := α + d * (δ / 3)) (by linarith)
          (fun θ hθ a b hab => ?_) (readsOn_of_strand c (δ := d / 3) (by positivity) [l] e
            (by linarith) (by simp; linarith)
              (fun θ hθ a => (h₄ ⟨by linarith [hθ.1], hθ.2⟩ a).1)
                fun θ hθ a => (h₄ ⟨by linarith [hθ.1], hθ.2⟩ a).2)) ih
        have h₇ : (θ - (α + d * (δ / 3))) / (d / 3) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) (by positivity)
        have h₈ : θ ∈ Icc α (α + d) := ⟨hθ.1, by linarith [hθ.2]⟩
        rw [(h₄ h₈ a).1, (h₄ h₈ b).1, strand_of_nonpos _ _ h₇, strand_of_nonpos _ _ h₇,
          Complex.natCast_re, Complex.natCast_re]
        exact sub_lt_sub_left (Nat.cast_lt.2 hab) c
      · obtain ⟨h₄, h₅, h₆⟩ := h₂ hθ
        have h₇ := hr θ h₆ a
        rw [place_some_cons_of_one_le h₄, ← h₅] at h₇
        exact h₇

/-! ### The closure -/

/-- The strands may be moved to the half plane of the closed braid. -/
private theorem confHomotopic (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) :
    ConfHomotopic (β.slot β.length) (β.radius δ) (β.height δ)
      (fun k θ => n ^ 2 - (β.turn δ k θ).re) fun k θ => -(β.turn δ k θ).im :=
  confHomotopic_of_strip (fun k => (contDiff_turn hδ β k).1) (fun k => (contDiff_turn hδ β k).2)
    (fun k θ => place_re_mem β _ _)
    (fun θ k l h₁ h₂ => (β.slot β.length ^ ⌊θ / (2 * Real.pi)⌋).injective
      (place_injective β _ (Complex.ext h₁ h₂)))
    (fun k θ => by rw [turn_add_two_pi]) fun k θ => by rw [turn_add_two_pi]

/-- The strands of some blocks form a loop of configurations. -/
theorem isConfLoop (β : Blocks n) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) :
    IsConfLoop (β.slot β.length) (β.radius δ) (β.height δ) :=
  (confHomotopic hδ β).symm.isConfLoop_right

/-- The strands may be moved to strands that read the letters. -/
theorem exists_readsOn (β : Blocks n) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) :
    ∃ r z : Fin n → ℝ → ℝ, ConfHomotopic (β.slot β.length) (β.radius δ) (β.height δ) r z ∧
      ReadsOn r z β.reduceOption (Equiv.refl _) 0 (2 * Real.pi) := by
  refine ⟨_, _, confHomotopic hδ β, ?_⟩
  obtain h | h := (Nat.cast_nonneg β.length : (0 : ℝ) ≤ β.length).eq_or_lt
  · refine readsOn_of_place hδ (n ^ 2) one_pos β _ (by simp [← h, Real.pi_pos]) fun θ hθ k => ?_
    rw [turn_of_mem_Icc hδ _ _ hθ, place_of_length_le _ _ (by simp [← h]),
      place_of_length_le _ _ (by simpa [← h] using hθ.1)]
    exact ⟨rfl, rfl⟩
  · refine readsOn_of_place hδ (n ^ 2) (div_pos Real.pi_pos h) β _ ?_ fun θ hθ k => ?_
    · rw [div_mul_cancel₀ _ h.ne']
      linarith [Real.pi_pos]
    · rw [turn_of_mem_Icc hδ _ _ hθ, sub_zero, div_div_eq_mul_div, mul_comm θ, mul_div_assoc]
      exact ⟨rfl, rfl⟩

/-- **Blocks close up to the braid of their letters.** -/
theorem isClosure (β : Blocks n) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (hβ : ∀ i j, (β.slot β.length).SameCycle i j) {K : SpaceKnot}
    (hK : ∃ i, ∀ t, K 0 t = cyl (β.radius δ i (n * t), β.height δ i (n * t)) (n * t)) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk β.reduceOption)) K := by
  obtain ⟨i, hi⟩ := hK
  obtain ⟨r, z, h, hw⟩ := β.exists_readsOn hδ
  refine isClosure_of_confHomotopic_readsOn h hw (fun _ => i)
    (fun l => ⟨0, hβ _ l, fun _ _ => Subsingleton.elim _ _⟩) K fun c t => ?_
  obtain rfl := Subsingleton.elim c 0
  rw [minimalPeriod_eq_of_forall_sameCycle hβ]
  exact hi t

end KnotContact.Thin.Blocks
