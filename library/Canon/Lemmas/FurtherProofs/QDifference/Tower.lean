import Canon.Lemmas.FurtherProofs.QDifference.Factor
import Canon.Lemmas.FurtherProofs.QDifference.Summation

/-!
# Towers of first-order equations

A linear recursion over the ring `germs θ` splits into equations of first order, after passing to a
root of `θ`: its solutions are built up by solving first-order equations one after the other.  So
they lie in a module of sequences each of which is, on every arithmetic progression, tame or
eventually zero.

## Main definition

* `FurtherProofs.QDifference.IsGood`: modules of sequences of this kind.

## Main results

* `FurtherProofs.QDifference.exists_reduced_recursion`
* `FurtherProofs.QDifference.IsGood.exists_extension`
* `FurtherProofs.QDifference.exists_isGood_mem`
-/

open Filter Topology Finset

namespace FurtherProofs.QDifference

variable {K : Type*} [NontriviallyNormedField K]

/-- Tameness over a larger group. -/
theorem IsTame.mono {θ : Kˣ} {Γ Γ' : Subgroup Kˣ} {u : ℕ → K} (hu : IsTame θ Γ u) (h : Γ ≤ Γ') :
    IsTame θ Γ' u := by
  obtain ⟨x, τ, hτ, E, ⟨l, hl, hE⟩, hE0, hu⟩ := hu
  exact ⟨x, τ, h hτ, E, ⟨l, fun μ hμ => ⟨(hl μ hμ).1, (hl μ hμ).2.imp fun g hg => ⟨h hg.1, hg.2⟩⟩,
    hE⟩, hE0, hu⟩

/-- The group of `N`-th powers. -/
abbrev powers (N : ℕ) (G : Subgroup Kˣ) : Subgroup Kˣ := G.map (powMonoidHom N : Kˣ →* Kˣ)

/-- A module of sequences over `germs θ` is good if it is closed under the shift, contains the
sequences that are eventually zero, and each of its members is tame or eventually zero on every
arithmetic progression. -/
structure IsGood (θ : Kˣ) (G : Subgroup Kˣ) (S : Submodule (germs θ) (ℕ → K)) : Prop where
  /-- The module is closed under the shift. -/
  shift_mem : ∀ w ∈ S, (fun n => w (n + 1)) ∈ S
  /-- The module contains the sequences that are eventually zero. -/
  mem_of_zero : ∀ w : ℕ → K, (∀ᶠ n in atTop, w n = 0) → w ∈ S
  /-- The members are tame or eventually zero on arithmetic progressions. -/
  tame : ∀ w ∈ S, ∀ N, 0 < N → ∀ r, (∀ᶠ m in atTop, w (r + N * m) = 0) ∨
    IsTame (θ ^ N ^ 2) (powers N G) fun m => w (r + N * m)

/-- An arithmetic progression tends to infinity. -/
theorem tendsto_progression {N : ℕ} (hN : 0 < N) (r : ℕ) :
    Tendsto (fun m => r + N * m) atTop atTop :=
  tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hN).trans (Nat.le_add_left _ _)) tendsto_id

/-- The sequences that are eventually zero form a good module. -/
theorem exists_isGood_bot (θ : Kˣ) (G : Subgroup Kˣ) :
    ∃ S : Submodule (germs θ) (ℕ → K), IsGood θ G S := by
  refine ⟨{ carrier := {w | ∀ᶠ n in atTop, w n = 0}
            add_mem' := fun {u v} hu hv => (hu.and hv).mono fun n h => by
              rw [Pi.add_apply, h.1, h.2, add_zero]
            zero_mem' := .of_forall fun _ => rfl
            smul_mem' := fun a w hw => hw.mono fun n h => by
              change (a : ℕ → K) n * w n = 0
              rw [h, mul_zero] }, ⟨fun w hw => (tendsto_add_atTop_nat 1).eventually hw,
    fun _ hw => hw, fun w hw N hN r => Or.inl ((tendsto_progression hN r).eventually hw)⟩⟩

/-- A good module is closed under all shifts. -/
theorem IsGood.shift_mem' {θ : Kˣ} {G : Subgroup Kˣ} {S : Submodule (germs θ) (ℕ → K)}
    (hS : IsGood θ G S) {w : ℕ → K} (hw : w ∈ S) (k : ℕ) : (fun n => w (n + k)) ∈ S := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    have := hS.shift_mem _ ih
    simpa only [add_assoc, add_comm 1] using this

/-- A product of successive members of a geometric sequence. -/
theorem prod_zpow_mul (θ β : Kˣ) (x c : ℤ) (N : ℕ) :
    ∏ j ∈ range N, (θ ^ (2 * x * (c + j)) * β) = θ ^ (x * (2 * N * c + N ^ 2 - N)) * β ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, mul_mul_mul_comm, ← zpow_add, ← pow_succ]
    congr 2
    push_cast
    ring

/-- The quotients of a sequence whose successive quotients lie in the ring `germs θ`. -/
theorem div_mem_germs {θ : Kˣ} {h : ℕ → K} (h0 : ∀ᶠ n in atTop, h n ≠ 0)
    (hh : (fun n => h (n + 1) / h n) ∈ germs θ) {k i : ℕ} (hki : k ≤ i) :
    (fun n => h (n + i) / h (n + k)) ∈ germs θ := by
  induction i, hki using Nat.le_induction with
  | base =>
    refine mem_germs_congr (one_mem _) ?_
    filter_upwards [(tendsto_add_atTop_nat k).eventually h0] with n hn
    rw [div_self hn, Pi.one_apply]
  | succ i hi ih =>
    refine mem_germs_congr (mul_mem (shift_mem_germs hh i) ih) ?_
    filter_upwards [(tendsto_add_atTop_nat i).eventually h0] with n hn
    simp only [Pi.mul_apply, ← add_assoc]
    rw [div_mul_div_cancel₀ hn]

/-- **Reduction of the order.**  A solution `h` without late zeros of a linear recursion of order
`d + 1` turns every other solution `f` into a solution of a recursion of order `d`. -/
theorem exists_reduced_recursion {θ : Kˣ} {d : ℕ} {a : ℕ → ℕ → K}
    (ha : ∀ i ∈ range (d + 2), a i ∈ germs θ) (had : ¬ ∀ᶠ n in atTop, a (d + 1) n = 0) {h : ℕ → K}
    (h0 : ∀ᶠ n in atTop, h n ≠ 0) (hh : (fun n => h (n + 1) / h n) ∈ germs θ)
    (hrec : ∀ᶠ n in atTop, ∑ i ∈ range (d + 2), a i n * h (n + i) = 0) {f : ℕ → K}
    (hf : ∀ᶠ n in atTop, ∑ i ∈ range (d + 2), a i n * f (n + i) = 0) :
    ∃ c : ℕ → ℕ → K, (∀ j ∈ range (d + 1), c j ∈ germs θ) ∧ (¬ ∀ᶠ n in atTop, c d n = 0) ∧
      ∀ᶠ n in atTop, ∑ j ∈ range (d + 1),
        c j n * (f (n + j + 1) - h (n + j + 1) / h (n + j) * f (n + j)) = 0 := by
  set c : ℕ → ℕ → K := fun j n => ∑ i ∈ range (d + 2),
    if j < i then a i n * (h (n + i) / h (n + (j + 1))) else 0 with hc
  refine ⟨c, fun j _ => ?_, fun hcd => had ?_, ?_⟩
  · have h1 : c j = ∑ i ∈ range (d + 2),
        if j < i then a i * fun n => h (n + i) / h (n + (j + 1)) else 0 := by
      ext n
      rw [Finset.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [h1]
    refine sum_mem fun i hi => ?_
    split_ifs with hij
    · exact mul_mem (ha i hi) (div_mem_germs h0 hh hij)
    · exact zero_mem _
  · filter_upwards [hcd, (tendsto_add_atTop_nat (d + 1)).eventually h0] with n h1 h2
    rw [hc] at h1
    simp only at h1
    rw [sum_eq_single (d + 1) (fun i hi hne => if_neg (by have := mem_range.1 hi; omega))
      (fun h => absurd (mem_range.2 (by omega)) h), if_pos (by omega), div_self h2, mul_one] at h1
    exact h1
  · have h1 : ∀ᶠ n in atTop, ∀ j ∈ range (d + 2), h (n + j) ≠ 0 :=
      (eventually_all_finset _).2 fun j _ => (tendsto_add_atTop_nat j).eventually h0
    filter_upwards [h1, hrec, hf] with n h1 h2 h3
    have h4 : ∀ j ∈ range (d + 1), c j n *
        (f (n + j + 1) - h (n + j + 1) / h (n + j) * f (n + j)) = ∑ i ∈ range (d + 2),
          if j < i then a i n * h (n + i) * (f (n + (j + 1)) / h (n + (j + 1)) -
            f (n + j) / h (n + j)) else 0 := by
      intro j hj
      rw [hc]
      simp only [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · have h5 := h1 j (by have := mem_range.1 hj; exact mem_range.2 (by omega))
        have h6 := h1 (j + 1) (by have := mem_range.1 hj; exact mem_range.2 (by omega))
        rw [add_assoc]
        field_simp
      · rw [zero_mul]
    rw [sum_congr rfl h4, sum_comm]
    have h5 : ∀ i ∈ range (d + 2), (∑ j ∈ range (d + 1), if j < i then a i n * h (n + i) *
        (f (n + (j + 1)) / h (n + (j + 1)) - f (n + j) / h (n + j)) else 0) =
          a i n * f (n + i) - f n / h n * (a i n * h (n + i)) := by
      intro i hi
      have h6 : (range (d + 1)).filter (· < i) = range i := by
        ext j
        have := mem_range.1 hi
        simp
        omega
      rw [← sum_filter, h6, ← mul_sum, sum_range_sub fun j => f (n + j) / h (n + j)]
      have h7 := h1 i hi
      have h8 := h1 0 (by simp)
      rw [add_zero] at h8 ⊢
      field_simp
    rw [sum_congr rfl h5, sum_sub_distrib, ← mul_sum, h2, h3, mul_zero, sub_zero]

variable [CompleteSpace K] [IsUltrametricDist K]

/-- A sequence that satisfies a first-order equation over a good module is tame or eventually zero
on every arithmetic progression. -/
theorem IsGood.tame_of_firstOrder {θ : Kˣ} (hθ : ‖(θ : K)‖ < 1) {G G' : Subgroup Kˣ}
    {S : Submodule (germs θ) (ℕ → K)} (hS : IsGood θ G S) (hG : G ≤ G') (hθG : θ ∈ G') {β : Kˣ}
    (hβ : β ∈ G') {x : ℤ} {b : ℕ → K} (hb : b ∈ germs θ)
    (hbx : Tendsto (fun n : ℕ => b n / ((θ ^ (2 * x * n) * β : Kˣ) : K)) atTop (𝓝 1)) {w : ℕ → K}
    (hw : (fun n => w (n + 1) - b n * w n) ∈ S) {N : ℕ} (hN : 0 < N) (r : ℕ) :
    (∀ᶠ m in atTop, w (r + N * m) = 0) ∨
      IsTame (θ ^ N ^ 2) (powers N G') fun m => w (r + N * m) := by
  have key : ∀ N, (fun n => w (n + N) - (∏ j ∈ range N, b (n + j)) * w n) ∈ S := by
    intro N
    induction N with
    | zero =>
      refine hS.mem_of_zero _ (.of_forall fun n => ?_)
      simp
    | succ N ih =>
      have h1 := S.add_mem (hS.shift_mem' hw N)
        (S.smul_mem (⟨fun n => b (n + N), shift_mem_germs hb N⟩ : germs θ) ih)
      refine cast (congrArg (· ∈ S) (funext fun n => ?_)) h1
      change w (n + N + 1) - b (n + N) * w (n + N) +
        b (n + N) * (w (n + N) - (∏ j ∈ range N, b (n + j)) * w n) = _
      rw [prod_range_succ, ← add_assoc]
      ring
  have h1 : (∀ᶠ m in atTop, w (r + N * m + N) -
      (∏ j ∈ range N, b (r + N * m + j)) * w (r + N * m) = 0) ∨
      IsTame (θ ^ N ^ 2) (powers N G') fun m => w (r + N * m + N) -
        (∏ j ∈ range N, b (r + N * m + j)) * w (r + N * m) :=
    (hS.tame _ (key N) N hN r).imp_right fun h => h.mono (Subgroup.map_mono hG)
  set τ : Kˣ := (θ ^ (x * (2 * r - 1)) * β) ^ N with hτ
  have hτG : τ ∈ powers N G' := ⟨_, mul_mem (zpow_mem hθG _) hβ, rfl⟩
  have hθN : θ ^ N ^ 2 ∈ powers N G' :=
    ⟨θ ^ N, pow_mem hθG N, by rw [powMonoidHom_apply, ← pow_mul, sq]⟩
  refine isTame_of_firstOrder (x := x) (τ := τ) (B := fun m => ∏ j ∈ range N, b (r + N * m + j))
    ?_ hθN hτG ?_ h1 (.of_forall fun m => ?_)
  · rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hθ (by positivity)
  · have h2 : Tendsto (fun m => ∏ j ∈ range N, b (r + N * m + j) /
        ((θ ^ (2 * x * ((r + N * m + j : ℕ) : ℤ)) * β : Kˣ) : K)) atTop (𝓝 (∏ j ∈ range N, 1)) :=
      tendsto_finsetProd _ fun j _ =>
        hbx.comp ((tendsto_add_atTop_nat j).comp (tendsto_progression hN r))
    rw [prod_const_one] at h2
    refine h2.congr fun m => ?_
    rw [prod_div_distrib]
    congr 1
    rw [← Units.coe_prod, growthRatio]
    congr 1
    have h3 := prod_zpow_mul θ β x (r + N * m) N
    push_cast
    rw [h3, hτ, mul_pow, ← mul_assoc, ← zpow_natCast (θ ^ (x * (2 * (r : ℤ) - 1))), ← zpow_mul,
      ← zpow_natCast θ, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  · rw [mul_add, mul_one, ← add_assoc]
    ring

/-- **Extension of a good module.**  A solution of a first-order equation over a good module lies in
a good module. -/
theorem IsGood.exists_extension {θ : Kˣ} (hθ : ‖(θ : K)‖ < 1) {G : Subgroup Kˣ}
    {S : Submodule (germs θ) (ℕ → K)} (hS : IsGood θ G S) {b : ℕ → K} (hb : b ∈ germs θ)
    (hb0 : ¬ ∀ᶠ n in atTop, b n = 0) {y : ℕ → K} (hy : (fun n => y (n + 1) - b n * y n) ∈ S) :
    ∃ β : Kˣ, IsGood θ (G ⊔ Subgroup.closure {θ, β}) (S ⊔ Submodule.span _ {y}) := by
  obtain ⟨x, β, hβ⟩ := (eventually_eq_zero_or_tendsto hθ hb).resolve_left hb0
  have hθG : θ ∈ G ⊔ Subgroup.closure {θ, β} :=
    (le_sup_right : _ ≤ G ⊔ _) (Subgroup.subset_closure (by simp))
  have hβG : β ∈ G ⊔ Subgroup.closure {θ, β} :=
    (le_sup_right : _ ≤ G ⊔ _) (Subgroup.subset_closure (by simp))
  refine ⟨β, fun w hw => ?_, fun w hw => (le_sup_left : S ≤ _) (hS.mem_of_zero w hw),
    fun w hw N hN r => ?_⟩
  · obtain ⟨s, hs, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    set a' : germs θ := ⟨fun n => (a : ℕ → K) (n + 1), shift_mem_germs a.2 1⟩ with ha'
    have h1 := Submodule.add_mem_sup (S.add_mem (hS.shift_mem s hs) (S.smul_mem a' hy))
      (Submodule.mem_span_singleton.2 ⟨a' * ⟨b, hb⟩, rfl⟩ : _ ∈ Submodule.span (germs θ) {y})
    refine cast (congrArg (· ∈ S ⊔ Submodule.span (germs θ) {y}) (funext fun n => ?_)) h1
    change s (n + 1) + (a : ℕ → K) (n + 1) * (y (n + 1) - b n * y n) +
      (a : ℕ → K) (n + 1) * b n * y n = s (n + 1) + (a : ℕ → K) (n + 1) * y (n + 1)
    ring
  · obtain ⟨s, hs, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rcases eventually_eq_zero_or_tendsto hθ a.2 with ha | ⟨z, α, ha⟩
    · have h1 : s + a • y ∈ S := S.add_mem hs (hS.mem_of_zero _ (ha.mono fun n hn => by
        change (a : ℕ → K) n * y n = 0
        rw [hn, zero_mul]))
      exact (hS.tame _ h1 N hN r).imp_right fun h => h.mono (Subgroup.map_mono le_sup_left)
    · have ha0 : ∀ᶠ n in atTop, (a : ℕ → K) n ≠ 0 := by
        filter_upwards [ha.eventually_ne one_ne_zero] with n hn h
        exact hn (by rw [h, zero_div])
      set b' : germs θ := ⟨fun n => (a : ℕ → K) (n + 1), shift_mem_germs a.2 1⟩ * ⟨b, hb⟩ *
        ⟨_, inv_mem_germs a.2⟩ with hb'
      have hb'n : ∀ n, (b' : ℕ → K) n = (a : ℕ → K) (n + 1) * b n * ((a : ℕ → K) n)⁻¹ :=
        fun _ => rfl
      refine hS.tame_of_firstOrder hθ le_sup_left hθG (β := θ ^ (2 * z) * β) (x := x)
        (mul_mem (zpow_mem hθG _) hβG) b'.2 ?_ ?_ hN r
      · have h1 := ((ha.comp (tendsto_add_atTop_nat 1)).mul hβ).mul (ha.inv₀ one_ne_zero)
        rw [inv_one, mul_one, mul_one] at h1
        refine h1.congr fun n => ?_
        have h2 : θ ^ (2 * z * ((n + 1 : ℕ) : ℤ)) = θ ^ (2 * z * (n : ℤ)) * θ ^ (2 * z) := by
          rw [← zpow_add]
          congr 1
          push_cast
          ring
        rw [hb'n, Function.comp_apply, h2]
        push_cast
        have h3 := θ.ne_zero
        field_simp
      · have h1 := S.add_mem (S.add_mem (hS.shift_mem s hs)
          (S.smul_mem (⟨fun n => (a : ℕ → K) (n + 1), shift_mem_germs a.2 1⟩ : germs θ) hy))
          (S.smul_mem (-b') hs)
        have h2 := S.add_mem h1 (hS.mem_of_zero
          (fun n => (a : ℕ → K) (n + 1) * b n * (1 - ((a : ℕ → K) n)⁻¹ * (a : ℕ → K) n) * y n)
          (ha0.mono fun n hn => by rw [inv_mul_cancel₀ hn, sub_self, mul_zero, zero_mul]))
        refine cast (congrArg (· ∈ S) (funext fun n => ?_)) h2
        change s (n + 1) + (a : ℕ → K) (n + 1) * (y (n + 1) - b n * y n) +
          -((b' : ℕ → K) n) * s n +
          (a : ℕ → K) (n + 1) * b n * (1 - ((a : ℕ → K) n)⁻¹ * (a : ℕ → K) n) * y n =
          s (n + 1) + (a : ℕ → K) (n + 1) * y (n + 1) -
            (b' : ℕ → K) n * (s n + (a : ℕ → K) n * y n)
        rw [hb'n]
        ring

/-- **Solutions of linear recursions lie in good modules**, after passing to a root of `θ`. -/
theorem exists_isGood_mem [IsAlgClosed K] (d : ℕ) {θ : Kˣ} (hθ : ‖(θ : K)‖ < 1) {a : ℕ → ℕ → K}
    (ha : ∀ i ∈ range (d + 1), a i ∈ germs θ) (had : ¬ ∀ᶠ n in atTop, a d n = 0) {f : ℕ → K}
    (hf : ∀ᶠ n in atTop, ∑ i ∈ range (d + 1), a i n * f (n + i) = 0) :
    ∃ (e : ℕ) (η : Kˣ) (G : Subgroup Kˣ) (S : Submodule (germs η) (ℕ → K)),
      e ≠ 0 ∧ η ^ e = θ ∧ G.FG ∧ IsGood η G S ∧ f ∈ S := by
  induction d generalizing θ a f with
  | zero =>
    obtain ⟨S, hS⟩ := exists_isGood_bot θ ⊥
    refine ⟨1, θ, ⊥, S, one_ne_zero, pow_one θ, Subgroup.FG.bot, hS, hS.mem_of_zero f ?_⟩
    obtain ⟨x, β, h⟩ := (eventually_eq_zero_or_tendsto hθ (ha 0 (by simp))).resolve_left had
    filter_upwards [hf, h.eventually_ne one_ne_zero] with n h1 h2
    rw [zero_add, sum_range_one, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left fun h3 => h2 (by rw [h3, zero_div])
  | succ d ih =>
    by_cases ha0 : ∀ᶠ n in atTop, a 0 n = 0
    · refine ih hθ (a := fun i n => a (i + 1) (n - 1))
        (fun i hi => unshift_mem_germs (ha (i + 1) (by simpa using hi))) (fun h => had ?_) ?_
      · simpa using (tendsto_add_atTop_nat 1).eventually h
      · filter_upwards [(tendsto_sub_atTop_nat 1).eventually (ha0.and hf), eventually_ge_atTop 1]
          with n hn h1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
        rw [Nat.add_sub_cancel, sum_range_succ'] at hn
        rw [hn.1, zero_mul, add_zero] at hn
        simpa only [Nat.add_sub_cancel, add_assoc, add_comm 1] using hn.2
    · obtain ⟨e, η, h, he, hη, h0, hh, hrec⟩ :=
        exists_firstOrder_solution hθ d.succ_pos ha ha0 had
      have hη1 : ∀ {e : ℕ} {η θ : Kˣ}, η ^ e = θ → ‖(θ : K)‖ < 1 → ‖(η : K)‖ < 1 := by
        intro e η θ h hθ
        by_contra! hcon
        rw [← h, Units.val_pow_eq_pow_val, norm_pow] at hθ
        exact (one_le_pow₀ hcon).not_gt hθ
      obtain ⟨c, hc, hcd, hg⟩ := exists_reduced_recursion
        (fun i hi => germs_le_germs he hη (ha i hi)) had h0 hh hrec hf
      obtain ⟨e', η', G, S, he', hη', hG, hS, hgS⟩ := ih (hη1 hη hθ) hc hcd
        (f := fun n => f (n + 1) - h (n + 1) / h n * f n) hg
      obtain ⟨β, hβ⟩ := hS.exists_extension (hη1 hη' (hη1 hη hθ)) (germs_le_germs he' hη' hh)
        (fun h1 => by
          obtain ⟨n, hn⟩ := (h1.and (h0.and ((tendsto_add_atTop_nat 1).eventually h0))).exists
          exact div_ne_zero hn.2.2 hn.2.1 hn.1) hgS
      refine ⟨e' * e, η', _, _, mul_ne_zero he' he, by rw [pow_mul, hη', hη], ?_, hβ,
        (le_sup_right : _ ≤ S ⊔ _) (Submodule.mem_span_singleton_self f)⟩
      exact hG.sup ((Subgroup.fg_iff _).2 ⟨{η', β}, rfl, Set.toFinite _⟩)

end FurtherProofs.QDifference
