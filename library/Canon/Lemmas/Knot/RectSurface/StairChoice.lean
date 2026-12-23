/-
Choosing the lines and the heights of the staircases along the spine.
-/
import Canon.Lemmas.Knot.RectSurface.StairCoord
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lines and heights of staircases along a chain of circles

On the circle number `k` the multiples of `π` at which it meets a neighbour are marked
(`Knot.SpineModel.marks`).  For periodic functions on all circles there are, for all large numbers
of steps, staircase values such that no two different constant steps have the same value and the
values move in the direction of the function (`Knot.SpineModel.eventually_exists_stairValues`).  A
height is raised on the even steps and lowered on the odd ones
(`Knot.SpineModel.exists_height`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

/-- The multiples of `π` at which the circle number `k` meets a neighbour. -/
def marks (g k : ℕ) (n : ℤ) : Prop :=
  (Even n ∧ 0 < k) ∨ (Odd n ∧ k + 1 < 2 * g)

theorem marks_add_two (g k : ℕ) (n : ℤ) : marks g k (n + 2) ↔ marks g k n := by
  simp only [marks, Int.even_add, Int.odd_add, even_two, iff_true]

/-- A continuous function without zeros on an interval has one sign on it. -/
theorem mul_pos_of_forall_ne_zero {f : ℝ → ℝ} {α β s t : ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Icc α β, f x ≠ 0) (hs : s ∈ Icc α β) (ht : t ∈ Icc α β) : 0 < f s * f t := by
  by_contra hn
  have h0 : (0 : ℝ) ∈ uIcc (f s) (f t) := by
    rw [mem_uIcc]
    rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h1, h2⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hf.continuousOn h0
  exact h x (uIcc_subset_Icc hs ht hx) hx0

/-- A derivative of constant sign gives the sign of the differences. -/
theorem mul_sub_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f) {α β s : ℝ} (hlt : α < β)
    (h : ∀ t ∈ Icc α β, 0 < s * deriv f t) : 0 < s * (f β - f α) := by
  have hmono : StrictMonoOn (fun t => s * f t) (Icc α β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hf.continuous).continuousOn fun t ht => ?_
    rw [deriv_const_mul_field']
    exact h t (interior_subset ht)
  have h1 : s * f α < s * f β :=
    hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  linarith

/-- A statement with period `m` that holds eventually for every single integer holds eventually
for all of them. -/
theorem eventually_forall_of_periodic {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {P : α → ℤ → Prop} (hper : ∀ x q, P x (q + m) ↔ P x q) (h : ∀ q, ∀ᶠ x in l, P x q) :
    ∀ᶠ x in l, ∀ q, P x q := by
  filter_upwards [(Finset.Ico (0 : ℤ) m).eventually_all.2 fun q _ => h q] with x hx q
  have hp : Periodic (P x) (m : ℤ) := fun q => propext (hper x q)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have e : P x q = P x (q % m) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv q m, mul_comm]
    exact hp.int_mul (q / m) (q % m)
  rw [e]
  exact hx _ (Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩)

/-- **Staircase values on all circles.**  For periodic functions that are constant on the windows
with `n + c` even and have no critical points on the others there are, for all large numbers of
steps, values that are different for different constant steps and move with the functions. -/
theorem eventually_exists_stairValues {g : ℕ} {f : ℕ → ℝ → ℝ} {c : ℤ} {W w η : ℝ}
    (hw : 0 < w) (hW : 6 * w ≤ W) (hwπ : 5 * w < π) (hη : 0 < η)
    (hs : ∀ k, ContDiff ℝ ∞ (f k)) (hp : ∀ k, Periodic (f k) (2 * π))
    (hconst : ∀ k < 2 * g, ∀ n, marks g k n → Even (n + c) → ∀ θ : ℝ, |θ - n * π| ≤ W →
      f k θ = f k (n * π))
    (hne : ∀ k < 2 * g, ∀ n, marks g k n → Odd (n + c) → ∀ θ : ℝ, |θ - n * π| ≤ W →
      deriv (f k) θ ≠ 0)
    (hdist : ∀ k < 2 * g, ∀ j < 2 * g, ∀ n n', marks g k n → marks g j n' → Even (n + c) →
      Even (n' + c) → f k (n * π) = f j (n' * π) → k = j)
    {ρ : ℕ → ℕ → ℝ → ℝ} (hρ : ∀ k N, IsWarp (marks g k) (2 * N + 1) w (ρ k N))
    (hshort : ∀ k, ∀ᶠ N in atTop, ∀ θ θ', ρ k N θ' - ρ k N θ ≤ 4 → θ' - θ < 5 * w)
    (hclose : ∀ k, ∀ h : ℝ → ℝ, Continuous h → Periodic h (2 * π) → ∀ T : ℤ → Prop,
      (∀ n, T (n + 2) ↔ T n) →
      (∀ n, marks g k n → ¬T n → ∀ θ : ℝ, |θ - n * π| ≤ w → h θ = h (n * π)) → ∀ ε > (0 : ℝ),
        ∀ᶠ N in atTop, ∀ θ θ', θ ≤ θ' → ρ k N θ' - ρ k N θ ≤ 4 →
          (∀ n, marks g k n → T n → θ' ≤ n * π - w ∨ n * π + w ≤ θ) → |h θ' - h θ| ≤ ε) :
    ∀ᶠ N in atTop, ∃ X : ℕ → ℤ → ℝ,
      (∀ k < 2 * g, IsStairValues (marks g k) (2 * N + 1) w c (ρ k N) (f k) (X k) η) ∧
      (∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', X k q = X j q' →
        k = j ∧ ((2 * N + 1 : ℕ) : ℤ) ∣ q - q') ∧
      ∀ k < 2 * g, ∀ q : ℤ, ∀ s : ℝ,
        (∀ t ∈ Icc (invFun (ρ k N) (2 * q + c + 1 / 2)) (invFun (ρ k N) (2 * q + c + 5 / 2)),
          0 < s * deriv (f k) t) → 0 < s * (X k (q + 1) - X k q) := by
  classical
  have hclose' : ∀ k < 2 * g, ∀ᶠ N in atTop, ∀ θ θ', θ ≤ θ' → ρ k N θ' - ρ k N θ ≤ 4 →
      (∀ n, marks g k n → Odd (n + c) → θ' ≤ n * π - w ∨ n * π + w ≤ θ) →
        |f k θ' - f k θ| ≤ η := fun k hk =>
    hclose k (f k) (hs k).continuous (hp k) (fun n => Odd (n + c))
      (fun n => by simp only [add_right_comm n 2 c, Int.odd_add, even_two, iff_true])
      (fun n hn hn' θ hθ => hconst k hk n hn (Int.not_odd_iff_even.1 hn') θ (by linarith)) η hη
  filter_upwards [eventually_ge_atTop 1,
    (Finset.range (2 * g)).eventually_all.2 fun k hk => hshort k,
    (Finset.range (2 * g)).eventually_all.2 fun k hk => hclose' k (Finset.mem_range.1 hk)]
    with N hN hsh hcl
  set m : ℕ := 2 * N + 1 with hm
  have hm0 : 0 < m := by omega
  set σ : ℕ → ℤ → ℝ := fun k q => invFun (ρ k N) (2 * q + c + 1 / 2) with hσ
  set base : ℕ → ℤ → ℝ := fun k q => f k (σ k q) with hbase
  set Fix : ℕ → ℤ → Prop := fun k q => ∃ n, marks g k n ∧ 2 * q + c = n * m with hFix
  set ξ : ℕ → ℤ → ℕ := fun k q =>
    if Fix k q then 0 else 1 + ((q % (m : ℤ)).toNat + m * k) with hξ
  set X : ℝ → ℕ → ℤ → ℝ := fun ζ k q => base k q + ζ * ξ k q with hX
  have hFixP : ∀ k q, Fix k (q + m) ↔ Fix k q := fun k q => by
    constructor
    · rintro ⟨n, hn, e⟩
      exact ⟨n - 2, by
        have := marks_add_two g k (n - 2)
        rw [sub_add_cancel] at this
        exact this.1 hn, by linear_combination e⟩
    · rintro ⟨n, hn, e⟩
      exact ⟨n + 2, (marks_add_two g k n).2 hn, by linear_combination e⟩
  have hXP : ∀ ζ k, ∀ q : ℤ, X ζ k (q + m) = X ζ k q := fun ζ k q => by
    have h1 := (hρ k N).invFun_add (2 * (q : ℝ) + c + 1 / 2) 1
    have h2 : σ k (q + m) = σ k q + 2 * π := by
      simp only [hσ]
      rw [show (2 * ((q + m : ℤ) : ℝ) + c + 1 / 2) =
        2 * q + c + 1 / 2 + ((1 : ℤ) : ℝ) * (2 * (m : ℝ)) by push_cast; ring, h1]
      push_cast
      ring
    simp only [hX, hbase, h2, hp k (σ k q), hξ, hFixP, Int.add_emod_right]
  have hσlt : ∀ k (q : ℤ), σ k q < σ k (q + 1) := fun k q => by
    rw [hσ, (hρ k N).invFun_lt, (hρ k N).apply_invFun]
    push_cast
    linarith
  -- the moving steps at windows
  have hblend : ∀ k < 2 * g, ∀ q, IsBlend (marks g k) m c q → ∃ s : ℝ,
      (∀ t ∈ Icc (σ k q) (σ k (q + 1)), 0 < s * deriv (f k) t) ∧
      0 < s * (f k (invFun (ρ k N) (2 * q + c + 1)) - base k q) ∧
      0 < s * (base k (q + 1) - f k (invFun (ρ k N) (2 * q + c + 2))) ∧
      0 < s * (base k (q + 1) - base k q) := by
    rintro k hk q ⟨n, hn, hq⟩
    have hodd : Odd (n + c) := by
      have e : n * (m : ℤ) = 2 * (n * N) + n := by rw [hm]; push_cast; ring
      rw [Int.odd_iff]
      omega
    have hnq : (n : ℝ) * m = 2 * q + c + 1 := by exact_mod_cast hq.symm
    have hat : ρ k N (n * π) = 2 * q + c + 3 / 2 := by rw [(hρ k N).centre]; linarith
    have hρl : ρ k N (σ k q) = 2 * q + c + 1 / 2 := (hρ k N).apply_invFun _
    have hρr : ρ k N (σ k (q + 1)) = 2 * q + c + 5 / 2 := by
      rw [hσ, (hρ k N).apply_invFun]; push_cast; ring
    have hnI : (n : ℝ) * π ∈ Icc (σ k q) (σ k (q + 1)) :=
      ⟨(hρ k N).strictMono.le_iff_le.1 (by linarith),
        (hρ k N).strictMono.le_iff_le.1 (by linarith)⟩
    have hlen := hsh k (Finset.mem_range.2 hk) (σ k q) (σ k (q + 1)) (by linarith)
    have hnz : ∀ t ∈ Icc (σ k q) (σ k (q + 1)), deriv (f k) t ≠ 0 := fun t ht =>
      hne k hk n hn hodd t (abs_le.2 ⟨by linarith [ht.1, hnI.2], by linarith [ht.2, hnI.1]⟩)
    have hpos : ∀ t ∈ Icc (σ k q) (σ k (q + 1)), 0 < deriv (f k) (n * π) * deriv (f k) t :=
      fun t ht => mul_pos_of_forall_ne_zero
        (contDiff_infty_iff_deriv.1 (hs k)).2.continuous hnz hnI ht
    have hd : Differentiable ℝ (f k) := (hs k).differentiable (by simp)
    have h1 : σ k q < invFun (ρ k N) (2 * q + c + 1) := (hρ k N).lt_invFun.2 (by linarith)
    have h2 : invFun (ρ k N) (2 * q + c + 2) < σ k (q + 1) := (hρ k N).invFun_lt.2 (by linarith)
    have h3 : invFun (ρ k N) (2 * q + c + 1) ≤ σ k (q + 1) := (hρ k N).invFun_le.2 (by linarith)
    have h4 : σ k q ≤ invFun (ρ k N) (2 * q + c + 2) := (hρ k N).le_invFun.2 (by linarith)
    exact ⟨_, hpos, mul_sub_pos hd h1 fun t ht => hpos t ⟨ht.1, ht.2.trans h3⟩,
      mul_sub_pos hd h2 fun t ht => hpos t ⟨h4.trans ht.1, ht.2⟩,
      mul_sub_pos hd (hσlt k q) hpos⟩
  -- the choice of the perturbation
  have hev : ∀ {e : ℝ → ℝ}, Continuous e → 0 < e 0 → ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < e ζ :=
    fun he h0 => nhdsWithin_le_nhds ((isOpen_lt continuous_const he).mem_nhds h0)
  have hXc : ∀ k q, Continuous fun ζ => X ζ k q := fun k q =>
    continuous_const.add (continuous_id.mul continuous_const)
  have hX0 : ∀ k q, X 0 k q = base k q := fun k q => by simp [hX]
  have e1 : ∀ k < 2 * g, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ q, ζ * ξ k q ≤ η ∧
      (base k (q + 1) ≠ base k q →
        0 < (base k (q + 1) - base k q) * (X ζ k (q + 1) - X ζ k q)) ∧
      (IsBlend (marks g k) m c q →
        0 < (X ζ k (q + 1) - X ζ k q) *
          (f k (invFun (ρ k N) (2 * q + c + 1)) - X ζ k q) ∧
        0 < (X ζ k (q + 1) - X ζ k q) *
          (X ζ k (q + 1) - f k (invFun (ρ k N) (2 * q + c + 2)))) := by
    intro k hk
    refine eventually_forall_of_periodic hm0 (fun ζ q => ?_) fun q => ?_
    · have hb := isBlend_add (marks_add_two g k) m c q
      have h0 : ∀ q : ℤ, base k (q + m) = base k q := fun q => by
        simpa only [hX0] using hXP 0 k q
      have hi : ∀ d : ℝ, f k (invFun (ρ k N) (2 * ((q + m : ℤ) : ℝ) + c + d)) =
          f k (invFun (ρ k N) (2 * q + c + d)) := fun d => by
        rw [show 2 * ((q + m : ℤ) : ℝ) + c + d = 2 * q + c + d + ((1 : ℤ) : ℝ) * (2 * (m : ℝ)) by
          push_cast; ring, (hρ k N).invFun_add, Int.cast_one, one_mul]
        exact hp k _
      have hξm : ξ k (q + m) = ξ k q := by simp only [hξ, hFixP, Int.add_emod_right]
      simp only [add_right_comm q (m : ℤ) 1, hb, h0, hi, hξm, hXP]
    · refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · exact nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.tendsto
          |>.eventually (eventually_le_nhds (by simpa using hη)))
      · by_cases h0 : base k (q + 1) = base k q
        · exact Eventually.of_forall fun ζ h => absurd h0 h
        · refine (hev (continuous_const.mul ((hXc k (q + 1)).sub (hXc k q))) ?_).mono
            fun ζ h _ => h
          show 0 < _ * (X 0 k (q + 1) - X 0 k q)
          rw [hX0, hX0]
          exact mul_self_pos.2 (sub_ne_zero.2 h0)
      · by_cases hb : IsBlend (marks g k) m c q
        swap
        · exact Eventually.of_forall fun ζ h => absurd h hb
        obtain ⟨s, -, hl, hr, hd⟩ := hblend k hk q hb
        refine ((hev (((hXc k (q + 1)).sub (hXc k q)).mul (continuous_const.sub (hXc k q))) ?_).and
          (hev (((hXc k (q + 1)).sub (hXc k q)).mul ((hXc k (q + 1)).sub continuous_const))
            ?_)).mono
            fun ζ h _ => h
        · show 0 < (X 0 k (q + 1) - X 0 k q) * (_ - X 0 k q)
          rw [hX0, hX0]
          nlinarith [mul_pos hd hl, sq_nonneg s]
        · show 0 < (X 0 k (q + 1) - X 0 k q) * (X 0 k (q + 1) - _)
          rw [hX0, hX0]
          nlinarith [mul_pos hd hr, sq_nonneg s]
  have hnoteq : ∀ {b b' : ℝ} {r r' : ℝ}, r ≠ r' →
      ∀ᶠ ζ in 𝓝[>] (0 : ℝ), b + ζ * r ≠ b' + ζ * r' := fun {b b' r r'} hne => by
    set ζ₀ := (b' - b) / (r - r') with hζ
    have key : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ ≠ ζ₀ := by
      rcases le_or_gt ζ₀ 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.trans_lt hζ).ne'
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with ζ hζ using hζ.ne
    filter_upwards [key] with ζ hζ' h
    exact hζ' (by rw [hζ, eq_div_iff (sub_ne_zero.2 hne)]; linarith)
  have e2 : ∀ k < 2 * g, ∀ j < 2 * g, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ q q', X ζ k q = X ζ j q' →
      k = j ∧ (m : ℤ) ∣ q - q' := by
    intro k hk j hj
    refine eventually_forall_of_periodic hm0 (fun ζ q => ?_) fun q =>
      eventually_forall_of_periodic hm0 (fun ζ q' => ?_) fun q' => ?_
    · simp only [hXP, show ∀ q', q + (m : ℤ) - q' = q - q' + m by intro; ring,
        dvd_add_self_right]
    · simp only [hXP, show q - (q' + (m : ℤ)) = q - q' - m by ring, dvd_sub_self_right]
    by_cases hξe : ξ k q = ξ j q'
    swap
    · exact (hnoteq (Nat.cast_injective.ne hξe)).mono fun ζ h h' => absurd h' h
    have hsplit : base k q = base j q' → k = j ∧ (m : ℤ) ∣ q - q' := fun he => by
      by_cases hF : Fix k q
      · have hF' : Fix j q' := by
          by_contra h
          simp only [hξ, if_pos hF, if_neg h] at hξe
          omega
        obtain ⟨n, hn, hnq⟩ := hF
        obtain ⟨n', hn', hnq'⟩ := hF'
        have hev : ∀ {n q : ℤ}, 2 * q + c = n * m → Even (n + c) := fun {n q} h => by
          have e : n * (m : ℤ) = 2 * (n * N) + n := by rw [hm]; push_cast; ring
          rw [Int.even_iff]
          omega
        have hσn : ∀ {k : ℕ} {n q : ℤ}, 2 * q + c = n * m → σ k q = n * π := fun {k n q} h => by
          refine (hρ k N).strictMono.injective ?_
          have : (n : ℝ) * m = 2 * q + c := by exact_mod_cast h.symm
          rw [hσ, (hρ k N).apply_invFun, (hρ k N).centre]
          linarith
        simp only [hbase, hσn hnq, hσn hnq'] at he
        refine ⟨hdist k hk j hj n n' hn hn' (hev hnq) (hev hnq') he, ?_⟩
        obtain ⟨i, hi⟩ := (hev hnq).sub (hev hnq')
        exact ⟨i, mul_left_cancel₀ two_ne_zero (show 2 * (q - q') = 2 * ((m : ℤ) * i) by
          linear_combination hnq - hnq' + (m : ℤ) * hi)⟩
      · have hF' : ¬Fix j q' := fun h => by
          simp only [hξ, if_neg hF, if_pos h] at hξe
          omega
        simp only [hξ, if_neg hF, if_neg hF', Nat.add_left_cancel_iff] at hξe
        have hlt : ∀ i : ℤ, (i % (m : ℤ)).toNat < m := fun i => by
          have := Int.emod_lt_of_pos i (show (0 : ℤ) < m by omega)
          omega
        have hkj : k = j := by
          have := congrArg (· / m) hξe
          simpa [Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt (hlt q),
            Nat.div_eq_of_lt (hlt q')] using this
        subst hkj
        refine ⟨rfl, Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_ |> Int.dvd_of_emod_eq_zero⟩
        have h1 := Int.emod_nonneg q (show (m : ℤ) ≠ 0 by omega)
        have h2 := Int.emod_nonneg q' (show (m : ℤ) ≠ 0 by omega)
        omega
    refine Eventually.of_forall fun ζ h => hsplit ?_
    simp only [hX, hξe] at h
    linarith
  obtain ⟨ζ, hζ0, hζ1, hζ2⟩ := ((show ∀ᶠ ζ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ζ from
      self_mem_nhdsWithin).and
    (((Finset.range (2 * g)).eventually_all.2 fun k hk => e1 k (Finset.mem_range.1 hk)).and
      ((Finset.range (2 * g)).eventually_all.2 fun k hk => (Finset.range (2 * g)).eventually_all.2
        fun j hj => e2 k (Finset.mem_range.1 hk) j (Finset.mem_range.1 hj)))).exists
  have hinj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', X ζ k q = X ζ j q' → k = j ∧ (m : ℤ) ∣ q - q' :=
    fun k hk j hj => hζ2 k (Finset.mem_range.2 hk) j (Finset.mem_range.2 hj)
  refine ⟨X ζ, fun k hk => ?_, hinj, fun k hk q s hsg => ?_⟩
  · refine
      { warp := hρ k N
        marks := marks_add_two g k
        odd := ⟨N, by rw [hm]; push_cast; ring⟩
        width := hw.le
        width_lt := by linarith
        err := hη.le
        smooth := hs k
        periodic_f := hp k
        periodic_X := hXP ζ k
        ne := fun q h => ?_
        blend := fun q hq => ?_
        fixed := fun q n hn hq θ hθ => ?_
        approx := fun q => ?_
        close := fun θ θ' hle h4 hav => ?_ }
    · obtain ⟨-, i, hi⟩ := hinj k hk k hk _ _ h
      have h1 : ((m : ℤ)) ∣ 1 := ⟨i, by linarith⟩
      have h2 := Int.le_of_dvd one_pos h1
      omega
    · obtain ⟨-, -, hb⟩ := hζ1 k (Finset.mem_range.2 hk) q
      obtain ⟨s, hs', -, -, hd⟩ := hblend k hk q hq
      refine ⟨(hb hq).1, (hb hq).2, fun θ hθ => ?_⟩
      have h1 : θ ∈ Icc (σ k q) (σ k (q + 1)) :=
        ⟨(hρ k N).invFun_le.2 (by linarith [hθ.1]),
          (hρ k N).le_invFun.2 (by push_cast; linarith [hθ.2])⟩
      have h2 := (hζ1 k (Finset.mem_range.2 hk) q).2.1 fun e => by
        rw [e, sub_self, mul_zero] at hd
        exact lt_irrefl _ hd
      by_contra hn
      nlinarith [mul_pos (mul_pos h2 hd) (hs' θ h1), mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg (s * (base k (q + 1) - base k q))) (not_lt.1 hn)]
    · have hev : Even (n + c) := by
        have e : n * (m : ℤ) = 2 * (n * N) + n := by rw [hm]; push_cast; ring
        rw [Int.even_iff]
        omega
      have hσn : σ k q = n * π := by
        refine (hρ k N).strictMono.injective ?_
        have : (n : ℝ) * m = 2 * q + c := by exact_mod_cast hq.symm
        rw [hσ, (hρ k N).apply_invFun, (hρ k N).centre]
        linarith
      simp only [hX, hbase, hσn, hξ, if_pos (show Fix k q from ⟨n, hn, hq⟩), Nat.cast_zero,
        mul_zero, add_zero]
      exact hconst k hk n hn hev θ (hθ.trans (by linarith))
    · simp only [hX, hbase, hσ, add_sub_cancel_left]
      rw [abs_of_nonneg (mul_nonneg hζ0.le (Nat.cast_nonneg _))]
      exact (hζ1 k (Finset.mem_range.2 hk) q).1
    · refine hcl k (Finset.mem_range.2 hk) θ θ' hle h4 fun n hn hodd => ?_
      obtain ⟨q, hq⟩ : ∃ q : ℤ, 2 * q + c + 1 = n * m := by
        rcases hodd with ⟨i, hi⟩
        exact ⟨i - c + n * N, by rw [hm]; push_cast; linear_combination hi.symm⟩
      have hnq : (n : ℝ) * m = 2 * q + c + 1 := by exact_mod_cast hq.symm
      have hl := (hρ k N).window n hn (n * π - w) (by simp [abs_of_pos hw])
      have hr := (hρ k N).window n hn (n * π + w) (by simp [abs_of_pos hw])
      simp only [sub_sub_cancel_left, neg_div, add_sub_cancel_left] at hl hr
      rcases hav q ⟨n, hn, hq⟩ with h | h
      · left
        rw [margin] at h
        exact (hρ k N).strictMono.le_iff_le.1 (by rw [hl, ← hm]; linarith)
      · right
        rw [margin] at h
        exact (hρ k N).strictMono.le_iff_le.1 (by rw [hr, ← hm]; linarith)
  · have hsg' : ∀ t ∈ Icc (σ k q) (σ k (q + 1)), 0 < s * deriv (f k) t := fun t ht =>
      hsg t ⟨ht.1, ht.2.trans_eq (by simp only [hσ]; congr 1; push_cast; ring)⟩
    have h1 := mul_sub_pos ((hs k).differentiable (by simp)) (hσlt k q) hsg'
    have h2 := (hζ1 k (Finset.mem_range.2 hk) q).2.1 fun e => by
      simp only [hbase] at e
      rw [e, sub_self, mul_zero] at h1
      exact lt_irrefl _ h1
    simp only [hbase] at h2
    have h3 := mul_pos h1 h2
    nlinarith [sq_nonneg (f k (σ k (q + 1)) - f k (σ k q)), h3]

open Classical in
/-- The side of the step number `i`: up if it is even, down if it is odd, level at a marked
multiple of `π`. -/
def side (S : ℤ → Prop) (m : ℕ) (i : ℤ) : ℝ :=
  if ∃ n, S n ∧ i = n * m then 0 else if Even i then 1 else -1

theorem abs_side_le (S : ℤ → Prop) (m : ℕ) (i : ℤ) : |side S m i| ≤ 1 := by
  unfold side
  split_ifs <;> simp

theorem abs_stair_le {u : ℤ → ℝ} {B : ℝ} (h : ∀ i, |u i| ≤ B) (τ : ℝ) : |Real.stair u τ| ≤ B := by
  have h0 := Real.smoothTransition.nonneg (τ - 2 * ⌊τ / 2⌋ - 1)
  have h1 := Real.smoothTransition.le_one (τ - 2 * ⌊τ / 2⌋ - 1)
  have hB := (abs_nonneg (u 0)).trans (h 0)
  obtain ⟨a1, a2⟩ := abs_le.1 (h ⌊τ / 2⌋)
  obtain ⟨b1, b2⟩ := abs_le.1 (h (⌊τ / 2⌋ + 1))
  rw [Real.stair, abs_le]
  constructor <;> nlinarith

/-- **The height.**  A height that is level where the parameter is slow can be changed a little so
that it rises at the starts of the even steps and falls at their ends. -/
theorem exists_height {S : ℤ → Prop} (hS : ∀ n, S (n + 2) ↔ S n) {m : ℕ} (hm : 3 ≤ m) {w : ℝ}
    {ρ : ℝ → ℝ} (hρ : IsWarp S m w ρ) (hw : 2 * w < π) {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (hzp : Periodic z (2 * π)) {ε : ℝ} (hε : 0 < ε)
    (hslope : ∀ θ, deriv z θ = 0 ∨
      |deriv z θ| < ε * (2 * deriv ρ θ) * deriv Real.smoothTransition (1 / 2)) :
    ∃ z' : ℝ → ℝ, ContDiff ℝ ∞ z' ∧ Periodic z' (2 * π) ∧ (∀ θ, |z' θ - z θ| ≤ ε) ∧
      (∀ n, S n → ∀ θ : ℝ, |θ - n * π| ≤ w → z' θ = z θ) ∧
      ∀ q : ℤ, 0 < deriv z' (invFun ρ (2 * q : ℝ)) ∧
        deriv z' (invFun ρ (2 * q + 1 : ℝ)) < 0 := by
  set z' : ℝ → ℝ := fun θ => z θ + ε * Real.stair (side S m) (2 * ρ θ - 1 / 2) with hz'
  have hper : ∀ i : ℤ, side S m (i + ((2 * m : ℕ) : ℤ)) = side S m i := fun i => by
    have h1 : (∃ n, S n ∧ i + ((2 * m : ℕ) : ℤ) = n * m) ↔ ∃ n, S n ∧ i = n * m := by
      constructor
      · rintro ⟨n, hn, e⟩
        refine ⟨n - 2, ?_, by push_cast at e; linear_combination e⟩
        have := hS (n - 2)
        rw [sub_add_cancel] at this
        exact this.1 hn
      · rintro ⟨n, hn, e⟩
        exact ⟨n + 2, (hS n).2 hn, by push_cast; linear_combination e⟩
    have h2 : Even (i + ((2 * m : ℕ) : ℤ)) ↔ Even i := by simp [Int.even_add]
    classical
    unfold side
    exact if_congr h1 rfl (if_congr h2 rfl rfl)
  have hstep : ∀ i : ℤ, ∀ σ : ℝ, (σ = 1 ∧ Even i ∨ σ = -1 ∧ Odd i) →
      1 ≤ σ * (side S m i - side S m (i - 1)) := by
    intro i σ hσ
    have hboth : ¬((∃ n, S n ∧ i = n * m) ∧ ∃ n, S n ∧ i - 1 = n * m) := by
      rintro ⟨⟨n, -, e⟩, n', -, e'⟩
      have h1 : (m : ℤ) ∣ 1 := ⟨n - n', by linear_combination e - e'⟩
      have h2 := Int.le_of_dvd one_pos h1
      omega
    by_cases h1 : ∃ n, S n ∧ i = n * m <;> by_cases h2 : ∃ n, S n ∧ i - 1 = n * m
    · exact absurd ⟨h1, h2⟩ hboth
    all_goals
      rcases hσ with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · have hi' : ¬Even (i - 1) := by rw [Int.even_iff] at hi ⊢; omega
        simp only [side, h1, h2, hi, hi', if_true, if_false]
        norm_num
      · have hi' : Even (i - 1) := by rw [Int.odd_iff] at hi; rw [Int.even_iff]; omega
        simp only [side, h1, h2, hi', Int.not_even_iff_odd.2 hi, if_true, if_false]
        norm_num
  have hjoint : ∀ i : ℤ, ∀ σ : ℝ, (σ = 1 ∧ Even i ∨ σ = -1 ∧ Odd i) →
      0 < σ * deriv z' (invFun ρ i) := by
    intro i σ hσ
    set θ := invFun ρ (i : ℝ) with hθdef
    have hθ : ρ θ = i := hρ.apply_invFun _
    have hd1 : HasDerivAt (fun t => 2 * ρ t - 1 / 2) (2 * deriv ρ θ) θ :=
      (((hρ.smooth.differentiable (by simp)) θ).hasDerivAt.const_mul 2).sub_const _
    have hd2 := Real.hasDerivAt_stair (side S m) (q := i - 1) (τ := 2 * ρ θ - 1 / 2)
      (by rw [hθ]; push_cast; linarith) (by rw [hθ]; push_cast; linarith)
    rw [show 2 * ρ θ - 1 / 2 - 2 * ((i - 1 : ℤ) : ℝ) - 1 = 1 / 2 by rw [hθ]; push_cast; ring,
      sub_add_cancel] at hd2
    have hd3 := ((hz.differentiable (by simp)) θ).hasDerivAt.add ((hd2.comp θ hd1).const_mul ε)
    rw [show deriv z' θ = _ from HasDerivAt.deriv (f := z') hd3]
    have hT : 0 < deriv Real.smoothTransition (1 / 2) :=
      Real.deriv_smoothTransition_pos (by norm_num) (by norm_num)
    have h1 := hstep i σ hσ
    have hB : 0 < ε * (2 * deriv ρ θ) * deriv Real.smoothTransition (1 / 2) :=
      mul_pos (mul_pos hε (mul_pos two_pos (hρ.deriv_pos θ))) hT
    have h2 : ε * (2 * deriv ρ θ) * deriv Real.smoothTransition (1 / 2) ≤
        σ * (ε * ((side S m i - side S m (i - 1)) * deriv Real.smoothTransition (1 / 2) *
          (2 * deriv ρ θ))) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hB.le]
    rw [mul_add]
    rcases hslope θ with h | h
    · rw [h, mul_zero, zero_add]
      linarith
    · have h3 : |σ * deriv z θ| = |deriv z θ| := by
        rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      linarith [neg_abs_le (σ * deriv z θ)]
  refine ⟨z', hz.add (contDiff_const.mul ((Real.contDiff_stair _).comp
    ((contDiff_const.mul hρ.smooth).sub contDiff_const))), fun θ => ?_, fun θ => ?_,
    fun n hn θ hθ => ?_, fun q => ?_⟩
  · simp only [hz', hzp θ, hρ.period]
    rw [show 2 * (ρ θ + 2 * (m : ℝ)) - 1 / 2 = 2 * ρ θ - 1 / 2 + 2 * (((2 * m : ℕ) : ℤ) : ℝ) by
      push_cast; ring, Real.stair_add _ hper]
  · rw [hz', add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (abs_stair_le (abs_side_le S m) _)
  · have hd : |(θ - n * π) / (2 * π)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith [Real.pi_pos]
    rw [abs_le] at hd
    simp only [hz', hρ.window n hn θ hθ]
    rw [Real.stair_of_mem_Icc _ (q := n * m) (by push_cast; linarith) (by push_cast; linarith),
      side, if_pos ⟨n, hn, rfl⟩, mul_zero, add_zero]
  · have h1 := hjoint (2 * q) 1 (Or.inl ⟨rfl, even_two_mul q⟩)
    have h2 := hjoint (2 * q + 1) (-1) (Or.inr ⟨rfl, odd_two_mul_add_one q⟩)
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩

end Knot.SpineModel

end
