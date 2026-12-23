/-
Two neighbouring standing 1-handles change places.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.BallMotion
import Canon.Lemmas.FurtherNotions.KirbySteps.FootMotion

/-!
# Neighbours change places

The feet of a standing 1-handle pass in front of those of its left neighbour, which step back, and
the two handles change places.

## Main definitions

* `FurtherNotions.KirbySteps.exchangeShift`: the displacements of the standing handles.

## Main results

* `FurtherNotions.KirbySteps.exists_isFootMotion_swap`: the motion exists.
-/

open Set Function Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

/-- The way of a handle that steps back and goes to the place of its right neighbour. -/
def exchangeWay (v : ℝ) : ℝ × ℝ :=
  (1 - Real.cos (Real.pi * v), Real.sin (Real.pi * v) / 2)

/-- The way of a handle to the place of its neighbour is smooth. -/
theorem contDiff_exchangeWay : ContDiff ℝ ∞ exchangeWay :=
  (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).prodMk
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)

/-- The displacements of the standing handles while the handles `i` and `i + 1` change places. -/
def exchangeShift (i j : ℕ) (v : ℝ) : ℝ × ℝ :=
  if j = i then exchangeWay v else if j = i + 1 then -exchangeWay v else 0

/-- The feet of the two handles keep their distance. -/
theorem half_lt_dist_feet {x : ℝ} {e e' b b' : Bool} (h : (e, b) ≠ (e', b')) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    2 * (1 / 4 : ℝ) < dist
      ((x + 2 * e.toNat + b.toNat, 0) + (if e then -exchangeWay v else exchangeWay v))
      ((x + 2 * e'.toNat + b'.toNat, 0) + (if e' then -exchangeWay v else exchangeWay v)) := by
  have h0 : 0 ≤ Real.sin (Real.pi * v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hv.1)
      (mul_le_of_le_one_right Real.pi_pos.le hv.2)
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * v)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, lt_max_iff]
  simp only [exchangeWay]
  generalize Real.sin (Real.pi * v) = σ at *
  generalize Real.cos (Real.pi * v) = κ at *
  have key : ∀ δ : ℝ, |δ| ≤ 1 → ¬(|δ - 2 * κ| ≤ 1 / 2 ∧ |σ| ≤ 1 / 2) := fun δ hδ ⟨h2, h3⟩ => by
    rw [abs_le] at hδ h2 h3
    nlinarith
  by_cases he : e = e'
  · subst he
    have hb : b ≠ b' := fun hb => h (by rw [hb])
    left
    cases e <;> cases b <;> cases b' <;> simp at hb ⊢ <;> norm_num
  · by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    cases e <;> cases e' <;> simp at he hcon
    · refine key (b.toNat - b'.toNat) (by cases b <;> cases b' <;> simp) ?_
      refine ⟨le_of_eq_of_le (congrArg abs ?_) (hcon.1.trans (by norm_num)),
        le_of_eq_of_le (congrArg abs ?_) (hcon.2.trans (by norm_num))⟩ <;> ring
    · refine key (b'.toNat - b.toNat) (by cases b <;> cases b' <;> simp) ?_
      rw [abs_sub_comm, abs_sub_comm (-(σ / 2))] at hcon
      refine ⟨le_of_eq_of_le (congrArg abs ?_) (hcon.1.trans (by norm_num)),
        le_of_eq_of_le (congrArg abs ?_) (hcon.2.trans (by norm_num))⟩ <;> ring

/-- **Neighbouring standing handles change places.** -/
theorem exists_isFootMotion_swap (s : ℕ) {m i : ℕ} (hi : i + 1 < m) :
    ∃ (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (τ : ℝ → ℝ), (∀ u, τ u ∈ Icc (0 : ℝ) 1) ∧
      IsFootMotion s m (Equiv.swap i (i + 1)) Θ (fun j u => exchangeShift i j (τ u)) ∧
      ∀ u (p : ℝ × ℝ), p.1 ≤ 2 * (s + i) ∨ 2 * (s + i) + 4 ≤ p.1 → Θ u p = p := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * (s + i) := ⟨_, rfl⟩
  let γ : Bool × Bool → ℝ → ℝ × ℝ := fun q v =>
    (x + 1 / 2 + 2 * q.1.toNat + q.2.toNat, 0) + (if q.1 then -exchangeWay v else exchangeWay v)
  have hγ0 : ∀ q, γ q 0 = (x + 1 / 2 + 2 * q.1.toNat + q.2.toNat, 0) := fun q => by
    simp only [γ, exchangeWay]
    cases q.1 <;> simp
  have hball : ∀ {p q : ℝ × ℝ}, p ∈ closedBall q (1 / 4) ↔
      |p.1 - q.1| ≤ 1 / 4 ∧ |p.2 - q.2| ≤ 1 / 4 := fun {p q} => by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  have hs : (2 * s : ℝ) ≤ x := by rw [hx]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hm : x + 4 ≤ 2 * (s + m) := by
    have : (i : ℝ) + 2 ≤ m := by exact_mod_cast hi
    linarith
  obtain ⟨Θ, τ, hΘ, -, -, hτ1, hτm, hmove⟩ := exists_isSupportedFamily_balls
    (O := Ioo x (x + 4) ×ˢ Ioo (-1) 1) (isOpen_Ioo.prod isOpen_Ioo) (γ := γ) (ρ := 1 / 4)
    (fun q => contDiff_const.add (by
      cases q.1
      · exact contDiff_exchangeWay
      · exact contDiff_exchangeWay.neg))
    (fun q v _ p hp => by
      obtain ⟨h1, h2⟩ := hball.1 hp
      have h3 := Real.neg_one_le_cos (Real.pi * v)
      have h4 := Real.cos_le_one (Real.pi * v)
      have h5 := Real.neg_one_le_sin (Real.pi * v)
      have h6 := Real.sin_le_one (Real.pi * v)
      rw [abs_le] at h1 h2
      obtain ⟨e, b⟩ := q
      refine ⟨?_, ?_⟩ <;> cases e <;> cases b <;> simp [γ, exchangeWay] at h1 h2 ⊢ <;>
        constructor <;> linarith)
    (fun q q' hq v hv => half_lt_dist_feet hq hv)
  refine ⟨Θ, τ, hτm, ⟨⟨_, hΘ, fun p hp => ⟨hs.trans_lt hp.1.1, hp.1.2.trans_le hm,
    abs_lt.2 hp.2⟩⟩, fun j hj b p hp1 hp2 u => ?_, fun j hj => ?_, fun j => ?_⟩,
    fun u p hp => hΘ.eq_of_notMem u fun hpO => ?_⟩
  · have hγ : ∀ q, p ∈ closedBall (γ q 0) (1 / 4) →
        Θ u p = p + (if q.1 then -exchangeWay (τ u) else exchangeWay (τ u)) := fun q hq => by
      rw [hmove q p hq u, hγ0]
      simp only [γ, add_sub_cancel_left]
    push_cast at hp1
    simp only [exchangeShift]
    split_ifs with h1 h2
    · subst h1
      refine hγ (false, b) (hball.2 ?_)
      rw [hγ0, sub_zero]
      refine ⟨le_of_eq_of_le (congrArg abs ?_) hp1, hp2⟩
      simp only [hx, Bool.toNat_false, Nat.cast_zero]
      ring
    · subst h2
      refine hγ (true, b) (hball.2 ?_)
      rw [hγ0, sub_zero]
      refine ⟨le_of_eq_of_le (congrArg abs ?_) hp1, hp2⟩
      simp only [hx, Bool.toNat_true, Nat.cast_one]
      push_cast
      ring
    · rw [add_zero]
      refine hΘ.eq_of_notMem u fun hp => ?_
      have h3 : x < p.1 := hp.1.1
      have h4 : p.1 < x + 4 := hp.1.2
      have h5 : (b.toNat : ℝ) ≤ 1 := by exact_mod_cast Bool.toNat_le b
      have h6 : (0 : ℝ) ≤ b.toNat := Nat.cast_nonneg _
      rw [abs_le] at hp1
      obtain h7 | h7 : j + 1 ≤ i ∨ i + 2 ≤ j := by omega
      · have h8 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h7
        linarith
      · have h8 : (i : ℝ) + 2 ≤ j := by exact_mod_cast h7
        linarith
  · have h1 : exchangeWay 1 = (2, 0) := by
      simp [exchangeWay]
      norm_num
    simp only [exchangeShift, hτ1, h1]
    split_ifs with h2 h3
    · subst h2
      rw [Equiv.swap_apply_left]
      push_cast
      ring_nf
    · subst h3
      rw [Equiv.swap_apply_right]
      refine Prod.ext ?_ neg_zero
      push_cast
      simp only [Prod.fst_neg]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h3, sub_self]
      rfl
  · rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · rw [← hx] at hp
    exact hp.elim hpO.1.1.not_ge hpO.1.2.not_ge

end FurtherNotions.KirbySteps

end
