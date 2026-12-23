/-
Switching the crossing at angle zero of the sweeping line.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.CrossingWord
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Sweep
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Switch

/-!
# The smoothing at a crossing of the sweeping line

Two positions of the sweeping line which differ at the crossing `0` differ by `z` times a loop of
`d + 1` strands with the monodromy of the word `crossingWord (d + 1) j` and without windings:  the
strand of the slot `0` is the sweeping line, the others are the lines of slope `-1/d`.

## Main results

* `Homfly.TorusLoop.exists_sweep_switch`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set FramedAnnulus
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d] {R : Type*} [CommRing R] {a' z δ : R}

/-- The windings of the sweeping line and the lines. -/
def sweepWinding (d : ℕ) (c : Fin (d + 1)) : ℤ :=
  if c.val = d then 1 else if c.val = 0 then -1 else 0

/-- The lifts go on by turns with their windings. -/
theorem sweepY_add_two_pi (c : Fin (d + 1)) (θ : ℝ) :
    sweepY d c (θ + 2 * Real.pi) =
      sweepY d (sweepPerm d c) θ + 2 * Real.pi * sweepWinding d c := by
  have hdN := NeZero.pos d
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdN.ne'
  have hv := sweepPerm_val (d := d) c
  simp only [sweepY_eq, sweepWinding]
  by_cases h1 : c.val = d
  · simp only [h1, if_true] at hv ⊢
    simp [hv]
  by_cases h0 : c.val = 0
  · rw [if_neg h1, if_pos h0] at hv
    rw [if_neg h1, if_neg (by omega), if_neg h1, if_pos h0, hv, h0,
      Nat.cast_sub (show 1 ≤ d by omega)]
    field_simp
    push_cast
    ring
  · rw [if_neg h1, if_neg h0] at hv
    have := c.isLt
    rw [if_neg h1, if_neg (by omega), if_neg h1, if_neg h0, hv,
      Nat.cast_sub (show 1 ≤ c.val by omega)]
    field_simp
    push_cast
    ring

/-- Two lines do not meet. -/
theorem eq_of_exp_sweepY {k k' : Fin (d + 1)} (hk : k.val ≠ d) (hk' : k'.val ≠ d) {θ : ℝ}
    (he : Circle.exp (sweepY d k θ) = Circle.exp (sweepY d k' θ)) : k = k' :=
  (isLoop_sweep (d := d) (l := 0) (r := 0) le_rfl (by omega)).inj θ k k' he
    (by rw [sweepH_eq, sweepH_eq, if_neg hk, if_neg hk'])

/-- The angles of the slot `0` and of the last slot. -/
theorem sweepY_zero_last (θ : ℝ) :
    sweepY d 0 θ = -(1 / d : ℝ) * θ ∧ sweepY d (Fin.last d) θ = θ := by
  constructor
  · rw [sweepY_eq, Fin.val_zero, if_neg (NeZero.ne d).symm]
    simp
    ring
  · rw [sweepY_eq, Fin.val_last, if_pos rfl]

/-- The monodromy of the smoothing at the crossing `0`. -/
theorem sweepPerm_mul_swap (j : ℕ) :
    sweepPerm d * Equiv.swap 0 (Fin.last d) = strandPerm (crossingWord (d + 1) j) := by
  have hdN := NeZero.pos d
  ext c
  rw [strandPerm_crossingWord, Equiv.Perm.mul_apply, sweepPerm_val]
  by_cases h0 : c.val = 0
  · obtain rfl : c = 0 := Fin.ext h0
    rw [Equiv.swap_apply_left, Fin.val_last, if_pos rfl, if_pos h0]
  by_cases h1 : c.val = d
  · obtain rfl : c = Fin.last d := Fin.ext h1
    rw [Equiv.swap_apply_right, Fin.val_zero, if_neg hdN.ne, if_pos rfl, if_neg h0, Fin.val_last]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun f => h0 (by rw [f]; rfl))
      (fun f => h1 (by rw [f]; rfl)), if_neg h1, if_neg h0, if_neg h0]

/-- Exchanging the position of the sweeping line at the crossing `0` changes nothing at the other
crossings of the turn about it. -/
theorem sweepH_same {i : ℕ} (hi : i ≤ d) {θ : ℝ} (hθ : θ ∈ Ico (-Real.pi) Real.pi)
    {k k' : Fin (d + 1)} (hne : k ≠ k')
    (he : Circle.exp (sweepY d k θ) = Circle.exp (sweepY d k' θ))
    (hx : ¬(θ = 0 ∧ ((k = 0 ∧ k' = Fin.last d) ∨ (k = Fin.last d ∧ k' = 0))))
    (hlt : sweepH d (-(i : ℤ) - 1) (-1) k θ < sweepH d (-(i : ℤ) - 1) (-1) k' θ) :
    sweepH d (-(i : ℤ) - 1) 0 k θ < sweepH d (-(i : ℤ) - 1) 0 k' θ := by
  set L := -(i : ℤ) - 1 with hL
  have hlr : L ≤ -1 := by omega
  have hr : (-1 : ℤ) ≤ L + (d + 1) := by omega
  have hlr' : L ≤ 0 := by omega
  have hr' : (0 : ℤ) ≤ L + (d + 1) := by omega
  have key : ∀ k : Fin (d + 1), k.val ≠ d →
      Circle.exp (sweepY d k θ) = Circle.exp (sweepY d (Fin.last d) θ) → ¬(θ = 0 ∧ k = 0) →
      (0 < sweepHeight d L (-1) θ ↔ 0 < sweepHeight d L 0 θ) ∧
        (sweepHeight d L (-1) θ < 0 ↔ sweepHeight d L 0 θ < 0) := by
    intro k hk he hx
    obtain ⟨t, rfl, ht0⟩ : ∃ t : ℤ, θ = 2 * Real.pi * t / (d + 1) ∧ (θ = 0 → k.val = 0) := by
      rw [(sweepY_zero_last θ).2, show k = Fin.castAdd 1 (⟨k.val, by omega⟩ : Fin d) from
        Fin.ext rfl, sweepY, Fin.append_left] at he
      exact exists_crossing he
    have hk1R : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have ht : t ≠ 0 := fun f => hx ⟨by simp [f], Fin.ext (ht0 (by simp [f]))⟩
    have htk : -((d : ℤ) + 1) < t ∧ t < (d : ℤ) + 1 := by
      obtain ⟨h1, h2⟩ := hθ
      rw [le_div_iff₀ hk1R] at h1
      rw [div_lt_iff₀ hk1R] at h2
      constructor
      · have : (-((d : ℤ) + 1) : ℝ) < (t : ℝ) := by push_cast; nlinarith [Real.pi_pos]
        exact_mod_cast this
      · have : (t : ℝ) < ((d : ℤ) + 1 : ℝ) := by push_cast; nlinarith [Real.pi_pos]
        exact_mod_cast this
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℤ, L < t + s * (d + 1) ∧
        t + s * (d + 1) ≤ L + (d + 1) ∧ t + s * (d + 1) ≠ 0 := by
      rcases lt_or_ge L t with h1 | h1
      · rcases le_or_gt t (L + (d + 1)) with h2 | h2
        · exact ⟨0, by omega, by omega, by omega⟩
        · exact ⟨-1, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    rw [← sweepHeight_turns (l := L) (r := -1) t s, ← sweepHeight_turns (l := L) (r := 0) t s]
    have f1 := sweepHeight_crossing (d := d) hlr hr hs1 hs2
    have f2 := sweepHeight_crossing (d := d) hlr' hr' hs1 hs2
    by_cases hneg : t + s * (d + 1) ≤ -1
    · rw [if_pos hneg] at f1
      rw [if_pos (by omega)] at f2
      exact ⟨iff_of_true f1 f2, iff_of_false f1.not_gt f2.not_gt⟩
    · rw [if_neg hneg] at f1
      rw [if_neg (by omega)] at f2
      exact ⟨iff_of_false f1.not_gt f2.not_gt, iff_of_true f1 f2⟩
  simp only [sweepH_eq] at hlt ⊢
  by_cases hk : k.val = d
  · obtain rfl : k = Fin.last d := Fin.ext hk
    have hk' : k'.val ≠ d := fun f => hne (Fin.ext (hk.trans f.symm))
    rw [if_pos hk, if_neg hk'] at hlt ⊢
    exact (key k' hk' he.symm fun f => hx ⟨f.1, Or.inr ⟨rfl, f.2⟩⟩).2.1 hlt
  · by_cases hk' : k'.val = d
    · obtain rfl : k' = Fin.last d := Fin.ext hk'
      rw [if_neg hk, if_pos hk'] at hlt ⊢
      exact (key k hk he fun f => hx ⟨f.1, Or.inl ⟨f.2, rfl⟩⟩).1.1 hlt
    · exact absurd (eq_of_exp_sweepY hk hk' he) hne

/-- Angles which are near `2π c / d` in the slot `c`, the last one behind the first, are in the
order of the slots within a turn. -/
theorem mem_Ioo_of_near {u : Fin (d + 1) → ℝ} {η : ℝ} (hη : η * d * 2 < 2 * Real.pi)
    (hb : ∀ c : Fin (d + 1), |u c - 2 * Real.pi * c.val / d| ≤ η)
    (hends : u (Fin.last d) - 2 * Real.pi < u 0) {c c' : Fin (d + 1)} (hlt : c < c') :
    u c' - u c ∈ Ioo 0 (2 * Real.pi) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have b1 := abs_le.1 (hb c)
  have b2 := abs_le.1 (hb c')
  have hlt' : c.val < c'.val := hlt
  have hc' := c'.isLt
  have hdd : η * 2 < 2 * Real.pi / d := by rw [lt_div_iff₀ hd]; linarith
  have hstep : 2 * Real.pi * c.val / d + 2 * Real.pi / d ≤ 2 * Real.pi * c'.val / d := by
    rw [← add_div]
    gcongr
    have : (c.val : ℝ) + 1 ≤ c'.val := by exact_mod_cast hlt'
    nlinarith [Real.pi_pos]
  refine ⟨by linarith, ?_⟩
  by_cases he : c'.val = d ∧ c.val = 0
  · obtain rfl : c' = Fin.last d := Fin.ext he.1
    obtain rfl : c = 0 := Fin.ext he.2
    linarith
  · have h3 : 2 * Real.pi * c'.val / d ≤
        2 * Real.pi * c.val / d + (2 * Real.pi - 2 * Real.pi / d) := by
      rw [show 2 * Real.pi * c.val / d + (2 * Real.pi - 2 * Real.pi / d) =
        2 * Real.pi * (c.val + d - 1) / d by field_simp; ring]
      gcongr
      have : (c'.val : ℝ) + 1 ≤ c.val + d := by
        exact_mod_cast show c'.val + 1 ≤ c.val + d by omega
      linarith
    linarith

/-- **Switching the crossing at the angle `0`.**  The smoothed loop is given by the angles `u` and
the heights `g`: near the angle `0` the strands are in the order of their slots within a turn, and
away from it they are the straight strands. -/
theorem exists_sweep_switch {i : ℕ} (hi : i ≤ d) (j : ℕ) :
    ∃ (u g : Fin (d + 1) → ℝ → ℝ)
      (H : IsLoop (strandPerm (crossingWord (d + 1) j)) u g),
      element a' z δ (isLoop_sweep (d := d) (l := -(i : ℤ) - 1) (r := -1) (by omega) (by omega)) -
          element a' z δ (isLoop_sweep (d := d) (l := -(i : ℤ) - 1) (r := 0) (by omega)
              (by omega)) =
        z • element a' z δ H ∧
      (∀ c θ, u c (θ + 2 * Real.pi) = u (strandPerm (crossingWord (d + 1) j) c) θ) ∧
      (∀ θ, |θ| ≤ Real.pi / (8 * d) → ∀ c c', c < c' → u c' θ - u c θ ∈ Ioo 0 (2 * Real.pi)) ∧
      ∀ θ ∈ Icc (Real.pi / (32 * d)) (2 * Real.pi - Real.pi / (32 * d)), ∀ c : Fin (d + 1),
        u c θ = (if c.val = 0 then θ else (2 * Real.pi * c.val - θ) / d) ∧
          g c θ = if c.val = 0 then sweepHeight d (-(i : ℤ) - 1) (-1) θ else 0 := by
  have hdN := NeZero.pos d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hdN
  have hd0 : (0 : ℝ) < d := by linarith
  have hπ := Real.pi_pos
  set L := -(i : ℤ) - 1 with hL
  have hlr : L ≤ -1 := by omega
  have hr : (-1 : ℤ) ≤ L + (d + 1) := by omega
  have hlr' : L ≤ 0 := by omega
  have hr' : (0 : ℤ) ≤ L + (d + 1) := by omega
  set A : Fin (d + 1) := 0
  set B : Fin (d + 1) := Fin.last d
  have hAv : A.val = 0 := Fin.val_zero _
  have hBv : B.val = d := Fin.val_last d
  have hA : A.val ≠ d := by omega
  have hAB : A ≠ B := fun e => by rw [e] at hA; exact hA hBv
  set w := Real.pi / (32 * d) with hwdef
  have hw : 0 < w := by positivity
  have hw1 : w ≤ Real.pi / 32 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
  have hA0 : sweepY d A 0 = 0 := by rw [(sweepY_zero_last 0).1, mul_zero]
  have hf0 : sweepHeight d L (-1) 0 < 0 := by
    have h := sweepHeight_crossing (d := d) hlr hr (m := 0) (by omega) (by omega)
    rwa [if_neg (by omega), Int.cast_zero, mul_zero, zero_div] at h
  have hf0' : 0 < sweepHeight d L 0 0 := by
    have h := sweepHeight_crossing (d := d) hlr' hr' (m := 0) (by omega) (by omega)
    rwa [if_pos le_rfl, Int.cast_zero, mul_zero, zero_div] at h
  obtain ⟨y₀, h₀, H₀, e, hlift, hleft, hright, hwin⟩ :=
    exists_switch (a' := a') (z := z) (δ := δ) (isLoop_sweep hlr hr) sweepY_add_two_pi hAB
      (θ₀ := 0) (p := -(1 / d : ℝ)) (q := 1) (w := w)
      ((neg_nonpos.2 (by positivity)).trans_lt one_pos) hw
      (fun θ _ => by rw [(sweepY_zero_last θ).1, hA0]; ring)
      (fun θ _ => by rw [(sweepY_zero_last θ).2, hA0]; ring)
      (by rw [sweepH_eq, sweepH_eq, if_pos hBv, if_neg hA]; exact hf0)
      (fun k hkA hkB he => absurd (eq_of_exp_sweepY (fun f => hkB (Fin.ext (f.trans hBv.symm)))
        hA he) hkA)
      (isLoop_sweep hlr' hr')
      (by rw [sweepH_eq, sweepH_eq, if_pos hBv, if_neg hA]; exact hf0')
      (fun θ hθ k k' hne he hx hlt => sweepH_same hi (by simpa using hθ) hne he hx hlt)
  have hperm := sweepPerm_mul_swap (d := d) j
  rw [hperm] at hlift
  set u : Fin (d + 1) → ℝ → ℝ := fun c θ => y₀ c θ + if c.val = d then 2 * Real.pi else 0
  have hexp : ∀ c θ, Circle.exp (u c θ) = Circle.exp (y₀ c θ) := fun c θ => by
    simp only [u]
    split_ifs
    · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    · rw [add_zero]
  have H₁ : IsLoop (strandPerm (crossingWord (d + 1) j)) u h₀ :=
    { contDiff_y := fun c => (H₀.contDiff_y c).add contDiff_const
      contDiff_h := H₀.contDiff_h
      inj := fun θ c c' he => H₀.inj θ c c' (by rwa [hexp, hexp] at he)
      shift_y := fun c θ => by rw [hexp, hexp, H₀.shift_y, hperm]
      shift_h := fun c θ => by rw [H₀.shift_h, hperm] }
  have hu : ∀ c, c.val ≠ d → ∀ θ, u c θ = y₀ c θ := fun c h θ => by simp [u, h]
  have huB : ∀ θ, u B θ = y₀ B θ + 2 * Real.pi := fun θ => by simp [u, hBv]
  have hswap : ∀ c : Fin (d + 1), c.val ≠ 0 → c.val ≠ d → Equiv.swap A B c = c := fun c h0 h1 =>
    Equiv.swap_apply_of_ne_of_ne (fun f => h0 (by rw [f, hAv])) (fun f => h1 (by rw [f, hBv]))
  refine ⟨u, h₀, H₁, ?_, fun c θ => ?_, ?_, ?_⟩
  · rw [e, element_congr (loopClass_relabel H₀ (Equiv.refl _) H₁ hexp fun _ _ => rfl)]
  · have hv := strandPerm_crossingWord (i := j) c
    simp only [u]
    rw [hlift c θ, hv]
    by_cases h0 : c.val = 0
    · obtain rfl : c = A := Fin.ext (h0.trans hAv.symm)
      rw [Equiv.swap_apply_left, sweepWinding, if_pos hBv, if_pos h0, if_pos rfl, if_neg hA]
      push_cast
      ring
    by_cases h1 : c.val = d
    · obtain rfl : c = B := Fin.ext (h1.trans hBv.symm)
      rw [Equiv.swap_apply_right, sweepWinding, if_neg hA, if_pos hAv, if_neg h0, if_pos h1,
        if_neg (by omega)]
      push_cast
      ring
    · have := c.isLt
      rw [hswap c h0 h1, sweepWinding, if_neg h1, if_neg h0, if_neg h1, if_neg h0,
        if_neg (by omega)]
      push_cast
      ring
  · intro θ hθ c c' hlt
    have hθ' := abs_le.1 hθ
    have h8 : Real.pi / (8 * d) ≤ Real.pi / 8 :=
      div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
    have hw4 : Real.pi / (8 * d) = 4 * w := by rw [hwdef]; field_simp; ring
    have hdiv : |θ / d| ≤ |θ| := by
      rw [abs_div, abs_of_pos hd0]; exact div_le_self (abs_nonneg θ) hd
    obtain ⟨eA, eB, eAB, eo⟩ : |u A θ| ≤ 4 * w ∧ |u B θ - 2 * Real.pi| ≤ 4 * w ∧
        u B θ - 2 * Real.pi < u A θ ∧ ∀ c, c ≠ A → c ≠ B → u c θ = sweepY d c θ := by
      rw [hu A hA, huB, add_sub_cancel_right]
      rcases le_or_gt θ (-w) with h1 | h1
      · have f := fun k => (hleft k θ (by linarith) (by linarith)).1
        rw [f A, f B, (sweepY_zero_last θ).1, (sweepY_zero_last θ).2]
        refine ⟨?_, by linarith, ?_, fun c _ hcB => ?_⟩
        · rw [neg_mul, one_div_mul_eq_div, abs_neg]; linarith
        · rw [neg_mul, one_div_mul_eq_div, lt_neg]
          have : θ / d < 0 := div_neg_of_neg_of_pos (by linarith) hd0
          linarith
        · rw [hu c fun h => hcB (Fin.ext (h.trans hBv.symm)), f]
      rcases lt_or_ge θ w with h2 | h2
      · obtain ⟨f1, f2, f3, f4, -⟩ := hwin θ (by rw [sub_zero, abs_lt]; constructor <;> linarith)
          ⟨by linarith, by linarith⟩
        rw [hA0, sub_zero] at f3 f4
        have hb : 2 * (|-(1 / d : ℝ)| + |(1 : ℝ)|) * w ≤ 4 * w := by
          have : (1 : ℝ) / d ≤ 1 := by rw [div_le_one hd0]; exact hd
          rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / d), abs_one]
          nlinarith
        exact ⟨f3.trans hb, f4.trans hb, f2, fun c hcA hcB => by
          rw [hu c fun h => hcB (Fin.ext (h.trans hBv.symm)), (f1 c hcA hcB).1]⟩
      · have f := fun k => (hright k θ (by linarith) (by linarith)).1
        rw [f A, f B, Equiv.swap_apply_left, Equiv.swap_apply_right, (sweepY_zero_last θ).1,
          (sweepY_zero_last θ).2]
        refine ⟨by linarith, ?_, ?_, fun c hcA hcB => ?_⟩
        · rw [neg_mul, one_div_mul_eq_div, abs_neg]; linarith
        · rw [neg_mul, one_div_mul_eq_div]
          have : 0 < θ / d := div_pos (by linarith) hd0
          linarith
        · rw [hu c fun h => hcB (Fin.ext (h.trans hBv.symm)), f,
            Equiv.swap_apply_of_ne_of_ne hcA hcB]
    refine mem_Ioo_of_near (u := fun c => u c θ) (η := 4 * w) ?_ (fun c => ?_) eAB hlt
    · rw [← hw4, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hπ hd0]
    by_cases h0 : c = A
    · subst h0; rwa [hAv, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    by_cases h1 : c = B
    · subst h1; rwa [hBv, mul_div_cancel_right₀ _ hd0.ne']
    rw [eo c h0 h1, sweepY_eq, if_neg fun h => h1 (Fin.ext (h.trans hBv.symm)),
      show (2 * Real.pi * c.val - θ) / d - 2 * Real.pi * c.val / d = -(θ / d) by ring, abs_neg]
    linarith
  · intro θ hθ c
    obtain ⟨f1, f2⟩ := hright c θ (by linarith [hθ.1]) (by linarith [hθ.2])
    simp only [u]
    rw [f1, f2, sweepY_eq, sweepH_eq]
    by_cases h0 : c.val = 0
    · obtain rfl : c = A := Fin.ext (h0.trans hAv.symm)
      rw [Equiv.swap_apply_left, if_pos hBv, if_pos hBv, if_neg hA, if_pos h0, if_pos h0]
      simp [L]
    by_cases h1 : c.val = d
    · obtain rfl : c = B := Fin.ext (h1.trans hBv.symm)
      rw [Equiv.swap_apply_right, if_neg hA, if_neg hA, if_pos h1, if_neg h0, if_neg h0, hAv,
        hBv]
      refine ⟨?_, rfl⟩
      field_simp
      push_cast
      ring
    · rw [hswap c h0 h1, if_neg h1, if_neg h1, if_neg h1, if_neg h0, if_neg h0]
      simp

end Homfly.TorusLoop
