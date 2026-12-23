/-
The raised and tilted strands of a crossing are disjoint.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Scale

/-!
# The raised strands of a crossing

At a crossing at a small scale the strands with hills up or down and tilted cross-sections form
a loop with a good width and tilts, so both give families of bands.

## Main results

* `Homfly.TorusLoop.CrossingScale.isLoop`, `Homfly.TorusLoop.CrossingScale.isWidth`,
  `Homfly.TorusLoop.CrossingScale.isTilt`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein Set
open scoped ContDiff

variable {n : ℕ}

namespace CrossingScale

variable {π : Equiv.Perm (Fin n)} {m : Fin n → ℤ} {y h : Fin n → ℝ → ℝ}
  (C : CrossingScale π m y h) {κ : ℝ}

/-- The straight strands in the window. -/
theorem line (θ : ℝ) (hθ : |θ - C.θ₀| ≤ 5 * C.R * C.c) {k : Fin n}
    (hk : k = C.a ∨ k = C.b) :
    |y k θ - C.Y₀| ≤ (|C.p| + |C.q|) * |θ - C.θ₀| := by
  rcases hk with rfl | rfl
  · rw [C.line_a θ hθ, add_sub_cancel_left, abs_mul]
    nlinarith [abs_nonneg C.q, abs_nonneg (θ - C.θ₀)]
  · rw [C.line_b θ hθ, add_sub_cancel_left, abs_mul]
    nlinarith [abs_nonneg C.p, abs_nonneg (θ - C.θ₀)]

/-- The crossing strands stay in the free heights. -/
theorem abs_heightFun_le (hκ : |κ| = 1) {θ : ℝ} (hθ : |θ - C.θ₀| ≤ 5 * C.R * C.c) {k : Fin n}
    (hk : k = C.a ∨ k = C.b) : |C.heightFun κ k θ - C.H₀| ≤ C.B := by
  obtain ⟨w0, w1⟩ := plateau_mem (2 * C.R) (C.coord θ)
  have hs : C.sgn k * C.sgn k = 1 ∧ |C.sgn k| = 1 := by
    rcases hk with rfl | rfl
    · simp [C.sgn_a]
    · simp [C.sgn_b]
  have hh : |h k θ - C.H₀| ≤ C.B := by
    rcases hk with rfl | rfl
    exacts [(C.bound θ hθ).1, (C.bound θ hθ).2]
  have hhill : |κ * C.sgn k * C.μ * hill (C.coord θ)| ≤ C.B := by
    rw [abs_mul, abs_mul, abs_mul, hκ, hs.2, abs_of_pos C.pos_height,
      abs_of_nonneg (hill_nonneg _)]
    nlinarith [hill_le_one (C.coord θ), hill_nonneg (C.coord θ), C.pos_height, C.bound_height]
  have e : C.heightFun κ k θ - C.H₀ = (1 - plateau (2 * C.R) (C.coord θ)) * (h k θ - C.H₀) +
      plateau (2 * C.R) (C.coord θ) * (κ * C.sgn k * C.μ * hill (C.coord θ)) := by
    rw [heightFun, hs.1]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 w1), abs_of_nonneg w0]
  nlinarith

/-- On the other strands nothing is changed. -/
theorem other_eq {k : Fin n} (ha : k ≠ C.a) (hb : k ≠ C.b) (θ : ℝ) :
    C.tiltFun k θ = 0 ∧ C.heightFun κ k θ = h k θ := by
  simp [tiltFun, heightFun, C.sgn_other ha hb]

/-- A crossing strand does not meet the other strands. -/
theorem ne_other (hκ : |κ| = 1) {k k' : Fin n} (hk : k = C.a ∨ k = C.b) (ha : k' ≠ C.a)
    (hb : k' ≠ C.b) {θ θ' ψ t t' : ℝ} (hθ : |θ - C.θ₀| ≤ 5 * C.R * C.c)
    (hθ' : |θ' - C.θ₀| ≤ 5 * C.R * C.c) (hψ : θ' = ψ)
    (hψ' : |ψ - C.θ₀| ≤ 4 * C.R * C.c + C.c) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (he : Circle.exp (y k ψ + C.ε * t) = Circle.exp (y k' ψ + C.ε * t'))
    (hz : C.heightFun κ k θ = C.heightFun κ k' θ') : False := by
  subst hψ
  have hε := C.ε_le
  have hε0 := C.ε_pos
  have h1 := C.line θ' hθ' hk
  have hτ : |y k θ' - C.Y₀ + (C.ε * t - C.ε * t')| ≤
      (|C.p| + |C.q| + 1) * (5 * C.R * C.c) := by
    refine (abs_add_le _ _).trans ?_
    have h2 : |C.ε * t - C.ε * t'| ≤ C.ε * 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hε0]
      refine mul_le_mul_of_nonneg_left ?_ hε0.le
      rw [abs_le] at ht ht' ⊢
      constructor <;> linarith
    have hR := C.radius
    have hc := C.pos
    nlinarith [mul_le_mul_of_nonneg_left hψ' (add_nonneg (abs_nonneg C.p) (abs_nonneg C.q)),
      mul_nonneg (add_nonneg (abs_nonneg C.p) (abs_nonneg C.q))
        (mul_nonneg hc.le (show 0 ≤ C.R - 2 by linarith)), mul_pos C.R_pos hc]
  have he' : Circle.exp (y k' θ') =
      Circle.exp (C.Y₀ + (y k θ' - C.Y₀ + (C.ε * t - C.ε * t'))) := by
    rw [show C.Y₀ + (y k θ' - C.Y₀ + (C.ε * t - C.ε * t')) =
      y k θ' + C.ε * t - C.ε * t' by ring, Circle.exp_sub, he, ← Circle.exp_sub,
      add_sub_cancel_right]
  have h3 := C.clear k' ha hb θ' _ hθ' hτ he'
  rw [(C.other_eq (κ := κ) ha hb θ').2] at hz
  rw [← hz] at h3
  linarith [C.abs_heightFun_le hκ hθ hk]

/-- The two crossing strands do not meet each other. -/
theorem ne_pair (hκ : |κ| = 1) {θ θ' ψ t t' : ℝ} (hθ : |θ - ψ| ≤ C.c / 4)
    (hθ' : |θ' - ψ| ≤ C.c / 4) (hψ : |ψ - C.θ₀| ≤ 5 * C.R * C.c) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (he : Circle.exp (y C.a ψ + C.ε * t) = Circle.exp (y C.b ψ + C.ε * t'))
    (hz : C.heightFun κ C.a θ = C.heightFun κ C.b θ') : False := by
  have hε := C.ε_le
  have hε0 := C.ε_pos
  have hc := C.pos
  have hR := C.radius
  have ha := C.line ψ hψ (Or.inl rfl : C.a = C.a ∨ C.a = C.b)
  have hb := C.line ψ hψ (Or.inr rfl : C.b = C.a ∨ C.b = C.b)
  have hs := C.small
  have hpq0 : 0 ≤ |C.p| + |C.q| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hin := mul_le_mul_of_nonneg_left hψ hpq0
  have h12 : C.c * (|C.p| + |C.q|) ≤ (|C.p| + |C.q|) * (5 * C.R * C.c) := by nlinarith
  have h5 : (|C.p| + |C.q|) * (5 * C.R * C.c) < 1 / 4 := by nlinarith
  have t1 : |C.ε * t| ≤ C.ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith
  have t2 : |C.ε * t'| ≤ C.ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith
  have hreal := eq_of_exp_eq he (by
    rw [abs_lt]
    rw [abs_le] at ha hb t1 t2
    constructor <;> linarith [Real.two_le_pi])
  rw [C.line_a ψ hψ, C.line_b ψ hψ] at hreal
  have hu : |ψ - C.θ₀| ≤ C.c / 2 := by
    have h1 : (C.q - C.p) * (ψ - C.θ₀) = C.ε * t - C.ε * t' := by linarith
    have h2 : (C.q - C.p) * |ψ - C.θ₀| ≤ 2 * C.ε := by
      rw [← abs_of_pos (sub_pos.2 C.slope), ← abs_mul, h1]
      exact (abs_sub _ _).trans (by linarith)
    rw [show 2 * C.ε = (C.q - C.p) * (C.c / 2) by rw [ε]; ring] at h2
    exact le_of_mul_le_mul_left h2 (sub_pos.2 C.slope)
  have key : ∀ x, |x - ψ| ≤ C.c / 4 → |C.coord x| < 1 := fun x hx => by
    rw [C.abs_coord, div_lt_one hc]
    linarith [abs_sub_le x ψ C.θ₀]
  have hpl : ∀ x, |C.coord x| < 1 → plateau (2 * C.R) (C.coord x) = 1 := fun x hx =>
    plateau_eq_one (by linarith)
  rw [heightFun, heightFun, hpl _ (key θ hθ), hpl _ (key θ' hθ'), C.sgn_a, C.sgn_b] at hz
  have e1 := hill_pos_iff.2 (key θ hθ)
  have e2 := hill_pos_iff.2 (key θ' hθ')
  have hz' : κ * (C.μ * (hill (C.coord θ) + hill (C.coord θ'))) = 0 := by linarith
  rcases mul_eq_zero.1 hz' with e | e
  · simp [e] at hκ
  · nlinarith [C.pos_height]

/-- Cross-sections which meet near the crossing belong to one strand. -/
theorem sep_near (hκ : |κ| = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k k' : Fin n} {θ θ' t t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hnear : |θ - C.θ₀| ≤ 4 * C.R * C.c)
    (hψ : θ + u * C.tilt k θ * t = θ' + u * C.tilt k' θ' * t')
    (he : Circle.exp (y k (θ + u * C.tilt k θ * t) + C.ε * t) =
      Circle.exp (y k' (θ + u * C.tilt k θ * t) + C.ε * t'))
    (hz : C.height κ k θ = C.height κ k' θ') : k = k' := by
  have hc := C.pos
  have hR := C.radius
  have hw := C.window_lt
  have hcR : C.c ≤ C.R * C.c := le_mul_of_one_le_left hc.le (by linarith)
  have hsmall : ∀ j x r, |r| ≤ (1 : ℝ) → |x + u * C.tilt j x * r - x| ≤ C.c / 4 :=
      fun j x r hr => by
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg hu.1]
    calc u * |C.tilt j x| * |r| ≤ 1 * (C.c / 4) * 1 := by
          refine mul_le_mul (mul_le_mul hu.2 (C.abs_tilt_le j x) (abs_nonneg _) zero_le_one) hr
            (abs_nonneg _) (by linarith)
      _ = C.c / 4 := by ring
  set ψ := θ + u * C.tilt k θ * t with hψdef
  have d1 : |ψ - θ| ≤ C.c / 4 := hsmall k θ t ht
  have d2 : |ψ - θ'| ≤ C.c / 4 := by rw [hψ]; exact hsmall k' θ' t' ht'
  have hθ5 : |θ - C.θ₀| ≤ 5 * C.R * C.c := by linarith [mul_nonneg C.R_pos.le hc.le]
  have hψ5 : |ψ - C.θ₀| ≤ 5 * C.R * C.c := by linarith [abs_sub_le ψ θ C.θ₀]
  have hθ'5 : |θ' - C.θ₀| ≤ 5 * C.R * C.c := by
    linarith [abs_sub_le θ' ψ C.θ₀, abs_sub_le ψ θ C.θ₀, abs_sub_comm θ' ψ]
  have hψ4 : |ψ - C.θ₀| ≤ 4 * C.R * C.c + C.c := by linarith [abs_sub_le ψ θ C.θ₀]
  have f1 := C.turn_eq κ k (C.mem_turn (θ := θ) (by linarith))
  have f2 := C.turn_eq κ k' (C.mem_turn (θ := θ') (by linarith))
  rw [f1.2, f2.2] at hz
  by_cases hkk : k = k'
  · exact hkk
  exfalso
  have hθψ : |θ - ψ| ≤ C.c / 4 := (abs_sub_comm _ _).trans_le d1
  have hθ'ψ : |θ' - ψ| ≤ C.c / 4 := (abs_sub_comm _ _).trans_le d2
  by_cases hk : k = C.a ∨ k = C.b
  · by_cases hk' : k' = C.a ∨ k' = C.b
    · rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
      · exact hkk rfl
      · exact C.ne_pair hκ hθψ hθ'ψ hψ5 ht ht' he hz
      · exact C.ne_pair hκ hθ'ψ hθψ hψ5 ht' ht he.symm hz.symm
      · exact hkk rfl
    · rw [not_or] at hk'
      refine C.ne_other hκ hk hk'.1 hk'.2 hθ5 hθ'5 ?_ hψ4 ht ht' he hz
      rw [hψ, f2.1, (C.other_eq (κ := κ) hk'.1 hk'.2 θ').1, mul_zero, zero_mul, add_zero]
  · rw [not_or] at hk
    have hθeq : θ = ψ := by
      rw [hψdef, f1.1, (C.other_eq (κ := κ) hk.1 hk.2 θ).1, mul_zero, zero_mul, add_zero]
    by_cases hk' : k' = C.a ∨ k' = C.b
    · exact C.ne_other hκ hk' hk.1 hk.2 hθ'5 hθ5 hθeq hψ4 ht' ht he.symm hz.symm
    · rw [not_or] at hk'
      have hθ'eq : θ' = ψ := by
        rw [hψ, f2.1, (C.other_eq (κ := κ) hk'.1 hk'.2 θ').1, mul_zero, zero_mul, add_zero]
      rw [(C.other_eq (κ := κ) hk.1 hk.2 θ).2, (C.other_eq (κ := κ) hk'.1 hk'.2 θ').2,
        hθeq, hθ'eq] at hz
      refine hkk (C.width.2.2 ψ k k' (C.ε * t - C.ε * t') hz ?_ ?_)
      · rw [← mul_sub, abs_mul, abs_of_pos C.ε_pos, mul_comm 2 (C.c * (C.q - C.p) / 4)]
        refine mul_le_mul_of_nonneg_left ?_ C.ε_pos.le
        rw [abs_le] at ht ht' ⊢
        constructor <;> linarith
      · rw [← add_sub_assoc, Circle.exp_sub, he, ← Circle.exp_sub, add_sub_cancel_right]

/-- Far from the crossing the cross-sections are not tilted and the heights are those of the
loop. -/
theorem eq_of_far (κ : ℝ) (k : Fin n) {θ : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi))
    (hfar : 4 * C.R * C.c ≤ |θ - C.θ₀|) : C.tilt k θ = 0 ∧ C.height κ k θ = h k θ := by
  rw [(C.turn_eq κ k hθ).1, (C.turn_eq κ k hθ).2]
  exact C.fun_eq_of_far κ k hfar

/-- Cross-sections which meet belong to one strand. -/
theorem sep (hκ : |κ| = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k k' : Fin n) (θ θ' t t' : ℝ)
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hψ : θ + u * C.tilt k θ * t = θ' + u * C.tilt k' θ' * t')
    (he : Circle.exp (y k (θ + u * C.tilt k θ * t) + C.ε * t) =
      Circle.exp (y k' (θ + u * C.tilt k θ * t) + C.ε * t'))
    (hz : C.height κ k θ = C.height κ k' θ') : k = k' := by
  have hT := shift_zpow (f := C.tilt) C.tilt_add_two_pi
  have hH := shift_zpow (f := C.height κ) (C.height_add_two_pi κ)
  have hE : ∀ (j : ℤ) i x r, Circle.exp (y i (x + j * (2 * Real.pi)) + r) =
      Circle.exp (y ((π ^ j) i) x + r) := fun j i x r => by
    rw [Circle.exp_add, (add_turns C.loop i x j).1, ← Circle.exp_add]
  obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn C.σ θ
  obtain ⟨j', θ₁', hθ₁', rfl⟩ := exists_turn C.σ θ'
  simp only [hT, hH] at hψ he hz
  rw [add_right_comm θ₁, hE, hE] at he
  by_cases hnear : |θ₁ - C.θ₀| ≤ 4 * C.R * C.c
  · have e := C.sep_near hκ hu ht ht' hnear
      (θ' := θ₁' + (j' - j : ℤ) * (2 * Real.pi)) (k' := (π ^ j) k') ?_ he ?_
    · exact (π ^ j).injective e
    · rw [hT, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      push_cast
      linarith
    · rw [hH, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      exact hz
  by_cases hnear' : |θ₁' - C.θ₀| ≤ 4 * C.R * C.c
  · have e := C.sep_near hκ hu (k := (π ^ j') k') ht' ht hnear'
      (θ' := θ₁ + (j - j' : ℤ) * (2 * Real.pi)) (k' := (π ^ j') k) ?_ ?_ ?_
    · exact ((π ^ j').injective e).symm
    · rw [hT, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      push_cast
      linarith
    · rw [← hE j' k', ← hE j' k, show θ₁' + u * C.tilt ((π ^ j') k') θ₁' * t' + j' * (2 * Real.pi) =
        θ₁ + u * C.tilt ((π ^ j) k) θ₁ * t + j * (2 * Real.pi) by linarith, hE, hE]
      exact he.symm
    · rw [hH, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      exact hz.symm
  obtain ⟨s1, g1⟩ := C.eq_of_far κ ((π ^ j) k) hθ₁ (le_of_not_ge hnear)
  obtain ⟨s2, g2⟩ := C.eq_of_far κ ((π ^ j') k') hθ₁' (le_of_not_ge hnear')
  simp only [s1, s2, g1, g2, mul_zero, zero_mul, add_zero] at hψ he hz
  have hjj : j = j' := by
    have hlt : |((j - j' : ℤ) : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₁'.1, hθ₁'.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos,
      ← Int.cast_abs] at hlt
    have := Int.abs_lt_one_iff.1 (show |j - j'| < 1 by exact_mod_cast hlt)
    omega
  subst hjj
  obtain rfl : θ₁ = θ₁' := by linarith
  refine (π ^ j).injective (C.width.2.2 θ₁ _ _ (C.ε * t - C.ε * t') hz ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos C.ε_pos, mul_comm 2 (C.c * (C.q - C.p) / 4)]
    refine mul_le_mul_of_nonneg_left ?_ C.ε_pos.le
    rw [abs_le] at ht ht' ⊢
    constructor <;> linarith
  · rw [← add_sub_assoc, Circle.exp_sub, he, ← Circle.exp_sub, add_sub_cancel_right]

/-- The raised strands are a loop. -/
theorem isLoop (hκ : |κ| = 1) : IsLoop π y (C.height κ) where
  contDiff_y := C.loop.contDiff_y
  contDiff_h := C.contDiff_height κ
  inj θ k k' he hz := C.sep hκ (u := 0) (left_mem_Icc.2 zero_le_one) k k' θ θ 0 0 (by simp)
    (by simp) (by simp) (by simpa using he) hz
  shift_y := C.loop.shift_y
  shift_h := C.height_add_two_pi κ

/-- The width is good for the raised strands. -/
theorem isWidth (hκ : |κ| = 1) : IsWidth y (C.height κ) C.ε := by
  refine ⟨C.ε_pos, C.width.2.1, fun θ k k' τ hz hτ he => ?_⟩
  have hε := C.ε_pos
  have hτ' : |τ / (2 * C.ε)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 2 * C.ε by linarith)]
    exact div_le_one_of_le₀ hτ (by linarith)
  refine C.sep hκ (u := 0) (left_mem_Icc.2 zero_le_one) k k' θ θ (τ / (2 * C.ε)) (-(τ / (2 * C.ε)))
    hτ' (by rwa [abs_neg]) (by simp) ?_ hz
  simp only [zero_mul, add_zero]
  rw [show y k θ + C.ε * (τ / (2 * C.ε)) = y k θ + τ - τ / 2 by field_simp; ring,
    show C.ε * -(τ / (2 * C.ε)) = -(τ / 2) by field_simp,
    Circle.exp_sub, he, ← Circle.exp_sub, ← sub_eq_add_neg]

/-- The tilts make bands over the raised strands, at every time of their growth. -/
theorem isTilt (hκ : |κ| = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTilt π y (C.height κ) (fun k θ => u * C.tilt k θ) C.ε where
  pos := C.ε_pos
  lt_one := C.width.2.1
  loop := C.isLoop hκ
  contDiff_s k := contDiff_const.mul (C.contDiff_tilt k)
  deriv_lt k θ := by
    rw [deriv_const_mul_field', abs_mul, abs_of_nonneg hu.1]
    nlinarith [C.abs_deriv_tilt_lt k θ, abs_nonneg (deriv (C.tilt k) θ), hu.2]
  shift_s k θ := by simp only [C.tilt_add_two_pi]
  sep k k' θ θ' t t' ht ht' hψ he hz := C.sep hκ hu k k' θ θ' t t' ht ht' hψ he hz

end CrossingScale

end Homfly.TorusLoop
