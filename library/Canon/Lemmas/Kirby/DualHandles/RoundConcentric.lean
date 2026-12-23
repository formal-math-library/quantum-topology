/-
The inscribed square rounded to a concentric circle in two linear steps.
-/
import Canon.Lemmas.Kirby.DualHandles.RoundSquare
import Canon.Lemmas.Kirby.DualHandles.SquarePoint

/-!
# Rounding a square to a concentric circle

A path around the inscribed square is the square at its piecewise linear angle.  It is moved
linearly to the circle of radius `4/5` at that angle, and then to this circle at a smooth angle.
The intermediate points depend on the angle and the weight only, so scaled copies of the first
step stay disjoint, and the second step keeps the radius nearly constant.

## Main definitions

* `Kirby.DualHandles.arcPt`: the second step.

## Main results

* `Knot.Realises.exists_round_concentric`: the two angles.
-/

open PolyLink Real Kirby.DualHandles
open scoped InnerProductSpace ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- A combination of two nearby points of the circle of radius `4/5`. -/
def arcPt (a φ ψ : ℝ) : R3 :=
  (1 - a) • ((4 / 5 : ℝ) • circlePt φ) + a • ((4 / 5 : ℝ) • circlePt ψ)

/-- The squared radius of such a combination. -/
theorem sq_arcPt (a φ ψ : ℝ) : arcPt a φ ψ 0 ^ 2 + arcPt a φ ψ 1 ^ 2 =
    16 / 25 * ((1 - a) ^ 2 + a ^ 2 + 2 * a * (1 - a) * cos (ψ - φ)) := by
  simp only [arcPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one,
    cos_sub]
  linear_combination (16 / 25 * (1 - a) ^ 2) * sin_sq_add_cos_sq φ +
    (16 / 25 * a ^ 2) * sin_sq_add_cos_sq ψ

/-- The squared radius is nearly constant. -/
theorem sq_arcPt_mem {a φ ψ : ℝ} (ha : a ∈ Set.Icc 0 1) (h : |ψ - φ| ≤ 1 / 40) :
    arcPt a φ ψ 0 ^ 2 + arcPt a φ ψ 1 ^ 2 ∈ Set.Icc (6399 / 10000) (16 / 25 : ℝ) := by
  have h1 := Real.cos_le_one (ψ - φ)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := ψ - φ)
  have h3 : (ψ - φ) ^ 2 ≤ 1 / 1600 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (ψ - φ)]
  have h4 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.2 ha.2)
  have h5 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * a - 1)]
  rw [sq_arcPt]
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_left h2 h4,
      mul_le_mul h5 h3 (sq_nonneg _) (by norm_num)]

/-- The diagonal coordinates of such a combination. -/
theorem abs_add_arcPt_le {a φ ψ : ℝ} (ha : a ∈ Set.Icc 0 1) (h : |ψ - φ| ≤ 1 / 40) :
    |arcPt a φ ψ 0 + arcPt a φ ψ 1| ≤ 142 / 125 ∧ |arcPt a φ ψ 1 - arcPt a φ ψ 0| ≤ 142 / 125 ∧
      (arcPt a φ ψ 0 + arcPt a φ ψ 1 = 0 → 1 ≤ |arcPt a φ ψ 1 - arcPt a φ ψ 0|) := by
  obtain ⟨h1, h2⟩ := sq_arcPt_mem ha h
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (arcPt a φ ψ 1 - arcPt a φ ψ 0)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (arcPt a φ ψ 0 + arcPt a φ ψ 1)]
  · rw [← one_le_sq_iff_one_le_abs]
    nlinarith

end Kirby.DualHandles

namespace Knot.Realises

variable {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- **Rounding to the concentric circle.**  A path around the inscribed square is the square at a
continuous increasing angle `θ₁`.  A smooth angle `θ` stays near it, and both linear steps, to
the circle of radius `4/5` at `θ₁` and on to the circle at `θ`, advance in some direction on every
interval of a fixed length; the second step is injective. -/
theorem exists_round_concentric (h : Realises P B γ q) {i : Fin n}
    (hP : P i = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)]) :
    ∃ θ θ₁ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧ Continuous θ₁ ∧
      (∀ t, θ₁ (t + 2 * π) = θ₁ t + 2 * π) ∧ StrictMono θ₁ ∧
      (∀ t, q i t = squarePt (θ₁ t)) ∧ (∀ t, |θ t - θ₁ t| ≤ 1 / 40) ∧
      ∃ δ, 0 < δ ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
        LocDir (fun t => blendPt a (θ₁ t)) δ ∧ LocDir (fun t => arcPt a (θ₁ t) (θ t)) δ ∧
        ∀ s t, arcPt a (θ₁ s) (θ s) = arcPt a (θ₁ t) (θ t) →
          ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨θ, θ₁, η, c₀, ν, hθs, hθd, hθ2π, hη, hη3, hc₀, hc1, hc2, hθnear, hθrate, hnear, hrep⟩ :=
    h.exists_smooth_angle hP
  have hπ := Real.pi_pos
  have hB := h.breaks i
  -- the angle at a break point is a quarter
  have hvert : ∀ a ∈ B i, ∃ k : ℤ, θ₁ a = k * (π / 2) ∧ q i a = circlePt (θ₁ a) := fun a ha => by
    obtain ⟨a₀, b₀, hg, h1, h2⟩ := hB.exists_gap a
    obtain rfl : a₀ = a := h1.eq_or_lt.resolve_right fun h1 => hg.notMem ha h1 h2
    obtain ⟨u, -, hue, hq, -⟩ := hrep a₀ b₀ hg a₀ le_rfl h2.le
    rw [sub_self, zero_div] at hue
    have hq' : q i a₀ = circlePt (θ₁ a₀) := by rw [hq, hue, edgePt, zero_smul, add_zero]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, circlePt (θ₁ a₀) = circlePt (j * (π / 2)) := by
      have hm := h.apply_mem ha
      rw [hP, hq'] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e | e
      · exact ⟨0, by simpa using e⟩
      · exact ⟨1, by simpa using e⟩
      · exact ⟨2, by rw [e]; push_cast; ring_nf⟩
      · exact ⟨3, by rw [e]; push_cast; ring_nf⟩
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (show cos (θ₁ a₀) = cos (j * (π / 2)) by simpa using congrArg (fun p : R3 => p 0) hj)
      (show sin (θ₁ a₀) = sin (j * (π / 2)) by simpa using congrArg (fun p : R3 => p 1) hj))
    exact ⟨j + 4 * m, by push_cast; linear_combination hm, hq'⟩
  have hsquare : ∀ t, q i t = squarePt (θ₁ t) := fun t => by
    obtain ⟨a, b, hg, h1, h2⟩ := hB.exists_gap t
    obtain ⟨u, hu, -, e1, e2⟩ := hrep a b hg t h1 h2.le
    obtain ⟨k, hk, -⟩ := hvert a hg.1
    rw [e1, e2, hk, squarePt_quarter k hu]
  -- once around
  have hper : ∀ t, θ₁ (t + 2 * π) = θ₁ t + 2 * π := by
    have hb : ∀ a ∈ B i, θ₁ (a + 2 * π) = θ₁ a + 2 * π := fun a ha => by
      obtain ⟨k, hk, e⟩ := hvert a ha
      obtain ⟨k', hk', e'⟩ := hvert _ (hB.add_mem a ha)
      rw [h.periodic i a, e] at e'
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
        (show cos (θ₁ (a + 2 * π)) = cos (θ₁ a) by
          simpa using (congrArg (fun p : R3 => p 0) e').symm)
        (show sin (θ₁ (a + 2 * π)) = sin (θ₁ a) by
          simpa using (congrArg (fun p : R3 => p 1) e').symm))
      have h1 := abs_le.1 (hθnear a)
      have h2 := abs_le.1 (hθnear (a + 2 * π))
      rw [hθ2π] at h2
      have h3 : ((m : ℝ) - 1) * (2 * π) ∈ Set.Ioo (-(2 * π)) (2 * π) :=
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      obtain rfl : m = 1 := by
        have h4 : -1 < (m : ℝ) - 1 ∧ (m : ℝ) - 1 < 1 :=
          ⟨by nlinarith [h3.1], by nlinarith [h3.2]⟩
        have h5 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
        have h6 : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_lt.1 h5
        have := Int.cast_lt.1 h6
        omega
      push_cast at hm
      linarith
    intro t
    obtain ⟨a, b, hg, h1, h2⟩ := hB.exists_gap t
    have hg' := hg.shift hB 1
    push_cast at hg'
    rw [one_mul] at hg'
    obtain ⟨u, -, hu, -, e⟩ := hrep a b hg t h1 h2.le
    obtain ⟨u', -, hu', -, e'⟩ := hrep _ _ hg' (t + 2 * π) (by linarith) (by linarith)
    rw [e', e, hb a hg.1, hu', hu, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    ring
  -- on one gap
  have hgapEq : ∀ x y, x ≤ y → Set.Ioo x y ∩ B i = ∅ → ∃ α ux uy, ux ∈ Set.Icc (0 : ℝ) 1 ∧
      (y - x) / 8 ≤ uy - ux ∧ q i x = edgePt α ux ∧ q i y = edgePt α uy ∧
      θ₁ x = α + ux * (π / 2) ∧ θ₁ y = α + uy * (π / 2) := by
    intro x y hxy hfree
    obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := hB.exists_gap_of_inter_eq_empty hfree
    obtain ⟨ux, hux, huxe, hqx, hθx⟩ := hrep a₀ b₀ hg x ha₀ (hxy.trans hb₀)
    obtain ⟨uy, -, huye, hqy, hθy⟩ := hrep a₀ b₀ hg y (ha₀.trans hxy) hb₀
    refine ⟨_, ux, uy, hux, ?_, hqx, hqy, hθx, hθy⟩
    rw [huxe, huye, ← sub_div, show y - a₀ - (x - a₀) = y - x by ring]
    exact div_le_div_of_nonneg_left (by linarith) (sub_pos.2 hg.2.2.1)
      (by linarith [hg.le_two_pi hB, Real.pi_le_four])
  have hcont : Continuous θ₁ := by
    refine IsPLPath.continuous (B := B i) (γ := γ) ⟨hB.gap, fun a b hab hfree x hx => ?_⟩ hB.pos
    obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := hB.exists_gap_of_inter_eq_empty hfree
    obtain ⟨ua, -, hua, -, eA⟩ := hrep a₀ b₀ hg a ha₀ (hab.le.trans hb₀)
    obtain ⟨ub, -, hub, -, eB⟩ := hrep a₀ b₀ hg b (ha₀.trans hab.le) hb₀
    obtain ⟨ux, -, hux, -, eX⟩ := hrep a₀ b₀ hg x (ha₀.trans hx.1) (hx.2.trans hb₀)
    rw [eX, eA, eB, hua, hub, hux, smul_eq_mul]
    have := (sub_pos.2 hg.2.2.1).ne'
    have := (sub_pos.2 hab).ne'
    field_simp
    ring
  have hstep : ∀ x y, x ≤ y → Set.Ioo x y ∩ B i = ∅ → (y - x) / 8 ≤ θ₁ y - θ₁ x :=
    fun x y hxy hfree => by
      obtain ⟨α, ux, uy, -, hd, -, -, e, e'⟩ := hgapEq x y hxy hfree
      rw [e, e']
      nlinarith [Real.two_le_pi]
  have hrate₁ : ∀ x y, x ≤ y → (y - x) / 8 ≤ θ₁ y - θ₁ x := fun x y hxy => by
    have hmono : MonoRate θ₁ 1 (1 / 8) x y := by
      refine monoRate_of_local hcont fun z _ _ => ?_
      obtain ⟨a, b, hg, h1, h2⟩ := hB.exists_gap z
      refine ⟨b - z, by linarith, fun w hzw hw => ?_⟩
      rw [show ⟪θ₁ w - θ₁ z, (1 : ℝ)⟫_ℝ = θ₁ w - θ₁ z by simp, one_div_mul_eq_div]
      refine hstep z w hzw (Set.eq_empty_of_subset_empty ?_)
      rw [← hg.2.2.2]
      exact Set.inter_subset_inter_left _ (Set.Ioo_subset_Ioo h1 (by linarith))
    have := hmono x y le_rfl hxy le_rfl
    rw [show ⟪θ₁ y - θ₁ x, (1 : ℝ)⟫_ℝ = θ₁ y - θ₁ x by simp] at this
    linarith
  have hstrict : StrictMono θ₁ := fun x y hxy => by linarith [hrate₁ x y hxy.le]
  refine ⟨θ, θ₁, hθs, hθd, hθ2π, hcont, hper, hstrict, hsquare, hθnear, η / 2, half_pos hη,
    fun a ha => ⟨?_, ?_⟩⟩
  · -- the first step
    have hG : ∀ t, blendPt a (θ₁ t) = (1 - a) • q i t + a • ((4 / 5 : ℝ) • circlePt (θ₁ t)) :=
      fun t => by rw [blendPt, ← hsquare, smul_smul, mul_comm a]
    have hedge : ∀ s x y, |x - s| < η → |y - s| < η → x ≤ y → Set.Ioo x y ∩ B i = ∅ →
        1 / 200 * (y - x) ≤
          cross2 (blendPt a (θ₁ s)) (blendPt a (θ₁ y) - blendPt a (θ₁ x)) := by
      intro s x y hxs hys hxy hfree
      obtain ⟨α, ux, uy, hux, hdu, hqx, hqy, hθx, hθy⟩ := hgapEq x y hxy hfree
      obtain ⟨αs, us, hus, hqs, hθs₁⟩ : ∃ α, ∃ u ∈ Set.Icc (0 : ℝ) 1,
          q i s = edgePt α u ∧ θ₁ s = α + u * (π / 2) := by
        obtain ⟨a₁, b₁, hg, h1, h2⟩ := hB.exists_gap s
        obtain ⟨u, hu, -, e1, e2⟩ := hrep a₁ b₁ hg s h1 h2.le
        exact ⟨_, u, hu, e1, e2⟩
      obtain ⟨e3, d3⟩ := hnear x s (by rwa [abs_sub_comm])
      have hdu0 : 0 ≤ uy - ux := le_trans (by linarith) hdu
      have hlin : ∀ p : R3, cross2 p (q i y - q i x) = (uy - ux) * cross2 p (edgeDir α) :=
        fun p => by
          rw [hqx, hqy]
          simp only [cross2, edgePt, edgeDir, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring
      have k1 : 9 / 10 ≤ cross2 (q i s) (edgeDir α) := by
        have := cross2_edgeDir_ge α (q i x) (q i s)
        rw [hqx, cross2_edgePt_edgeDir, ← hqx] at this
        linarith
      have k2 : 9 / 10 ≤ cross2 (circlePt (θ₁ s)) (edgeDir α) := by
        have := le_cross2_circlePt_edgeDir α (θ₁ s) hux
        rw [← hθx] at this
        linarith
      have hψ : ∀ ψ ∈ Set.Icc (θ₁ x) (θ₁ y), |ψ - θ₁ s| ≤ 1 / 20 := fun ψ hψ => by
        have e5 := abs_le.1 e3
        have e4 := abs_le.1 (hnear s y hys).1
        rw [abs_le]
        constructor <;> linarith [hψ.1, hψ.2]
      have hθxy := hrate₁ x y hxy
      have k3 : 2 / 5 * (θ₁ y - θ₁ x) ≤ cross2 (q i s) (circlePt (θ₁ y) - circlePt (θ₁ x)) :=
        mul_sub_le_cross2_circlePt _ (by linarith) fun ψ hψ' => by
          have := le_dot2_edgePt αs ψ hus
          rw [← hqs, ← hθs₁] at this
          linarith [hψ ψ hψ']
      have k4 : 2 / 5 * (θ₁ y - θ₁ x) ≤
          cross2 (circlePt (θ₁ s)) (circlePt (θ₁ y) - circlePt (θ₁ x)) :=
        mul_sub_le_cross2_circlePt_circlePt (by linarith) fun ψ hψ' => by linarith [hψ ψ hψ']
      have k1' := mul_le_mul_of_nonneg_left k1 hdu0
      have k2' := mul_le_mul_of_nonneg_left k2 hdu0
      have s1 : ∀ p u v : R3, cross2 p ((4 / 5 : ℝ) • u - (4 / 5 : ℝ) • v) =
          4 / 5 * cross2 p (u - v) := fun p u v => by
        simp only [cross2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have s2 : ∀ p u : R3, cross2 ((4 / 5 : ℝ) • p) u = 4 / 5 * cross2 p u := fun p u => by
        simp only [cross2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hG, hG, hG]
      have := le_cross2_segment (c₀ := 1 / 100) (d := y - x) ha
        (p := q i s) (c := (4 / 5 : ℝ) • circlePt (θ₁ s)) (x := q i x) (y := q i y)
        (u := (4 / 5 : ℝ) • circlePt (θ₁ x)) (v := (4 / 5 : ℝ) • circlePt (θ₁ y))
        (mul_nonneg (by norm_num) (sub_nonneg.2 hxy)) (by rw [hlin]; linarith)
        (by rw [s1, s2, hlin]; linarith) (by rw [s1, s2]; linarith)
      linarith
    intro s
    refine ⟨quarterTurn (blendPt a (θ₁ s)), 1 / 200, by norm_num, fun x y hx hxy hy => ?_⟩
    rw [inner_quarterTurn]
    have hxs : |x - s| < η := by rw [abs_lt]; constructor <;> linarith
    have hys : |y - s| < η := by rw [abs_lt]; constructor <;> linarith
    suffices hh : 1 / 200 * (y - x) ≤
        cross2 (blendPt a (θ₁ s)) (blendPt a (θ₁ y) - blendPt a (θ₁ x)) by
      simpa [cross2] using hh
    by_cases hfree : Set.Ioo x y ∩ B i = ∅
    · exact hedge s x y hxs hys hxy hfree
    · obtain ⟨c, _, hxc, hcy, h1, h2⟩ := (h.pl i).exists_split (by linarith) hfree
      have hcs : |c - s| < η := by rw [abs_lt] at hxs hys ⊢; constructor <;> linarith
      have e1 := hedge s x c hxs hcs hxc.le h1
      have e2 := hedge s c y hcs hys hcy.le h2
      have e : cross2 (blendPt a (θ₁ s)) (blendPt a (θ₁ y) - blendPt a (θ₁ x)) =
          cross2 (blendPt a (θ₁ s)) (blendPt a (θ₁ c) - blendPt a (θ₁ x)) +
            cross2 (blendPt a (θ₁ s)) (blendPt a (θ₁ y) - blendPt a (θ₁ c)) := by
        simp only [cross2, PiLp.sub_apply]
        ring
      linarith
  -- the second step
  set G : ℝ → R3 := fun t => arcPt a (θ₁ t) (θ t) with hG
  set c := min (1 / 100) (ν / 4) with hc
  have hν : 0 < ν := by linarith
  have hcpos : 0 < c := lt_min (by norm_num) (by linarith)
  have hrate : ∀ s x y, |x - s| < η → |y - s| < η → x ≤ y →
      c / 2 * (y - x) ≤ cross2 (G s) (G y - G x) := by
    intro s x y hxs hys hxy
    have e1 := abs_le.1 (hnear s x hxs).1
    have e2 := abs_le.1 (hnear s y hys).1
    have n0 := abs_le.1 (hθnear s)
    have n1 := abs_le.1 (hθnear x)
    have n2 := abs_le.1 (hθnear y)
    have key : ∀ f : ℝ → ℝ, (f = θ₁ ∨ f = θ) → ∀ g : ℝ → ℝ, (g = θ₁ ∨ g = θ) →
        2 / 5 * (f y - f x) ≤ cross2 (circlePt (g s)) (circlePt (f y) - circlePt (f x)) := by
      intro f hf g hg
      have hle : f x ≤ f y := by
        rcases hf with rfl | rfl
        · linarith [hrate₁ x y hxy]
        · nlinarith [hθrate x y hxy]
      refine mul_sub_le_cross2_circlePt_circlePt hle fun ψ hψ => ?_
      rw [abs_le]
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
        constructor <;> linarith [hψ.1, hψ.2]
    have k11 := key θ₁ (Or.inl rfl) θ₁ (Or.inl rfl)
    have k12 := key θ (Or.inr rfl) θ₁ (Or.inl rfl)
    have k21 := key θ₁ (Or.inl rfl) θ (Or.inr rfl)
    have k22 := key θ (Or.inr rfl) θ (Or.inr rfl)
    have hr₁ := hrate₁ x y hxy
    have hr := hθrate x y hxy
    have hd1 := mul_le_mul_of_nonneg_right (hc ▸ min_le_left (1 / 100) (ν / 4) : c ≤ 1 / 100)
      (sub_nonneg.2 hxy)
    have hd2 := mul_le_mul_of_nonneg_right (hc ▸ min_le_right (1 / 100) (ν / 4) : c ≤ ν / 4)
      (sub_nonneg.2 hxy)
    have hνxy : 0 ≤ ν * (y - x) := mul_nonneg hν.le (sub_nonneg.2 hxy)
    have s12 : ∀ p u v : R3, cross2 ((4 / 5 : ℝ) • p) ((4 / 5 : ℝ) • u - (4 / 5 : ℝ) • v) =
        16 / 25 * cross2 p (u - v) := fun p u v => by
      simp only [cross2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [hG, arcPt]
    exact le_cross2_segment ha (mul_nonneg hcpos.le (sub_nonneg.2 hxy))
      (by rw [s12]; linarith) (by rw [s12, s12]; linarith) (by rw [s12]; linarith)
  refine ⟨fun s => ⟨quarterTurn (G s), c / 2, half_pos hcpos, fun x y hx hxy hy => ?_⟩,
    fun s t hst => injective_of_cross2_pos (G := G) ?_ ?_ (fun t => ?_) hθs.continuous hθ2π
      (fun t => ?_) hη (fun x y hxy hy => ?_) hst⟩
  · have := hrate s x y (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith) hxy
    rw [inner_quarterTurn]
    simpa [cross2, hG] using this
  · have hcc : Continuous circlePt := by
      unfold circlePt
      fun_prop
    exact (((hcc.comp hcont).const_smul (4 / 5 : ℝ)).const_smul (1 - a)).add
      (((hcc.comp hθs.continuous).const_smul (4 / 5 : ℝ)).const_smul a)
  · intro t
    simp only [hG, arcPt, hper, hθ2π]
    simp [circlePt]
  · simp [hG, arcPt]
  · have e : dot2 (G t) (circlePt (θ t)) = 4 / 5 * ((1 - a) * cos (θ t - θ₁ t) + a) := by
      simp only [hG, arcPt, dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero,
        circlePt_one, cos_sub]
      linear_combination (4 / 5 * a) * sin_sq_add_cos_sq (θ t)
    rw [e]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ t - θ₁ t)
    have hsq : (θ t - θ₁ t) ^ 2 ≤ 1 / 1600 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (θ t - θ₁ t), hθnear t]
    nlinarith [mul_le_mul_of_nonneg_left hcos (sub_nonneg.2 ha.2), ha.1, ha.2]
  · have k := hrate x x y (by simpa using hη) (by rw [abs_lt]; constructor <;> linarith) hxy.le
    have e : cross2 (G x) (G y - G x) = cross2 (G x) (G y) := by
      simp only [cross2, PiLp.sub_apply]
      ring
    nlinarith [mul_pos (half_pos hcpos) (sub_pos.2 hxy)]

end Knot.Realises

end
