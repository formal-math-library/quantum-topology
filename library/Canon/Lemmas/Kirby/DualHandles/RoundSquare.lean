/-
The inscribed square pushed out to the circle.
-/
import Canon.Lemmas.Kirby.DualHandles.SquareAngle
import Canon.Lemmas.Knot.Mollify
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Rounding the inscribed square

For a path around the square inscribed in the unit circle there is a smooth increasing angle such
that the straight-line homotopy from the path to the circle at this angle consists of injective
curves in the plane `z = 0`, outside the disc of squared radius `9/20`, that advance in some
direction on every short interval.

## Main results

* `Knot.Realises.exists_round_square`: the homotopy.
-/

open PolyLink Real Kirby.DualHandles
open scoped InnerProductSpace ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- The planar cross product is additive and homogeneous in the second point. -/
theorem cross2_add_smul_right (p x y : R3) (c : ℝ) :
    cross2 p (x + c • y) = cross2 p x + c * cross2 p y := by
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The planar cross product of convex combinations, the second argument a combination of
differences. -/
theorem cross2_segment (a : ℝ) (p c x y u v : R3) :
    cross2 ((1 - a) • p + a • c) (((1 - a) • y + a • v) - ((1 - a) • x + a • u)) =
      (1 - a) ^ 2 * cross2 p (y - x) +
        (1 - a) * a * (cross2 p (v - u) + cross2 c (y - x)) + a ^ 2 * cross2 c (v - u) := by
  simp only [cross2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The planar cross product is bounded by the planar norms. -/
theorem sq_cross2_le (p q : R3) :
    cross2 p q ^ 2 ≤ (p 0 ^ 2 + p 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) := by
  unfold cross2
  nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1)]

/-- An edge of the square has squared length two. -/
theorem sq_edgeDir (α : ℝ) : edgeDir α 0 ^ 2 + edgeDir α 1 ^ 2 = 2 := by
  simp only [edgeDir, PiLp.sub_apply, circlePt_zero, circlePt_one, cos_add_pi_div_two,
    sin_add_pi_div_two]
  linear_combination 2 * sin_sq_add_cos_sq α

/-- A small move of a point changes its cross product with an edge little. -/
theorem cross2_edgeDir_ge (α : ℝ) (p p' : R3) :
    cross2 p (edgeDir α) - 2 * ‖p' - p‖ ≤ cross2 p' (edgeDir α) := by
  have hn : ‖edgeDir α‖ ≤ 2 := by
    have h1 : ∀ φ, ‖circlePt φ‖ = 1 := fun φ => by
      rw [EuclideanSpace.norm_eq]
      simp [circlePt, Fin.sum_univ_three, cos_sq_add_sin_sq]
    exact (norm_sub_le _ _).trans (by rw [h1, h1]; norm_num)
  have h := Knot.abs_angular_le (p' - p) (edgeDir α)
  have h2 := mul_le_mul_of_nonneg_left hn (norm_nonneg (p' - p))
  have h3 := (abs_le.1 h).1
  simp only [cross2, PiLp.sub_apply] at *
  linarith

/-- The circle advances against a fixed point by at least a lower bound of the pairing. -/
theorem mul_sub_le_cross2_circlePt (p : R3) {c x y : ℝ} (hxy : x ≤ y)
    (h : ∀ ψ ∈ Set.Icc x y, c ≤ dot2 p (circlePt ψ)) :
    c * (y - x) ≤ cross2 p (circlePt y - circlePt x) := by
  have hd : ∀ ψ, HasDerivAt (fun ψ => cross2 p (circlePt ψ)) (dot2 p (circlePt ψ)) ψ := fun ψ => by
    simp only [cross2, dot2, circlePt_zero, circlePt_one]
    have := ((Real.hasDerivAt_sin ψ).const_mul (p 0)).sub ((Real.hasDerivAt_cos ψ).const_mul (p 1))
    refine this.congr_deriv ?_
    ring
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x y)
    (f := fun ψ => cross2 p (circlePt ψ)) (C := c)
    (fun ψ _ => (hd ψ).continuousAt.continuousWithinAt)
    (fun ψ _ => (hd ψ).differentiableAt.differentiableWithinAt)
    (fun ψ hψ => by
      rw [interior_Icc] at hψ
      rw [(hd ψ).deriv]
      exact h ψ ⟨hψ.1.le, hψ.2.le⟩)
    x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  refine key.trans (le_of_eq ?_)
  simp only [cross2, PiLp.sub_apply]
  ring

/-- The rate of a combination of an edge point and a circle point against a nearby combination. -/
theorem le_cross2_segment {a d c₀ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {p c x y u v : R3}
    (hd : 0 ≤ c₀ * d) (t1 : c₀ * d ≤ cross2 p (y - x))
    (t2 : c₀ * d ≤ cross2 p (v - u) + cross2 c (y - x)) (t3 : c₀ * d ≤ cross2 c (v - u)) :
    c₀ / 2 * d ≤
      cross2 ((1 - a) • p + a • c) (((1 - a) • y + a • v) - ((1 - a) • x + a • u)) := by
  rw [cross2_segment]
  nlinarith [mul_le_mul_of_nonneg_left t1 (sq_nonneg (1 - a)),
    mul_le_mul_of_nonneg_left t2 (mul_nonneg (sub_nonneg.2 ha.2) ha.1),
    mul_le_mul_of_nonneg_left t3 (sq_nonneg a), mul_nonneg hd (sq_nonneg (2 * a - 1))]

/-- The circle advances against one of its nearby points. -/
theorem mul_sub_le_cross2_circlePt_circlePt {φ x y : ℝ} (hxy : x ≤ y)
    (h : ∀ ψ ∈ Set.Icc x y, |ψ - φ| ≤ 1 / 10) :
    2 / 5 * (y - x) ≤ cross2 (circlePt φ) (circlePt y - circlePt x) :=
  mul_sub_le_cross2_circlePt _ hxy fun ψ hψ => by
    have e : dot2 (circlePt φ) (circlePt ψ) = cos (ψ - φ) := by
      simp only [dot2, circlePt_zero, circlePt_one, cos_sub]
      ring
    have h1 := (abs_le.1 (Real.abs_cos_sub_cos_le (x := ψ - φ) (y := 0))).1
    rw [sub_zero, Real.cos_zero] at h1
    rw [e]
    linarith [h ψ hψ]

/-- **A curve that turns positively is injective.**  A closed curve in the plane `z = 0` that
pairs positively with a direction of winding number one and turns counterclockwise on every short
interval takes a value only once in a period. -/
theorem injective_of_cross2_pos {G : ℝ → R3} (hG : Continuous G)
    (hper : Function.Periodic G (2 * π)) (hz : ∀ t, G t 2 = 0) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθ2π : ∀ t, θ (t + 2 * π) = θ t + 2 * π) (hdot : ∀ t, 0 < dot2 (G t) (circlePt (θ t)))
    {η : ℝ} (hη : 0 < η) (hpos : ∀ x y, x < y → y < x + η → 0 < cross2 (G x) (G y)) {s t : ℝ}
    (hst : G s = G t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hπ := Real.pi_pos
  set A : ℝ → ℝ := fun t =>
    θ t + arctan (cross2 (circlePt (θ t)) (G t) / dot2 (G t) (circlePt (θ t))) with hA
  have hAc : Continuous A := by
    refine hθ.add (continuous_arctan.comp (Continuous.div ?_ ?_ fun t => (hdot t).ne'))
    all_goals
      simp only [cross2, dot2, circlePt_zero, circlePt_one]
      fun_prop
  have hA2π : Function.Periodic (fun t => A t - t) (2 * π) := fun t => by
    have e : circlePt (θ (t + 2 * π)) = circlePt (θ t) := by rw [hθ2π]; simp [circlePt]
    simp only [hA, e, hper t]
    rw [hθ2π]
    ring
  have hpolar : ∀ t, ∃ R : ℝ, 0 < R ∧ G t = R • circlePt (A t) := fun t => by
    set ψ := arctan (cross2 (circlePt (θ t)) (G t) / dot2 (G t) (circlePt (θ t))) with hψ
    have hAt : A t = θ t + ψ := rfl
    have hcos : 0 < cos ψ := cos_arctan_pos _
    have hsin : dot2 (G t) (circlePt (θ t)) * sin ψ =
        cross2 (circlePt (θ t)) (G t) * cos ψ := by
      have := tan_arctan (cross2 (circlePt (θ t)) (G t) / dot2 (G t) (circlePt (θ t)))
      rw [← hψ, tan_eq_sin_div_cos, div_eq_div_iff hcos.ne' (hdot t).ne'] at this
      linarith
    refine ⟨dot2 (G t) (circlePt (θ t)) / cos ψ, div_pos (hdot t) hcos, ?_⟩
    have hsq := sin_sq_add_cos_sq (θ t)
    refine PolyLink.ext3 ?_ ?_ (by rw [hz]; simp) <;>
      simp only [PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one, hAt, cos_add, sin_add]
        <;> field_simp
    · simp only [dot2, cross2, circlePt_zero, circlePt_one] at hsin ⊢
      linear_combination (sin (θ t)) * hsin - (G t 0 * cos ψ) * hsq
    · simp only [dot2, cross2, circlePt_zero, circlePt_one] at hsin ⊢
      linear_combination -(cos (θ t)) * hsin - (G t 1 * cos ψ) * hsq
  obtain ⟨η', hη', H⟩ := Knot.exists_forall_norm_sub_le_of_periodic (hAc.sub continuous_id) hA2π
    one_pos
  have hloc : ∀ x y, x < y → y - x < min (min η η') 1 → A x < A y := fun x y hxy hlen => by
    rw [lt_min_iff, lt_min_iff] at hlen
    obtain ⟨R, hR, e⟩ := hpolar x
    obtain ⟨R', hR', e'⟩ := hpolar y
    have k := hpos x y hxy (by linarith [hlen.1.1])
    have k' : cross2 (G x) (G y) = R * R' * sin (A y - A x) := by
      rw [e, e', sin_sub]
      simp only [cross2, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one]
      ring
    rw [k'] at k
    have hsin : 0 < sin (A y - A x) := pos_of_mul_pos_right k (mul_nonneg hR.le hR'.le)
    have h1 := H x y (by rw [abs_of_pos (sub_pos.2 hxy)]; exact hlen.1.2)
    simp only [Real.norm_eq_abs, Pi.sub_apply, id_eq, abs_le] at h1
    by_contra hcon
    push Not at hcon
    have : sin (A y - A x) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hlen.2, Real.two_le_pi])
    linarith
  have hmono : StrictMono A := fun x y hxy => by
    obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / min (min η η') 1)
    have hm : 0 < min (min η η') 1 := lt_min (lt_min hη hη') one_pos
    have hN0 : (0 : ℝ) < N := lt_trans (div_pos (sub_pos.2 hxy) hm) hN
    have hstep : 0 < (y - x) / N := div_pos (sub_pos.2 hxy) hN0
    have hstep' : (y - x) / N < min (min η η') 1 := by
      rw [div_lt_iff₀ hN0, mul_comm]
      exact (div_lt_iff₀ hm).1 hN
    have hA' : StrictMono fun k : ℕ => A (x + k * ((y - x) / N)) :=
      strictMono_nat_of_lt_succ fun k => hloc _ _ (by push_cast; linarith) (by push_cast; linarith)
    have := hA' (show 0 < N by exact_mod_cast hN0)
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    rwa [mul_div_cancel₀ _ hN0.ne', add_sub_cancel] at this
  obtain ⟨R, hR, e⟩ := hpolar s
  obtain ⟨R', hR', e'⟩ := hpolar t
  rw [e, e'] at hst
  have h0 : R * cos (A s) = R' * cos (A t) := by
    simpa using congrArg (fun p : R3 => p 0) hst
  have h1 : R * sin (A s) = R' * sin (A t) := by
    simpa using congrArg (fun p : R3 => p 1) hst
  have hRR : R = R' := by
    refine (sq_eq_sq₀ hR.le hR'.le).1 ?_
    linear_combination (R * cos (A s) + R' * cos (A t)) * h0 +
      (R * sin (A s) + R' * sin (A t)) * h1 - R ^ 2 * sin_sq_add_cos_sq (A s) +
      R' ^ 2 * sin_sq_add_cos_sq (A t)
  subst hRR
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hR.ne' h0) (mul_left_cancel₀ hR.ne' h1))
  refine ⟨k, sub_eq_iff_eq_add'.2 (hmono.injective ?_)⟩
  have := hA2π.int_mul k t
  linarith

end Kirby.DualHandles

namespace Knot.Realises

variable {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- **A smooth angle along the square.**  There is a smooth increasing angle that stays near the
piecewise linear one, and a scale at which the latter and the path vary little. -/
theorem exists_smooth_angle (h : Realises P B γ q) {i : Fin n}
    (hP : P i = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)]) :
    ∃ θ θ₁ : ℝ → ℝ, ∃ η c₀ ν : ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧ 0 < η ∧ η ≤ γ ∧ 0 < c₀ ∧ c₀ ≤ 1 / 10 ∧ c₀ ≤ ν / 4 ∧
      (∀ x, |θ x - θ₁ x| ≤ 1 / 40) ∧ (∀ x y, x ≤ y → ν * (y - x) ≤ θ y - θ x) ∧
      (∀ x y, |y - x| < η → |θ₁ y - θ₁ x| ≤ 1 / 40 ∧ ‖q i y - q i x‖ ≤ 1 / 80) ∧
      ∀ a b, IsGap (B i) a b → ∀ t, a ≤ t → t ≤ b → ∃ u ∈ Set.Icc (0 : ℝ) 1,
        u = (t - a) / (b - a) ∧ q i t = edgePt (θ₁ a) u ∧ θ₁ t = θ₁ a + u * (π / 2) := by
  obtain ⟨θ₁, hpl, hθ₁, hgap⟩ := h.exists_square_angle hP
  have hπ := Real.pi_pos
  have hB := h.breaks i
  have hγ := h.pos i
  have hθ₁c := hpl.continuous hγ
  have hqc := h.continuous i
  -- points of the square by their angle
  have hrep : ∀ a b, IsGap (B i) a b → ∀ t, a ≤ t → t ≤ b → ∃ u ∈ Set.Icc (0 : ℝ) 1,
      u = (t - a) / (b - a) ∧ q i t = edgePt (θ₁ a) u ∧ θ₁ t = θ₁ a + u * (π / 2) := by
    intro a b hg t ht₁ ht₂
    obtain ⟨hb, hqa, hqb⟩ := hgap a b hg
    have hd : 0 < b - a := sub_pos.2 hg.2.2.1
    refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩,
      rfl, ?_, ?_⟩
    · rw [h.apply_of_gap hg ht₁ ht₂, hqa, hqb, edgePt]
    · rw [hpl.2 a b hg.2.2.1 hg.2.2.2 t ⟨ht₁, ht₂⟩, hb, smul_eq_mul]
      ring
  -- uniform continuity
  have hτper : Function.Periodic (fun t => θ₁ t - t) (2 * π) := fun t => by
    simp only [hθ₁ t]; ring
  obtain ⟨η₁, hη₁, H₁⟩ := exists_forall_norm_sub_le_of_periodic (hθ₁c.sub continuous_id) hτper
    (by norm_num : (0 : ℝ) < 1 / 80)
  obtain ⟨η₂, hη₂, H₂⟩ := exists_forall_norm_sub_le_of_periodic hqc (h.periodic i)
    (by norm_num : (0 : ℝ) < 1 / 80)
  obtain ⟨η, hη, hη1, hη2, hη3, hη4⟩ : ∃ η, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ γ ∧ η ≤ 1 / 80 :=
    ⟨min (min η₁ η₂) (min γ (1 / 80)), lt_min (lt_min hη₁ hη₂) (lt_min hγ (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hθ₁near : ∀ x y, |y - x| < η → |θ₁ y - θ₁ x| ≤ 1 / 40 := fun x y hxy => by
    have h1 := H₁ x y (lt_of_lt_of_le hxy hη1)
    simp only [Real.norm_eq_abs, id_eq, Pi.sub_apply] at h1
    rw [abs_le] at h1 ⊢
    have h2 := abs_lt.1 hxy
    constructor <;> linarith
  have hqnear : ∀ x y, |y - x| < η → ‖q i y - q i x‖ ≤ 1 / 80 := fun x y hxy =>
    H₂ x y (lt_of_lt_of_le hxy hη2)
  -- the smooth angle
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  let θ : ℝ → ℝ := mollify φ θ₁
  have hθs : ContDiff ℝ ∞ θ := contDiff_mollify φ hθ₁c
  have hθnear : ∀ x, |θ x - θ₁ x| ≤ 1 / 40 := fun x => by
    have := norm_mollify_sub_le φ hθ₁c (x := x) (ε := 1 / 40) fun y hy => by
      rw [Real.norm_eq_abs]; exact hθ₁near x y hy
    rwa [Real.norm_eq_abs] at this
  have hθ2π : ∀ t, θ (t + 2 * π) = θ t + 2 * π := fun t => by
    have e : ∀ x, φ.normed MeasureTheory.volume x • θ₁ (t + 2 * π - x) =
        φ.normed MeasureTheory.volume x • θ₁ (t - x) +
          φ.normed MeasureTheory.volume x • (2 * π) := fun x => by
      rw [show t + 2 * π - x = t - x + 2 * π by ring, hθ₁, smul_add]
    simp only [θ, mollify_apply]
    rw [funext e, MeasureTheory.integral_add (integrable_mollify φ hθ₁c t)
      (φ.integrable_normed.smul_const _), integral_smul_const, φ.integral_normed, one_smul]
  have hθd : ∀ t, 0 < deriv θ t := fun t => by
    have hmono : MonoRate θ₁ 1 (1 / 4) (t - 2 * η) (t + 2 * η) := by
      refine monoRate_of_local hθ₁c fun x _ _ => ?_
      obtain ⟨a, b, hg, h1, h2⟩ := hB.exists_gap x
      refine ⟨b - x, by linarith, fun y hxy hy => ?_⟩
      obtain ⟨hb, -, -⟩ := hgap a b hg
      have h3 := hpl.chord hg.2.2.1 hg.2.2.2 h1 hxy (by linarith : y ≤ b)
      have h4 := hg.le_two_pi hB
      have hd : 0 < b - a := sub_pos.2 hg.2.2.1
      rw [show ⟪θ₁ y - θ₁ x, (1 : ℝ)⟫_ℝ = θ₁ y - θ₁ x by simp, h3, hb, smul_eq_mul,
        add_sub_cancel_left, div_mul_eq_mul_div (y - x), le_div_iff₀ hd]
      nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith : 0 ≤ 2 * π - (b - a))]
    have := dirNear_mollify φ hθ₁c (show φ.rOut < 2 * η by linarith [show φ.rOut = η from rfl])
      t 1 (1 / 4) (by norm_num) hmono
    simpa [θ] using this
  have hθ' : Function.Periodic (deriv θ) (2 * π) := fun t => by
    rw [← deriv_comp_add_const, funext hθ2π, deriv_add_const]
  obtain ⟨ν, hν, hνle⟩ := Perturbation.exists_pos_le_of_periodic Real.two_pi_pos
    (hθs.continuous_deriv (by simp)) hθ' hθd
  have hθrate : ∀ x y, x ≤ y → ν * (y - x) ≤ θ y - θ x := fun x y hxy =>
    Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hθs.continuous.continuousOn
      (hθs.differentiable (by simp)).differentiableOn (fun z _ => hνle z) x trivial y trivial hxy
  obtain ⟨c₀, hc₀, hc1, hc2⟩ : ∃ c₀, 0 < c₀ ∧ c₀ ≤ 1 / 10 ∧ c₀ ≤ ν / 4 :=
    ⟨min (1 / 10) (ν / 4), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  exact ⟨θ, θ₁, η, c₀, ν, hθs, hθd, hθ2π, hη, hη3, hc₀, hc1, hc2, hθnear, hθrate,
    fun x y hxy => ⟨hθ₁near x y hxy, hqnear x y hxy⟩, hrep⟩

/-- **Rounding the square.**  If the component `i` is the square inscribed in the circle, there is
a smooth increasing angle `θ` so that every combination of the path and the circle at `θ` stays
in the plane `z = 0` outside the disc of squared radius `9/20`, advances in some direction on
every interval of a fixed length, and is injective. -/
theorem exists_round_square (h : Realises P B γ q) {i : Fin n}
    (hP : P i = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)]) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
      ∃ δ', 0 < δ' ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
        LocDir (fun t => (1 - a) • q i t + a • circlePt (θ t)) δ' ∧
        (∀ t, ((1 - a) • q i t + a • circlePt (θ t)) 2 = 0 ∧
          9 / 20 ≤ ((1 - a) • q i t + a • circlePt (θ t)) 0 ^ 2 +
            ((1 - a) • q i t + a • circlePt (θ t)) 1 ^ 2) ∧
        ∀ s t, (1 - a) • q i s + a • circlePt (θ s) = (1 - a) • q i t + a • circlePt (θ t) →
          ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨θ, θ₁, η, c₀, ν, hθs, hθd, hθ2π, hη, hη3, hc₀, hc1, hc2, hθnear, hθrate, hnear, hrep⟩ :=
    h.exists_smooth_angle hP
  have hπ := Real.pi_pos
  have hB := h.breaks i
  have hrep' : ∀ t, ∃ α, ∃ u ∈ Set.Icc (0 : ℝ) 1, q i t = edgePt α u ∧ θ₁ t = α + u * (π / 2) :=
    fun t => by
      obtain ⟨a, b, hg, h1, h2⟩ := hB.exists_gap t
      obtain ⟨u, hu, -, e1, e2⟩ := hrep a b hg t h1 h2.le
      exact ⟨_, u, hu, e1, e2⟩
  refine ⟨θ, hθs, hθd, hθ2π, η / 2, half_pos hη, fun a ha => ?_⟩
  set G : ℝ → R3 := fun t => (1 - a) • q i t + a • circlePt (θ t) with hG
  -- the rate of the combination against a nearby one of its points
  have hedge : ∀ s x y, |x - s| < η → |y - s| < η → x ≤ y → Set.Ioo x y ∩ B i = ∅ →
      c₀ / 2 * (y - x) ≤ cross2 (G s) (G y - G x) := by
    intro s x y hxs hys hxy hfree
    obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := hB.exists_gap_of_inter_eq_empty hfree
    obtain ⟨ux, hux, huxe, hqx, hθx⟩ := hrep a₀ b₀ hg x ha₀ (hxy.trans hb₀)
    obtain ⟨uy, -, huye, hqy, -⟩ := hrep a₀ b₀ hg y (ha₀.trans hxy) hb₀
    obtain ⟨α, us, hus, hqs, hθ₁s⟩ := hrep' s
    obtain ⟨e3, d3⟩ := hnear x s (by rwa [abs_sub_comm])
    have hd : 0 < b₀ - a₀ := sub_pos.2 hg.2.2.1
    have hdu : (y - x) / 8 ≤ uy - ux := by
      rw [huxe, huye, ← sub_div, show y - a₀ - (x - a₀) = y - x by ring]
      exact div_le_div_of_nonneg_left (by linarith) hd
        (by linarith [hg.le_two_pi hB, Real.pi_le_four])
    have hdu0 : 0 ≤ uy - ux := le_trans (by linarith) hdu
    have hlin : ∀ p : R3, cross2 p (q i y - q i x) = (uy - ux) * cross2 p (edgeDir (θ₁ a₀)) :=
      fun p => by
        rw [hqx, hqy]
        simp only [cross2, edgePt, edgeDir, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
    have k1 : 9 / 10 ≤ cross2 (q i s) (edgeDir (θ₁ a₀)) := by
      have := cross2_edgeDir_ge (θ₁ a₀) (q i x) (q i s)
      rw [hqx, cross2_edgePt_edgeDir, ← hqx] at this
      linarith
    have k2 : 9 / 10 ≤ cross2 (circlePt (θ s)) (edgeDir (θ₁ a₀)) := by
      have := le_cross2_circlePt_edgeDir (θ₁ a₀) (θ s) hux
      rw [← hθx] at this
      linarith [hθnear s, abs_sub_le (θ s) (θ₁ s) (θ₁ x)]
    have hψ : ∀ ψ ∈ Set.Icc (θ x) (θ y), |ψ - θ₁ s| ≤ 1 / 20 := fun ψ hψ => by
      have e1 := abs_le.1 (hθnear x)
      have e2 := abs_le.1 (hθnear y)
      have e5 := abs_le.1 e3
      have e4 := abs_le.1 (hnear s y hys).1
      rw [abs_le]
      constructor <;> linarith [hψ.1, hψ.2]
    have hθxy := hθrate x y hxy
    have hν : 0 < ν := by linarith
    have hνxy : 0 ≤ ν * (y - x) := mul_nonneg hν.le (by linarith)
    have k3 : 2 / 5 * (θ y - θ x) ≤ cross2 (q i s) (circlePt (θ y) - circlePt (θ x)) :=
      mul_sub_le_cross2_circlePt _ (by linarith) fun ψ hψ' => by
        have := le_dot2_edgePt α ψ hus
        rw [← hqs, ← hθ₁s] at this
        linarith [hψ ψ hψ']
    have k4 : 2 / 5 * (θ y - θ x) ≤
        cross2 (circlePt (θ s)) (circlePt (θ y) - circlePt (θ x)) :=
      mul_sub_le_cross2_circlePt_circlePt (by linarith) fun ψ hψ' => by
        have := abs_sub_le ψ (θ₁ s) (θ s)
        rw [abs_sub_comm (θ₁ s)] at this
        linarith [hψ ψ hψ', hθnear s]
    have k1' := mul_le_mul_of_nonneg_left k1 hdu0
    have k2' := mul_le_mul_of_nonneg_left k2 hdu0
    have hc1' := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.2 hxy)
    have hc2' := mul_le_mul_of_nonneg_right hc2 (sub_nonneg.2 hxy)
    exact le_cross2_segment ha (mul_nonneg hc₀.le (sub_nonneg.2 hxy))
      (by rw [hlin]; linarith) (by rw [hlin]; linarith) (by linarith)
  have hrate : ∀ s x y, |x - s| < η → |y - s| < η → x ≤ y → y - x ≤ γ →
      c₀ / 2 * (y - x) ≤ cross2 (G s) (G y - G x) := by
    intro s x y hxs hys hxy hlen
    by_cases hfree : Set.Ioo x y ∩ B i = ∅
    · exact hedge s x y hxs hys hxy hfree
    · obtain ⟨c, _, hxc, hcy, h1, h2⟩ := (h.pl i).exists_split hlen hfree
      have hcs : |c - s| < η := by
        rw [abs_lt] at hxs hys ⊢
        constructor <;> linarith
      have e1 := hedge s x c hxs hcs hxc.le h1
      have e2 := hedge s c y hcs hys hcy.le h2
      have e : cross2 (G s) (G y - G x) =
          cross2 (G s) (G c - G x) + cross2 (G s) (G y - G c) := by
        simp only [cross2, PiLp.sub_apply]
        ring
      linarith
  have hz : ∀ t, G t 2 = 0 := fun t => by
    obtain ⟨α, u, _, e, _⟩ := hrep' t
    simp [hG, e, edgePt]
  refine ⟨fun s => ⟨quarterTurn (G s), c₀ / 2, half_pos hc₀, fun x y hx hxy hy => ?_⟩,
    fun t => ⟨hz t, ?_⟩, fun s t hst => ?_⟩
  · have := hrate s x y (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith) hxy (by linarith)
    rw [inner_quarterTurn]
    simpa [cross2] using this
  · -- outside the disc
    obtain ⟨α, u, hu, e1, e2⟩ := hrep' t
    have k := le_cross2_circlePt_edgeDir α (θ t) hu
    rw [← e2] at k
    have hk : 19 / 20 ≤ cross2 (circlePt (θ t)) (edgeDir α) := by linarith [hθnear t]
    have e : cross2 (G t) (edgeDir α) = (1 - a) * cross2 (q i t) (edgeDir α) +
        a * cross2 (circlePt (θ t)) (edgeDir α) := by
      simp only [hG, cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e1, cross2_edgePt_edgeDir] at e
    have hα : 19 / 20 ≤ cross2 (G t) (edgeDir α) := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hk ha.1, ha.2]
    have := sq_cross2_le (G t) (edgeDir α)
    rw [sq_edgeDir] at this
    nlinarith
  refine injective_of_cross2_pos (G := G) ?_ ?_ hz hθs.continuous hθ2π ?_ hη (fun x y hxy hy => ?_)
    hst
  · have hcc : Continuous circlePt := by
      unfold circlePt
      fun_prop
    exact ((h.continuous i).const_smul (1 - a)).add ((hcc.comp hθs.continuous).const_smul a)
  · intro t
    simp only [hG, h.periodic i t, hθ2π]
    simp [circlePt]
  · intro t
    obtain ⟨α, u, hu, e1, e2⟩ := hrep' t
    have k := le_dot2_edgePt α (θ t) hu
    rw [← e1, ← e2] at k
    have e : dot2 (G t) (circlePt (θ t)) = (1 - a) * dot2 (q i t) (circlePt (θ t)) + a := by
      simp only [hG, dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero,
        circlePt_one]
      linear_combination a * sin_sq_add_cos_sq (θ t)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (show (9 : ℝ) / 20 ≤ dot2 (q i t) (circlePt (θ t)) by
      linarith [hθnear t]) (sub_nonneg.2 ha.2), ha.1]
  · have k := hrate x x y (by simpa using hη)
      (by rw [abs_lt]; constructor <;> linarith) hxy.le (by linarith)
    have e : cross2 (G x) (G y - G x) = cross2 (G x) (G y) := by
      simp only [cross2, PiLp.sub_apply]
      ring
    nlinarith [mul_pos (half_pos hc₀) (sub_pos.2 hxy)]

end Knot.Realises
