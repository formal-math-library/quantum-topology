/-
The tangent of the diagram of the closed braid in one-bridge position.
-/
import Canon.Bridge.Proofs.Hennings.CodeExists
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgeDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UnderArcAngle

/-!
# The tangent of the diagram in one-bridge position

A component of the diagram in one-bridge position follows the image of the line below its slot, goes
straight on over the other components, and closes up with a half-turn about the axis.  So its
tangent is determined by the direction of the arc.

## Main results

* `FurtherProofs.KuperbergHennings.exists_bridgeAngle`: the angle of the tangent.
-/

open scoped ContDiff Topology Manifold
open Complex (I)
open Filter Set Braid Diagram
open Real (pi)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {d : ℝ} {k : Fin n} {α : ℝ → ℝ}

/-- **The tangent of the diagram in one-bridge position.**  From the base point, far below, the
component `k` follows the image of the line below the slot and goes straight on above it.  It makes
one full turn more than the framing of the slot. -/
theorem exists_bridgeAngle (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    {D : PlaneDiagram n} (hD : D k = bridgePoint w κ d k) (hα : IsArcAngle w κ d k α) :
    ∃ θ : ℝ → ℝ, Hennings.IsTangentAngle (D k) θ ∧
      θ (-(Real.pi / 2) + 2 * Real.pi) - θ (-(Real.pi / 2)) = 2 * Real.pi * ((κ k + 1 : ℤ) : ℝ) ∧
      (∀ u ∈ Icc (-(Real.pi / 2)) 0, Real.sin u < -margin n → 4 / 5 ≤ Real.cos u →
        θ u = 3 * Real.pi / 2 - α (reach n k * Real.sin u)) ∧
      ∀ u ∈ Icc 0 (Real.pi / 2), margin n < Real.sin u → 4 / 5 ≤ Real.cos u →
        θ u = κ k * (2 * Real.pi) + Real.pi := by
  have hpi := Real.pi_pos
  have hm := margin_pos (n := n)
  have hm' := margin_le (n := n)
  have hR := reach_pos k
  obtain ⟨θ, W, ⟨hc, hθ⟩, h0, h0', -⟩ := Hennings.exists_isTangentAngle D k (-(Real.pi / 2))
  have hN : ∀ u, 0 < ‖deriv (D k) u‖ := fun u => norm_pos_iff.2 (D.deriv_ne_zero k u)
  have hdir : ∀ {u x y : ℝ}, HasDerivAt (bridgePoint w κ d k) !₂[x, y] u →
      ‖deriv (D k) u‖ * Real.cos (θ u) = x ∧ ‖deriv (D k) u‖ * Real.sin (θ u) = y :=
    fun {u x y} hv => by
      rw [← hD] at hv
      have h3 := fun i : Fin 2 => congrFun (congrArg (WithLp.ofLp (p := 2))
        (hv.deriv.symm.trans (hθ u))) i
      exact ⟨(h3 0).symm, (h3 1).symm⟩
  -- the two places where the component crosses the axis
  have hside : ∀ {u : ℝ}, Real.cos u = 0 → Real.cos (θ u) = 0 ∧
      Real.sin (θ u) * Real.sin u < 0 := fun {u} hu => by
    obtain ⟨h1, h2⟩ := hdir (hasDerivAt_bridgePoint hw hd hd' k (.inr (by rw [hu]; norm_num)))
    rw [hu, mul_zero, neg_zero] at h1
    rw [hu, hasDerivAt_flatCos_zero.deriv, zero_div, neg_zero, zero_div, mul_zero, mul_zero,
      neg_zero, zero_mul, zero_add] at h2
    refine ⟨(mul_eq_zero.1 h1).resolve_left (hN u).ne', ?_⟩
    have h3 := mul_le_mul_of_nonneg_left (side_mem (n := n) u).2 hd
    have h4 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h5 := Real.sin_sq_add_cos_sq u
    rw [hu] at h5
    refine neg_of_mul_neg_right (a := ‖deriv (D k) u‖) ?_ (hN u).le
    rw [← mul_assoc, h2]
    nlinarith
  have hleft : ∀ {u : ℝ}, -(2 * margin n) < Real.sin u ∨ Real.cos u < 7 / 8 →
      ‖deriv (D k) u‖ * Real.cos (θ u) = -(reach n k * Real.cos u) := fun {u} hu =>
    (hdir (hasDerivAt_bridgePoint hw hd hd' k hu)).1
  have hcos : ∀ {u : ℝ}, -(2 * margin n) < Real.sin u ∨ Real.cos u < 7 / 8 → 0 ≤ Real.cos u →
      0 ≤ Real.sin (θ u - Real.pi / 2) := fun {u} hu h => by
    rw [Real.sin_sub_pi_div_two, neg_nonneg]
    by_contra hcon
    linarith [hleft hu, mul_pos (hN u) (not_le.1 hcon), mul_nonneg hR.le h]
  have hcos' : ∀ {u : ℝ}, Real.cos u ≤ 0 → 0 ≤ Real.cos (θ u) := fun {u} h => by
    by_contra hcon
    linarith [hleft (u := u) (.inr (by linarith)), mul_neg_of_pos_of_neg (hN u) (not_le.1 hcon),
      mul_nonpos_of_nonneg_of_nonpos hR.le h]
  -- from the base point to the line below the slot
  have hbase : θ (-(Real.pi / 2)) = Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := hside (u := -(Real.pi / 2)) (by rw [Real.cos_neg, Real.cos_pi_div_two])
    rw [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, neg_lt_zero] at h2
    have h3 : θ (-(Real.pi / 2)) ≤ Real.pi := by
      by_contra hcon
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ (-(Real.pi / 2)) - 2 * Real.pi)
        (by linarith) (by linarith [not_le.1 hcon])
      rw [Real.sin_sub_two_pi] at this
      linarith
    have h4 := eq_of_cos_eq (x := θ (-(Real.pi / 2))) (y := Real.pi / 2) (m := 0) (by simp [h0, h3])
      ⟨by linarith, by linarith⟩ (by rw [h1, Real.cos_pi_div_two])
    simpa using h4
  set u₁ := -Real.arccos (4 / 5) with hu₁
  have hcos₁ : Real.cos u₁ = 4 / 5 := by
    rw [hu₁, Real.cos_neg, Real.cos_arccos (by norm_num) (by norm_num)]
  have hu₁' : -(Real.pi / 2) < u₁ ∧ u₁ < 0 := by
    have h1 : 0 < Real.arccos (4 / 5) := Real.arccos_pos.2 (by norm_num)
    have h2 : Real.arccos (4 / 5) < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
    constructor <;> linarith
  have hsin₁ : Real.sin u₁ < -(1 / 2) := by
    have h1 := Real.sin_sq_add_cos_sq u₁
    have h2 := Real.sin_neg_of_neg_of_neg_pi_lt hu₁'.2 (by linarith)
    rw [hcos₁] at h1
    nlinarith
  -- the way back
  have hunder : ∀ u, Real.sin u < -margin n → 3 / 4 < Real.cos u → Real.cos (θ u) =
      Real.cos (3 * Real.pi / 2 - α (reach n k * Real.sin u)) ∧
      Real.sin (θ u) = Real.sin (3 * Real.pi / 2 - α (reach n k * Real.sin u)) := fun u hu hu' => by
    obtain ⟨h1, h2⟩ := hdir (hasDerivAt_bridgePoint_of_lt hw hd hd' k hu hu')
    have h3 := congrArg Complex.im (hα.2.1 (reach n k * Real.sin u))
    have h4 := congrArg Complex.re (hα.2.1 (reach n k * Real.sin u))
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h4
    have hr : 0 < reach n k * Real.cos u *
        ‖deriv (underArc w κ (k.val + d)) (reach n k * Real.sin u)‖ :=
      mul_pos (mul_pos hR (by linarith)) (norm_pos_iff.2 (deriv_underArc_ne_zero _ _))
    have h5 : ∀ x : ℝ, 3 * Real.pi / 2 - x = Real.pi / 2 - x + Real.pi := fun x => by ring
    refine cos_eq_and_sin_eq (hN u) hr ?_ ?_
    · rw [h1, h3, h5, Real.cos_add_pi, Real.cos_pi_div_two_sub]
      ring
    · rw [h2, h4, h5, Real.sin_add_pi, Real.sin_pi_div_two_sub]
      ring
  have hfar : α (reach n k * Real.sin u₁) = Real.pi / 2 := by
    refine hα.2.2 _ ?_
    rw [abs_mul, abs_of_pos hR, abs_of_neg (by linarith)]
    nlinarith [eight_le_reach k]
  have hstart : θ u₁ = Real.pi := by
    have h1 := mem_Icc_of_sin_nonneg (θ := fun u => θ u - Real.pi / 2) (a := -(Real.pi / 2))
      (b := u₁) (m := 0) (hc.sub continuous_const).continuousOn (fun u hu => hcos (.inr ?_) ?_)
      (by simp [hbase, hpi.le]) (t := u₁) ⟨hu₁'.1.le, le_rfl⟩
    · have h2 := (hunder u₁ (by linarith) (by linarith)).2
      rw [hfar, show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, Real.sin_pi] at h2
      have h3 := eq_of_cos_eq (y := Real.pi / 2) h1 ⟨by linarith, by linarith⟩
        (by rw [Real.cos_sub_pi_div_two, h2, Real.cos_pi_div_two])
      simp only [Int.cast_zero, zero_mul, zero_add] at h3
      linarith
    · have h2 : Real.cos u ≤ Real.cos u₁ := by
        rw [← Real.cos_neg u, ← Real.cos_neg u₁]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hu.1])
          (by linarith [hu.2])
      linarith
    · exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le hu.1 (by linarith [hu.2])
  have hback : ∀ u ∈ Icc u₁ 0, Real.sin u < -margin n →
      θ u = 3 * Real.pi / 2 - α (reach n k * Real.sin u) := fun u hu hs => by
    have hsin : ∀ t ∈ Icc u₁ u, Real.sin t < -margin n ∧ 3 / 4 < Real.cos t := fun t ht => by
      refine ⟨(Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith [hu.2])
        ht.2).trans_lt hs, ?_⟩
      have h2 : Real.cos u₁ ≤ Real.cos t := by
        rw [← Real.cos_neg t, ← Real.cos_neg u₁]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.2, hu.2]) (by linarith)
          (by linarith [ht.1])
      linarith
    refine eq_of_cos_eq_of_sin_eq (φ := fun t => 3 * Real.pi / 2 - α (reach n k * Real.sin t)) hu.1
      hc.continuousOn ?_ (fun t ht => (hunder t (hsin t ht).1 (hsin t ht).2).1)
      (fun t ht => (hunder t (hsin t ht).1 (hsin t ht).2).2) ?_
    · exact (continuous_const.sub (hα.1.comp (by fun_prop))).continuousOn
    · simp only [hstart, hfar]
      ring
  -- past the slot
  set s₀ := Real.arcsin (3 / 2 * margin n) with hs₀
  have hsin₀ : Real.sin (-s₀) = -(3 / 2 * margin n) := by
    rw [Real.sin_neg, hs₀, Real.sin_arcsin (by linarith) (by linarith)]
  have hs₀' : 0 ≤ s₀ := Real.arcsin_nonneg.2 (by linarith)
  have hs₀'' : s₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hslot : θ (-s₀) = κ k * (2 * Real.pi) + Real.pi := by
    have h1 : u₁ ≤ -s₀ := by
      by_contra hcon
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (not_le.1 hcon).le
      linarith
    have h2 : |reach n k * Real.sin (-s₀)| ≤ 1 / 40 := by
      rw [hsin₀, abs_mul, abs_neg, abs_of_pos hR, abs_of_pos (by linarith)]
      linarith [reach_mul_margin_le k]
    rw [hback (-s₀) ⟨h1, by linarith⟩ (by rw [hsin₀]; linarith),
      hα.eq_of_near (by linarith [(abs_le.1 h2).2])]
    · ring
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hd, Real.norm_eq_abs]
      linarith
  have hhalf : ∀ u ∈ Icc (-s₀) (Real.pi / 2), θ u - Real.pi / 2 ∈
      Icc (κ k * (2 * Real.pi)) (κ k * (2 * Real.pi) + Real.pi) := fun u hu => by
    refine mem_Icc_of_sin_nonneg (θ := fun u => θ u - Real.pi / 2)
      (hc.sub continuous_const).continuousOn (fun t ht => hcos (.inl ?_) ?_) ?_ hu
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.2 ht.1
      linarith
    · exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1]) ht.2
    · rw [hslot]
      constructor <;> linarith
  have hover : ∀ u ∈ Icc 0 (Real.pi / 2), margin n < Real.sin u → 4 / 5 ≤ Real.cos u →
      θ u = κ k * (2 * Real.pi) + Real.pi := fun u hu hs hu' => by
    have h1 := (hdir (hasDerivAt_bridgePoint_of_gt k hs (by linarith))).2
    have h2 := eq_of_cos_eq (y := Real.pi / 2) (hhalf u ⟨by linarith [hu.1], hu.2⟩)
      ⟨by linarith, by linarith⟩ (by rw [Real.cos_sub_pi_div_two, Real.cos_pi_div_two,
        (mul_eq_zero.1 h1).resolve_left (hN u).ne'])
    linarith
  -- round the axis
  have htop : θ (Real.pi / 2) = κ k * (2 * Real.pi) + 3 * Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := hside Real.cos_pi_div_two
    rw [Real.sin_pi_div_two, mul_one] at h2
    have h3 := eq_of_sin_eq_zero (hhalf (Real.pi / 2) ⟨by linarith, le_rfl⟩)
      (by rw [Real.sin_sub_pi_div_two, h1, neg_zero]) (by rwa [Real.cos_sub_pi_div_two])
    linarith
  have hend : θ (-(Real.pi / 2) + 2 * Real.pi) = κ k * (2 * Real.pi) + 5 * Real.pi / 2 := by
    have h4 : ∀ x : ℝ, x - 3 * Real.pi / 2 = x + Real.pi / 2 - 2 * Real.pi := fun x => by ring
    have h1 := mem_Icc_of_sin_nonneg (θ := fun u => θ u - 3 * Real.pi / 2) (m := κ k)
      (a := Real.pi / 2) (b := -(Real.pi / 2) + 2 * Real.pi) (hc.sub continuous_const).continuousOn
      (fun u hu => by
        rw [h4, Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
        exact hcos' (Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])))
      (by simp only [htop, add_sub_cancel_right]; exact ⟨le_rfl, by linarith⟩)
      (t := -(Real.pi / 2) + 2 * Real.pi) ⟨by linarith, le_rfl⟩
    obtain ⟨h2, h3⟩ := hside (u := -(Real.pi / 2) + 2 * Real.pi)
      (by rw [Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_two])
    rw [Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, neg_lt_zero] at h3
    have h5 := eq_of_sin_eq_zero h1 (by rw [h4, Real.sin_sub_two_pi, Real.sin_add_pi_div_two, h2])
      (by rw [h4, Real.cos_sub_two_pi, Real.cos_add_pi_div_two]; linarith)
    linarith
  refine ⟨θ, ⟨hc, hθ⟩, ?_, fun u hu hs hu' => hback u ⟨?_, hu.2⟩ hs, hover⟩
  · rw [hbase, hend]
    push_cast
    ring
  · by_contra hcon
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := -u₁) (y := -u) (by linarith)
      (by linarith [hu.1]) (by linarith [not_le.1 hcon])
    rw [Real.cos_neg, Real.cos_neg] at this
    linarith

end FurtherProofs.KuperbergHennings

end
