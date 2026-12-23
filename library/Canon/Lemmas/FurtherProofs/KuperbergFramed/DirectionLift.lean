/-
Homotopies of directions in three-space, followed by quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath

/-!
# Quaternions that follow a homotopy of directions

The shortest turn from a direction of three-space to one that is not opposite to it depends
continuously on both.  A homotopy of directions over a compact space is a composite of such turns.

* `FurtherProofs.KuperbergFramed.exists_quaternion_path`: a homotopy of directions is followed by
  quaternions.
-/

open Set Filter Manifold3.KKT
open scoped Topology Quaternion unitInterval

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A multiple of the shortest turn from the direction of `a` to that of `b`; it is zero exactly
for opposite directions. -/
private def turnTo (a b : VecThree) : ℍ[ℝ] :=
  (‖a‖ * ‖b‖) • 1 - imag b * imag a

private theorem imag_mul_imag_self (a : VecThree) : imag a * imag a = -(‖a‖ ^ 2 • 1) := by
  have h := EuclideanSpace.real_norm_sq_eq a
  rw [Fin.sum_univ_three] at h
  ext
  · simp
    linear_combination h
  all_goals simp [mul_comm]

private theorem turnTo_self (a : VecThree) : turnTo a a = (2 * ‖a‖ ^ 2) • 1 := by
  rw [turnTo, imag_mul_imag_self, sub_neg_eq_add, ← add_smul]
  congr 1
  ring

private theorem continuous_turnTo : Continuous fun z : VecThree × VecThree => turnTo z.1 z.2 := by
  have h := continuous_imag
  unfold turnTo
  fun_prop

private theorem turnTo_mul (a b : VecThree) :
    ‖b‖ • (turnTo a b * imag a) = ‖a‖ • (imag b * turnTo a b) := by
  rw [turnTo, sub_mul, mul_sub, mul_assoc, imag_mul_imag_self, ← mul_assoc, imag_mul_imag_self]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg, neg_mul]
  module

private theorem rotor_mul_eq (p q : ℍ[ℝ]) (v : VecThree) :
    rotor (p * q) v = rotor p (rotor q v) := by
  rw [rotor_mul]
  rfl

/-- A quaternion times the inverse of its length. -/
private def toUnit (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ‖q‖⁻¹ • q

private theorem normSq_toUnit {q : ℍ[ℝ]} (hq : q ≠ 0) : Quaternion.normSq (toUnit q) = 1 := by
  rw [toUnit, Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
  have := norm_ne_zero_iff.2 hq
  field_simp

private theorem toUnit_turnTo_self {a : VecThree} (ha : a ≠ 0) : toUnit (turnTo a a) = 1 := by
  have := norm_ne_zero_iff.2 ha
  rw [toUnit, turnTo_self, norm_smul, norm_one, mul_one, smul_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity), one_smul]

/-- The turn takes the first direction to the second one. -/
private theorem exists_rotor_turnTo {a b : VecThree} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : turnTo a b ≠ 0) : ∃ c : ℝ, 0 < c ∧ rotor (toUnit (turnTo a b)) a = c • b := by
  have ha' := norm_pos_iff.2 ha
  have hb' := norm_pos_iff.2 hb
  have h1 : turnTo a b * imag a = (‖b‖⁻¹ * ‖a‖) • (imag b * turnTo a b) := by
    rw [mul_smul, ← turnTo_mul, smul_smul, inv_mul_cancel₀ hb'.ne', one_smul]
  have h2 (c : ℝ) : imag (c • b) = c • imag b := by ext <;> simp
  refine ⟨‖b‖⁻¹ * ‖a‖, by positivity, imag_injective ?_⟩
  rw [imag_rotor, h2, toUnit, smul_mul_assoc, h1, smul_comm, ← mul_smul_comm, smul_mul_assoc,
    mul_assoc]
  change _ • (imag b * (toUnit _ * star (toUnit _))) = _
  rw [Quaternion.self_mul_star, normSq_toUnit h, Quaternion.coe_one, mul_one]

/-- **A homotopy of directions is followed by quaternions**, which stay where the directions do. -/
theorem exists_quaternion_path {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {u : unitInterval × X → VecThree} (hu : Continuous u) (h0 : ∀ z, u z ≠ 0) :
    ∃ Q : unitInterval × X → ℍ[ℝ], Continuous Q ∧ (∀ z, Quaternion.normSq (Q z) = 1) ∧
      (∀ x, Q (0, x) = 1) ∧
      (∀ t x, ∃ c : ℝ, 0 < c ∧ rotor (Q (t, x)) (u (0, x)) = c • u (t, x)) ∧
      ∀ x, (∀ t, u (t, x) = u (0, x)) → ∀ t, Q (t, x) = 1 := by
  let P (s : I) : Prop := ∃ Q : I × X → ℍ[ℝ], Continuous Q ∧ (∀ z, Quaternion.normSq (Q z) = 1) ∧
    (∀ x, Q (0, x) = 1) ∧
    (∀ t x, ∃ c : ℝ, 0 < c ∧ rotor (Q (t, x)) (u (0, x)) = c • u (min t s, x)) ∧
    ∀ x, (∀ t, u (t, x) = u (0, x)) → ∀ t, Q (t, x) = 1
  have hT : ∀ᶠ z in uniformity I, ∀ x, turnTo (u (z.1, x)) (u (z.2, x)) ≠ 0 := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨s, s'⟩ h
    obtain rfl : s = s' := h
    refine (isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_).mono
      fun z hz x => hz x (mem_univ x)
    have h1 : Continuous fun z : (I × I) × X => (u (z.1.1, z.2), u (z.1.2, z.2)) := by fun_prop
    refine (continuous_turnTo.comp h1).continuousAt.eventually_ne ?_
    change turnTo (u (s, x)) (u (s, x)) ≠ 0
    rw [turnTo_self]
    exact smul_ne_zero (by simpa using h0 _) one_ne_zero
  obtain ⟨ε, hε, hT⟩ := Metric.mem_uniformity_dist.1 hT
  have hP (s s' : I) (hs : dist s s' < ε) (h : P s) : P s' := by
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := h
    have hmin (t : I) : dist (min t s) (min t s') < ε := by
      refine lt_of_le_of_lt ?_ hs
      have h6 := abs_min_sub_min_le_max (t : ℝ) s t s'
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h6
      have h7 (s : I) : ((min t s : I) : ℝ) = min (t : ℝ) s := (Subtype.mono_coe _).map_min
      rwa [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, h7, h7]
    have hne (t : I) (x : X) := hT (hmin t) x
    refine ⟨fun z => toUnit (turnTo (u (min z.1 s, z.2)) (u (min z.1 s', z.2))) * Q z, ?_,
      fun z => ?_, fun x => ?_, fun t x => ?_, fun x hx t => ?_⟩
    · have h7 : Continuous fun z : I × X => (u (min z.1 s, z.2), u (min z.1 s', z.2)) := by fun_prop
      have h6 := continuous_turnTo.comp h7
      exact ((h6.norm.inv₀ fun z => norm_ne_zero_iff.2 (hne _ _)).smul h6).mul h1
    · rw [map_mul, normSq_toUnit (hne _ _), h2, one_mul]
    · have h6 (s : I) : min 0 s = 0 := min_eq_left unitInterval.nonneg'
      simp only [h6, toUnit_turnTo_self (h0 _), h3, one_mul]
    · obtain ⟨c, hc, h6⟩ := h4 t x
      obtain ⟨c', hc', h7⟩ := exists_rotor_turnTo (h0 _) (h0 _) (hne t x)
      refine ⟨c * c', mul_pos hc hc', ?_⟩
      rw [rotor_mul_eq, h6, map_smul, h7, mul_smul]
    · simp only [hx (min t s), hx (min t s'), toUnit_turnTo_self (h0 _), h5 x hx, one_mul]
  have hS : {s | P s} = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 ?_, ?_⟩ ⟨0, fun _ => 1, continuous_const, ?_⟩
    · refine Metric.isOpen_iff.2 fun s hs => ⟨ε, hε, fun s' hs' h => hs (hP s' s ?_ h)⟩
      exact hs'
    · refine Metric.isOpen_iff.2 fun s hs => ⟨ε, hε, fun s' hs' => hP s s' ?_ hs⟩
      rw [dist_comm]
      exact hs'
    · refine ⟨fun _ => map_one _, fun _ => rfl, fun t x => ⟨1, one_pos, ?_⟩, fun _ _ _ => rfl⟩
      rw [rotor_one, one_smul, min_eq_right unitInterval.nonneg']
      rfl
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ : P 1 := hS.ge (mem_univ _)
  refine ⟨Q, h1, h2, h3, fun t x => ?_, h5⟩
  have h6 := h4 t x
  rwa [min_eq_left unitInterval.le_one'] at h6

end FurtherProofs.KuperbergFramed

end
