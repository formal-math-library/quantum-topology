/-
Parabolic elements of a component with a power at a cap are not hyperbolic in the model.
-/
import Canon.Lemmas.Kleinian.Jordan.ComponentStabiliser
import Canon.Lemmas.Kleinian.Tile.ModelParabolic

/-!
# Peripheral parabolics in the model of a component

Let a group of isometries preserve a simply connected region that contains a cap, with the Riemann
map of the region.  A parabolic element of the group of which a nonzero power is a power of an
element preserving the cap is not hyperbolic in the model: that element is parabolic too and its
fixed point is on the circle of the cap.

## Main results

* `Kleinian.Tile.trace_sq_eq_four_of_commute`: what commutes with a parabolic matrix.
* `Kleinian.Tile.sq_zpow_eq_of_moebius_zpow_eq`: powers of matrices with the same isometry.
* `Kleinian.Tile.sq_trace_le_four_of_zpow_eq`: the peripheral parabolics.
-/

open Set Hyperbolic
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Tile

open Kleinian.Jordan Kleinian.Uniformisation

/-- A matrix commuting with a parabolic one has trace `±2`. -/
theorem trace_sq_eq_four_of_commute {B P : SL(2, ℂ)}
    (hP : (P : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (h : Commute B P) :
    B.val.trace ^ 2 = 4 := by
  have hdB := B.det_coe
  have hdP := P.det_coe
  rw [Matrix.det_fin_two] at hdB hdP
  have hdisc := hP.2
  rw [Matrix.discr_fin_two, Matrix.trace_fin_two, P.det_coe] at hdisc
  have e : ∀ i j, B i 0 * P 0 j + B i 1 * P 1 j = P i 0 * B 0 j + P i 1 * B 1 j := fun i j => by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : SL(2, ℂ) => M i j) h.eq
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  rw [Matrix.trace_fin_two]
  have key : (B 0 0 - B 1 1) ^ 2 + 4 * (B 0 1 * B 1 0) = 0 := by
    by_cases hq : P 0 1 = 0
    · have hp : P 0 0 = P 1 1 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
        (by linear_combination hdisc - 4 * hdP - 4 * P 1 0 * hq))
      have hr : P 1 0 ≠ 0 := fun hr => hP.1 ⟨P 0 0, Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hq, hr, hp]⟩
      have h01 : B 0 1 = 0 := mul_right_cancel₀ hr (by linear_combination e00 + B 1 0 * hq)
      have h00 : B 0 0 - B 1 1 = 0 := mul_right_cancel₀ hr (by
        linear_combination -e10 + B 1 0 * hp)
      rw [h00, h01]
      ring
    · refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hq)
      linear_combination (4 * P 0 1 * B 0 1) * (-e00) +
        ((B 0 0 - B 1 1) * P 0 1 + (P 0 0 - P 1 1) * B 0 1) * e01 +
        B 0 1 ^ 2 * (hdisc - 4 * hdP)
  linear_combination key + 4 * hdB

/-- Matrices of which powers give one isometry have equal powers of twice the exponents. -/
theorem sq_zpow_eq_of_moebius_zpow_eq {A B : SL(2, ℂ)} {a b : ℤ}
    (h : moebius A ^ a = moebius B ^ b) : A ^ (2 * a) = B ^ (2 * b) := by
  have h1 : moebius (A ^ a * (B ^ b)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_zpow, map_zpow, h, mul_inv_cancel]
  rw [mul_comm 2 a, mul_comm 2 b, zpow_mul, zpow_mul]
  rcases (moebius_eq_one_iff _).1 h1 with e | e <;> rw [mul_inv_eq_iff_eq_mul] at e <;>
    rw [e] <;> simp

variable {U : Set (OnePoint ℂ)} {φ : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {m : SL(2, ℂ)}
  {H : Subgroup SL(2, ℂ)}

/-- **Peripheral parabolics are not hyperbolic in the model.**  If a nonzero power of a parabolic
element is, as an isometry, a power of an element of the group preserving a cap in the region, the
element is not hyperbolic in the model. -/
theorem sq_trace_le_four_of_zpow_eq (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hi : InjOn h {z | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (himg : φ '' upperSphere = U) (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U)
    (p : modelGroup φ H) (hpar : (modelRight φ H p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    {B : SL(2, ℂ)} (hB : B ∈ H) {u : Wall}
    (hu : ∀ w, moebiusAtInfinity B w ∈ u.cap ↔ w ∈ u.cap) (hcap : u.cap ⊆ U)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (he : moebius (modelRight φ H p) ^ a = moebius B ^ b) :
    (p.1.1 0 0 + p.1.1 1 1) ^ 2 ≤ 4 := by
  set A := modelRight φ H p
  have hAB := sq_zpow_eq_of_moebius_zpow_eq he
  -- a parabolic power
  have hn : (2 * a).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mul_ne_zero two_ne_zero ha)
  have hP : ((A ^ (2 * a).natAbs : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
    have h2 := Matrix.GeneralLinearGroup.IsParabolic.pow
      (g := Matrix.SpecialLinearGroup.toGL A) hpar hn
    rw [← map_pow] at h2
    exact h2
  have hc : Commute B (A ^ (2 * a).natAbs) := by
    have h1 : Commute B (A ^ (2 * a)) := hAB ▸ (Commute.refl B).zpow_right _
    rw [← zpow_natCast]
    rcases Int.natAbs_eq (2 * a) with e | e <;> rw [e] at h1
    · exact h1
    · rw [zpow_neg] at h1
      simpa using h1.inv_right
  have htr := trace_sq_eq_four_of_commute hP hc
  have hB1 : moebius B ≠ 1 := fun e => hP.1 <| by
    have h1 : A ^ (2 * a) = 1 := by
      rw [hAB, zpow_mul]
      rcases (moebius_eq_one_iff B).1 e with rfl | rfl <;> simp
    have h2 : A ^ (2 * a).natAbs = 1 := by
      rw [← zpow_natCast]
      rcases Int.natAbs_eq (2 * a) with e | e <;> rw [e] at h1
      · exact h1
      · rwa [zpow_neg, inv_eq_one] at h1
    exact ⟨1, by simp [h2]⟩
  obtain ⟨x, hx, -⟩ := exists_fixed_of_isParabolic (Hyperbolic.isParabolic_of_trace_sq htr hB1)
  have hux : u.idealValue x = 0 := idealValue_eq_zero_of_mapsTo_cap htr (fun e => hB1
    ((moebius_eq_one_iff B).2 (eq_one_or_eq_neg_one_of_moebiusAtInfinity fun w => congrFun e w)))
    hx hu
  obtain ⟨r, hr⟩ := exists_mem_modelGroup hd hi hφ himg hinv hB
  -- the two lifts agree up to sign
  let q : modelGroup φ H := p ^ (2 * a) * (⟨(r, B), hr⟩ ^ (2 * b))⁻¹
  have hq2 : q.1.2 = 1 := by
    show modelRight φ H q = 1
    simp only [q, map_mul, map_inv, map_zpow]
    rw [hAB]
    exact mul_inv_cancel _
  have hq1 : q.1.1 = 1 ∨ q.1.1 = -1 := eq_one_or_eq_neg_one_of_smul_eq
    (smul_eq_of_mem_modelGroup hi hφ q.2 fun w => by rw [hq2, moebiusAtInfinity_one])
  have hpr : (p.1.1 ^ (2 * a)) ^ (2 : ℤ) = (r ^ (2 * b)) ^ (2 : ℤ) := by
    have e : q.1.1 = p.1.1 ^ (2 * a) * (r ^ (2 * b))⁻¹ := by simp [q]
    rw [e, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at hq1
    rcases hq1 with e | e <;> rw [e] <;> simp
  rw [← zpow_mul, ← zpow_mul] at hpr
  refine sq_trace_le_four_of_peripheral hd hi (Φ := fun z => φ z) hφ (r := r) (B := B)
    (fun z => hr.2 z) htr hx hux ?_ (c := 1)
    (mul_ne_zero (mul_ne_zero two_ne_zero ha) two_ne_zero)
    (mul_ne_zero (mul_ne_zero two_ne_zero hb) two_ne_zero) (by simpa using hpr)
  rw [← himg] at hcap
  intro w hw
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hcap hw
  exact ⟨z, hz, e⟩

end Kleinian.Tile
