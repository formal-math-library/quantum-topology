import Canon.Lemmas.Homfly.SymmetricColoured.Interpolation
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.PhaseFamily
import Canon.Lemmas.QuiverSeries.RationalForm.Framing
import Canon.Lemmas.QuiverSeries.Specialization
import Mathlib.Analysis.Complex.Basic

/-!
# From a family with phases to a quiver with a known number of vertices

A sequence in quiver form over `ℚ(a, q)` is, in every framing, the specialised motivic series of a
symmetric matrix. When all vertices have the same phase, the first term of the sequence at `a = 1`,
`q = i` is the number of vertices times a power of `i`.
-/

noncomputable section

open Finset Homfly KnotsQuivers QuiverSeries
open Homfly.SymColour (Specialises powHom specialises_a specialises_q)

namespace FurtherTheorems.KnotsQuivers

/-- The term of total one of a sum over exponent vectors is a sum over the vertices. -/
theorem sum_piAntidiag_one {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (F : (ι → ℕ) → M) : ∑ d ∈ piAntidiag univ 1, F d = ∑ i, F (Pi.single i 1) := by
  have h : piAntidiag univ 1 = univ.image fun i : ι => (Pi.single i 1 : ι → ℕ) := by
    ext d
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true, mem_image, true_and]
    refine ⟨fun hd => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hd.trans_ne one_ne_zero)
      rw [← Finset.add_sum_erase univ d (mem_univ i)] at hd
      have h0 : ∑ j ∈ univ.erase i, d j = 0 := by omega
      refine ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hj]
        exact (Finset.sum_eq_zero_iff.1 h0 j (mem_erase.2 ⟨hj, mem_univ j⟩)).symm
    · rintro ⟨i, rfl⟩
      simp
  rw [h, Finset.sum_image fun i _ j _ hij => ?_]
  by_contra hne
  simpa [hne] using congrFun hij i

/-- A sum of `m` monomials with the same phase has norm `m` at `a = 1`, `q = i`. -/
theorem norm_eq_of_phase {X : AQField} {m : ℕ} {x y C : Fin m → ℤ} {c : ZMod 4}
    (hc : ∀ i, ((C i - x i : ℤ) : ZMod 4) = c)
    (h : X = ∑ i, (-(AQField.q : AQField)) ^ x i * ((AQField.a : AQField) ^ 2) ^ y i *
      (AQField.q : AQField) ^ C i) {v : ℂ}
    (hv : Specialises (MvPolynomial.aeval ![1, Complex.I]) X v) : ‖v‖ = m := by
  have ha : Specialises (MvPolynomial.aeval ![1, Complex.I]) (AQField.a : AQField) 1 := by
    simpa [powHom] using specialises_a (Units.mk0 Complex.I Complex.I_ne_zero) 0
  have hq : Specialises (MvPolynomial.aeval ![1, Complex.I]) (AQField.q : AQField) Complex.I := by
    simpa [powHom] using specialises_q (Units.mk0 Complex.I Complex.I_ne_zero) 0
  have hterm (i : Fin m) : (-Complex.I) ^ x i * (1 ^ 2) ^ y i * Complex.I ^ C i =
      Complex.I ^ c.val := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (C i - x i - c.val) 4).1 (by
      rw [Int.cast_sub, hc, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
    rw [← Complex.inv_I, inv_zpow', one_pow, one_zpow, mul_one, ← zpow_add₀ Complex.I_ne_zero,
      show -x i + C i = c.val + (4 : ℕ) * k by omega, zpow_add₀ Complex.I_ne_zero, zpow_mul,
      zpow_natCast, zpow_natCast, Complex.I_pow_four, one_zpow, mul_one]
  have := Specialises.sum univ fun i _ => (((hq.neg.zpow (neg_ne_zero.2 Complex.I_ne_zero)
    (x i)).mul ((ha.pow 2).zpow (by simp) (y i))).mul (hq.zpow Complex.I_ne_zero (C i)))
  rw [← h] at this
  rw [hv.unique this, Finset.sum_congr rfl fun i _ => hterm i]
  simp

/-- A product of powers of monomials. -/
theorem prod_monomial_pow {ι K : Type*} [Fintype ι] [Field K] {q a : K} (hq : q ≠ 0) (ha : a ≠ 0)
    (s α β : ι → ℤ) (d : ι → ℕ) : ∏ i, ((-1) ^ s i * a ^ α i * q ^ β i) ^ d i =
      (-1) ^ (∑ i, s i * d i) * a ^ (∑ i, α i * d i) * q ^ (∑ i, β i * d i) := by
  rw [zpow_sum (neg_ne_zero.2 one_ne_zero), zpow_sum ha, zpow_sum hq, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp only [mul_pow, zpow_mul, zpow_natCast]

/-- A sequence in quiver form with one phase is in every framing the series of a symmetric matrix,
with as many vertices as the norm of its first term at `a = 1`, `q = i`. -/
theorem IsPhaseFamily.exists_specializedSeries {P : ℕ → AQField} {c : ZMod 4}
    (hP : IsPhaseFamily (AQField.q : AQField) ((AQField.a : AQField) ^ 2) (fun _ : Fin 1 => c)
      fun g => P (g 0) / qPochhammerSelf ((AQField.q : AQField) ^ 2) (g 0)) {p : ℕ} {v : ℂ}
    (hv : Specialises (MvPolynomial.aeval ![1, Complex.I]) (P 1) v) (hp : ‖v‖ = p) :
    ∃ f₀ : ℤ, ∀ f : ℤ, ∃ (C : Matrix (Fin p) (Fin p) ℤ) (α β : Fin p → ℤ),
      C.IsSymm ∧ (f₀ ≤ f → ∀ i j, 0 ≤ C i j) ∧
      specializedSeries C (fun i =>
          (((-1) ^ (C i i + β i) * AQField.a ^ α i * AQField.q ^ β i : AQFieldˣ) : AQField)) =
        PowerSeries.mk fun j => P j *
          ((((-1) ^ j * AQField.a ^ j * AQField.q ^ (j * (j - 1)) : AQFieldˣ) ^ f : AQFieldˣ) :
            AQField) / qPochhammerSelf ((AQField.q : AQField) ^ 2) j := by
  set q : AQField := (AQField.q : AQField)
  set a : AQField := (AQField.a : AQField)
  obtain ⟨m, x, y, C, hC, hc, h⟩ := hP.exists_sum (R := fun r => P r / qPochhammerSelf (q ^ 2) r)
  have hq0 : q ≠ 0 := AQField.q.ne_zero
  have ha0 : a ≠ 0 := AQField.a.ne_zero
  obtain rfl : m = p := by
    have hne : qPochhammerSelf (q ^ 2) 1 ≠ 0 := qPochhammerSelf_ne_zero (fun n hn => by
      rw [← pow_mul]; exact aq_q_pow_ne_one _ (by omega)) 1
    have hw (i : Fin m) : quiverWeight q (Pi.single i 1) = (qPochhammerSelf (q ^ 2) 1)⁻¹ := by
      rw [quiverWeight, Finset.prod_eq_single_of_mem i (mem_univ i) fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, qPochhammerSelf_zero', inv_one], Pi.single_eq_same]
    have h1 := h 1
    simp only [sum_piAntidiag_one, hw] at h1
    rw [← Finset.sum_mul, div_eq_mul_inv, mul_left_inj' (inv_ne_zero hne)] at h1
    refine Nat.cast_injective (R := ℝ) ((norm_eq_of_phase hc (y := y) ?_ hv).symm.trans hp)
    rw [h1]
    simp [Pi.single_apply, q, a]
  obtain ⟨f₀, hf₀⟩ := (Set.finite_range fun p : Fin m × Fin m => -C p.1 p.2).bddAbove
  refine ⟨f₀, fun f => ⟨C + Matrix.of fun _ _ => f, fun i => 2 * y i + f,
    fun i => x i - f, hC.add rfl, fun hf i j => ?_, PowerSeries.ext fun r => ?_⟩⟩
  · have := hf₀ ⟨(i, j), rfl⟩
    simp only [Matrix.add_apply, Matrix.of_apply] at this ⊢
    omega
  · rw [coeff_specializedSeries, PowerSeries.coeff_mk, mul_div_right_comm, h, Finset.sum_mul]
    refine Finset.sum_nbij' (fun d => (d : Fin m → ℕ)) (fun d => Finsupp.equivFunOnFinite.symm d)
      (fun d hd => ?_) (fun d hd => ?_) (fun d _ => Finsupp.equivFunOnFinite.symm_apply_apply d)
      (fun d _ => rfl) (fun d hd => ?_)
    · simp only [mem_piAntidiag, mem_finsuppAntidiag] at hd ⊢
      exact ⟨hd.1, fun i _ => mem_univ i⟩
    · simp only [mem_piAntidiag, mem_finsuppAntidiag] at hd ⊢
      exact ⟨hd.1, subset_univ _⟩
    · have hr : (r : ℤ) = ∑ i, (d i : ℤ) := by
        rw [← (mem_finsuppAntidiag.1 hd).1]; push_cast; rfl
      have hrr : ((r * (r - 1) : ℕ) : ℤ) = r * r - r := by
        rcases r with _ | r <;> [rfl; (push_cast [Nat.add_sub_cancel]; ring)]
      set C' : Matrix (Fin m) (Fin m) ℤ := C + Matrix.of fun _ _ => f with hC'
      have hN : quadraticForm C' d = (∑ i, ∑ j, C i j * d i * d j) + f * (r * r) := by
        rw [hr, Finset.sum_mul_sum]
        simp only [quadraticForm, dotProduct, Matrix.mulVec, Finset.mul_sum, hC', Matrix.add_apply,
          Matrix.of_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hsign : (-1 : AQField) ^ quadraticForm C' d *
          (-1) ^ (∑ i, (C' i i + (x i - f)) * d i) = (-1) ^ (∑ i, x i * d i) * (-1) ^ (r * f) := by
        rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
        refine neg_one_zpow_congr_of_zmod ?_
        have hpar : ((quadraticForm C' d : ℤ) : ZMod 2) = ((∑ i, C' i i * d i : ℤ) : ZMod 2) :=
          quadForm_parity C' (hC.add rfl) fun i => (d i : ℤ)
        rw [Int.cast_add, hpar, ← Int.cast_add]
        refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2 ⟨r * f - ∑ i, C' i i * d i, ?_⟩
        simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← hr]
        push_cast
        ring
      have hα : ∑ i, (2 * y i + f) * (d i : ℤ) = 2 * (∑ i, y i * d i) + r * f := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← hr, mul_assoc]
        ring
      have hβ : ∑ i, (x i - f) * (d i : ℤ) = (∑ i, x i * d i) - r * f := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr]
        ring
      simp only [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one]
      rw [prod_monomial_pow hq0 ha0, hα, hβ, quiverWeight, Finset.prod_inv_distrib,
        div_eq_mul_inv, mul_right_comm _ (∏ i, qPochhammerSelf (q ^ 2) (d i))⁻¹]
      refine congrArg (· * _) ?_
      rw [neg_eq_neg_one_mul q, mul_zpow, mul_zpow, mul_zpow, mul_zpow,
        ← zpow_natCast (-1 : AQField) r, ← zpow_natCast a r, ← zpow_natCast q (r * (r - 1)),
        ← zpow_natCast a 2, hrr, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, zpow_add₀ ha0,
        zpow_sub₀ hq0, sub_mul, zpow_sub₀ hq0, show (r : ℤ) * r * f = f * (r * r) by ring]
      have hqN : q ^ quadraticForm C' d =
          q ^ (∑ i, ∑ j, C i j * d i * d j) * q ^ (f * ((r : ℤ) * r)) := by
        rw [hN, zpow_add₀ hq0]
      rw [hqN]
      push_cast
      linear_combination (q ^ (∑ i, ∑ j, C i j * d i * d j) * q ^ (f * ((r : ℤ) * r)) *
        a ^ (2 * ∑ i, y i * (d i : ℤ)) * a ^ ((r : ℤ) * f) * q ^ (∑ i, x i * (d i : ℤ)) /
          q ^ ((r : ℤ) * f)) * hsign

end FurtherTheorems.KnotsQuivers
