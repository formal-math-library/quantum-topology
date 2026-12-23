/-
The twist in the frame of the first translation of the square.
-/
import Canon.Lemmas.FurtherTheory.TorusTwistFormula
import Canon.Lemmas.Teichmuller.Penner.WPAuxiliaryLoops

/-!
# The frame of a translation of the square

In a frame of the first translation of the square over the once-punctured torus the two partners
have their fixed points on the two sides of the axis, and the displacement of their feet is the
closed form of the twist.

## Main statements

* `FurtherTheory.TorusTwist.frame_values`: the feet of the partners and their displacement.
-/

open Matrix Teichmuller
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.TorusTwist

variable {v : ℝ × ℝ} {a b c : ℝ}

/-- The entries in the frame: the signs, and the twist as a function of the traces. -/
theorem scalar_values (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {p q r s e f k v₁ v₂ : ℝ}
    (hk : 0 < k) (hkey : k * (a * b * c) = a ^ 2 + b ^ 2 + c ^ 2) (hef : e * f = 1) (hlt : f < e)
    (hf : 0 < f) (hsum : e + f = k * a) (hpB : p + s = k * b) (hpC : e * p + f * s = k * c)
    (hdet : p * s - q * r = 1) (h1 : v₁ * v₂ * (f - e) < 0)
    (h2 : 0 < (p * v₁ + q * v₂) * (r * v₁ + s * v₂) * (f - e)) :
    0 < p ∧ 0 < s ∧ q < 0 ∧ r < 0 ∧
      (p * s * f - q * r * e) * (p * s * e - q * r * f) < 0 ∧
      2 * Real.arsinh ((c ^ 2 - a ^ 2 - b ^ 2) / (2 * (a * c))) = Real.log (p / s) := by
  have hsq : 0 < (e - f) ^ 2 := pow_pos (sub_pos.2 hlt) 2
  have hps : p * s * (e - f) ^ 2 = (e + f) ^ 2 := by
    have h1 : (e - f) * p = k * c - f * (k * b) := by linear_combination hpC - f * hpB
    have h2 : (e - f) * s = e * (k * b) - k * c := by linear_combination e * hpB - hpC
    calc p * s * (e - f) ^ 2 = ((e - f) * p) * ((e - f) * s) := by ring
      _ = (k * c - f * (k * b)) * (e * (k * b) - k * c) := by rw [h1, h2]
      _ = (e + f) ^ 2 := by
        linear_combination (k ^ 2 * b * c - (e + f) - k * a) * hsum + k ^ 2 * hkey -
          k ^ 2 * b ^ 2 * hef
  have hps1 : 1 < p * s := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) hsq.le]
  have hp : 0 < p ∧ 0 < s := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (zero_lt_one.trans hps1) with h | h
    · exact h
    · nlinarith [mul_pos hk hb]
  have hqr : 0 < q * r := by linarith
  have h12 : 0 < v₁ * v₂ := by nlinarith
  have hr : r < 0 := by
    by_contra h
    have h' : 0 < r := (not_lt.1 h).lt_of_ne fun e' => by simp [← e'] at hqr
    have hq' : 0 < q := pos_of_mul_pos_left hqr h'.le
    have hexp : 0 < (p * v₁ + q * v₂) * (r * v₁ + s * v₂) := by
      have e1 : (p * v₁ + q * v₂) * (r * v₁ + s * v₂) =
          p * r * v₁ ^ 2 + (p * s + q * r) * (v₁ * v₂) + q * s * v₂ ^ 2 := by ring
      rw [e1]
      have := mul_nonneg (mul_pos hp.1 h').le (sq_nonneg v₁)
      have := mul_nonneg (mul_pos hq' hp.2).le (sq_nonneg v₂)
      have := mul_pos (add_pos (mul_pos hp.1 hp.2) hqr) h12
      linarith
    nlinarith [mul_pos hexp (sub_pos.2 hlt)]
  refine ⟨hp.1, hp.2, neg_of_mul_pos_left hqr hr.le, hr, ?_, ?_⟩
  · have h : q * r * (e - f) ^ 2 = 4 := by
      linear_combination hps - (e - f) ^ 2 * hdet + 4 * hef
    have e1 : (p * s * f - q * r * e) * (p * s * e - q * r * f) =
        ((p * s) ^ 2 + (q * r) ^ 2) * (e * f) - p * s * (q * r) * (e ^ 2 + f ^ 2) := by ring
    rw [e1, hef, show p * s = 1 + q * r by linarith]
    nlinarith
  · set ρ := p / s with hρ
    have hρ0 : 0 < ρ := div_pos hp.1 hp.2
    set E := Real.exp (Real.log ρ / 2) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE2 : E ^ 2 = ρ := by
      rw [hE, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Real.exp_log hρ0]
    have hEs : E * s * (e - f) = e + f := by
      refine (pow_left_inj₀ (mul_pos (mul_pos hE0 hp.2) (sub_pos.2 hlt)).le
        (by linarith) two_ne_zero).1 ?_
      rw [← hps, mul_pow, mul_pow, hE2, hρ]
      field_simp [hp.2.ne']
    have hX : Real.sinh (Real.log ρ / 2) = (c ^ 2 - a ^ 2 - b ^ 2) / (2 * (a * c)) := by
      have h1 : (E - E⁻¹) / 2 = (p - s) * (e - f) / (2 * (e + f)) := by
        rw [← hEs]
        have := (sub_pos.2 hlt).ne'
        have := hp.2.ne'
        field_simp
        rw [hE2, hρ]
        field_simp
      rw [Real.sinh_eq, Real.exp_neg, ← hE, h1,
        show (p - s) * (e - f) = 2 * (k * c) - (e + f) * (k * b) by
          linear_combination 2 * hpC - (e + f) * hpB, hsum]
      field_simp
      linear_combination (-1) * hkey
    rw [← hX, Real.arsinh_sinh]
    ring

/-- The matrix of a partner in a frame in which the first matrix is a dilation. -/
theorem partner_entries (P : SL(2, ℝ)) (t : ℝ) :
    (P * (dil t)⁻¹ * P⁻¹) 0 0 =
        P 0 0 * P 1 1 * Real.exp (-t) - P 0 1 * P 1 0 * Real.exp t ∧
      (P * (dil t)⁻¹ * P⁻¹) 0 1 = P 0 0 * P 0 1 * (Real.exp t - Real.exp (-t)) ∧
      (P * (dil t)⁻¹ * P⁻¹) 1 0 = -(P 1 0 * P 1 1 * (Real.exp t - Real.exp (-t))) ∧
      (P * (dil t)⁻¹ * P⁻¹) 1 1 =
        P 0 0 * P 1 1 * Real.exp t - P 0 1 * P 1 0 * Real.exp (-t) ∧
      (P⁻¹ * (dil t)⁻¹ * P) 0 0 =
        P 0 0 * P 1 1 * Real.exp (-t) - P 0 1 * P 1 0 * Real.exp t ∧
      (P⁻¹ * (dil t)⁻¹ * P) 0 1 = -(P 1 1 * P 0 1 * (Real.exp t - Real.exp (-t))) ∧
      (P⁻¹ * (dil t)⁻¹ * P) 1 0 = P 1 0 * P 0 0 * (Real.exp t - Real.exp (-t)) ∧
      (P⁻¹ * (dil t)⁻¹ * P) 1 1 =
        P 0 0 * P 1 1 * Real.exp t - P 0 1 * P 1 0 * Real.exp (-t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, dil_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
     ring)

/-- **The frame of the first translation.**  The partner above has its fixed points on the left,
the one below on the right, both move the axis to an unlinked one, and the displacement of
their feet is the twist. -/
theorem frame_values (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {MA MB g : SL(2, ℝ)} {t : ℝ}
    (ht : 0 < t) (hg : ∀ z : UpperHalfPlane, MA • g • z = g • dil t • z)
    (hA : MA 0 0 + MA 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * a)
    (hB : MB 0 0 + MB 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * b)
    (hAB : (MA * MB) 0 0 + (MA * MB) 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * c)
    (hv : vecDet v (mobVec MA v) < 0)
    (hw : 0 < vecDet (mobVec MB v) (mobVec MA (mobVec MB v))) :
    let HL := g⁻¹ * (MB * MA⁻¹ * MB⁻¹) * g
    let HR := g⁻¹ * (MB⁻¹ * MA⁻¹ * MB) * g
    0 < HL 0 0 * HL 0 1 * HL 1 0 * HL 1 1 ∧ 0 < HR 0 0 * HR 0 1 * HR 1 0 * HR 1 1 ∧
      IsFootOf HL (-1) (footHeight HL) ∧ IsFootOf HR 1 (footHeight HR) ∧
      Real.log (footHeight HL) - Real.log (footHeight HR) = torusTwist ![a, b, c] := by
  intro HL HR
  set k := (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) with hk
  have hkpos : 0 < k := by positivity
  set P := g⁻¹ * MB * g with hP
  set D := g⁻¹ * MA * g with hD
  have htr : ∀ M : SL(2, ℝ), (g⁻¹ * M * g) 0 0 + (g⁻¹ * M * g) 1 1 = M 0 0 + M 1 1 := fun M => by
    rw [← Matrix.trace_fin_two, ← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, mul_inv_cancel,
      one_mul]
  have hDd : D = dil t := by
    rcases eq_or_eq_neg_of_forall_smul (A := D) (B := dil t) (fun z => by
      rw [hD, mul_smul, mul_smul, hg, inv_smul_smul]) with e | e
    · exact e
    · exfalso
      have h := htr MA
      rw [← hD, e, hA] at h
      simp [dil_apply] at h
      nlinarith [mul_pos hkpos ha, Real.exp_pos t, Real.exp_pos (-t)]
  have hHL : HL = P * (dil t)⁻¹ * P⁻¹ := by rw [← hDd]; simp only [HL, P, D]; group
  have hHR : HR = P⁻¹ * (dil t)⁻¹ * P := by rw [← hDd]; simp only [HR, P, D]; group
  obtain ⟨l00, l01, l10, l11, r00, r01, r10, r11⟩ := partner_entries P t
  rw [← hHL] at l00 l01 l10 l11
  rw [← hHR] at r00 r01 r10 r11
  have hmov : ∀ (M : SL(2, ℝ)) (u : ℝ × ℝ),
      mobVec (g⁻¹ * M * g) (mobVec g⁻¹ u) = mobVec g⁻¹ (mobVec M u) := fun M u => by
    rw [← mobVec_mul, ← mobVec_mul, mul_inv_cancel_right]
  have h1 : vecDet (mobVec g⁻¹ v) (mobVec D (mobVec g⁻¹ v)) < 0 := by
    rwa [hD, hmov, vecDet_mobVec]
  have h2 : 0 < vecDet (mobVec P (mobVec g⁻¹ v)) (mobVec D (mobVec P (mobVec g⁻¹ v))) := by
    rwa [hP, hD, hmov, hmov, vecDet_mobVec]
  rw [hDd] at h1 h2
  generalize mobVec g⁻¹ v = v' at h1 h2
  simp only [mobVec, vecDet, dil_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, add_zero,
    zero_add] at h1 h2
  have hkey : k * (a * b * c) = a ^ 2 + b ^ 2 + c ^ 2 := by rw [hk]; field_simp
  obtain ⟨hp, hs, hq, hr, hneg, htw⟩ := scalar_values ha hb hc (p := P 0 0) (q := P 0 1)
    (r := P 1 0) (s := P 1 1) (e := Real.exp t) (f := Real.exp (-t)) (v₁ := v'.1) (v₂ := v'.2)
    hkpos hkey (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    (Real.exp_lt_exp.2 (by linarith)) (Real.exp_pos _)
    (by rw [← hA, ← htr MA, ← hD, hDd]; simp [dil_apply])
    ((htr MB).trans hB)
    (by
      rw [← hAB, ← htr (MA * MB), show g⁻¹ * (MA * MB) * g = D * P by rw [hD, hP]; group, hDd]
      simp [dil_apply, Matrix.mul_apply, Fin.sum_univ_two])
    (by rw [← Matrix.det_fin_two, P.2])
    (by linarith) (by linarith)
  set e := Real.exp t
  set f := Real.exp (-t)
  have hef' : 0 < e - f := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have hrp : P 1 0 * P 0 0 < 0 := mul_neg_of_neg_of_pos hr hp
  have hrs : P 1 0 * P 1 1 < 0 := mul_neg_of_neg_of_pos hr hs
  have hpq : P 0 0 * P 0 1 < 0 := mul_neg_of_pos_of_neg hp hq
  have hsq' : P 1 1 * P 0 1 < 0 := mul_neg_of_pos_of_neg hs hq
  set rl := P 0 0 * P 0 1 / (P 1 0 * P 1 1) with hrl
  set rr := P 1 1 * P 0 1 / (P 1 0 * P 0 0) with hrr
  have hrl0 : 0 < rl := div_pos_of_neg_of_neg hpq hrs
  have hrr0 : 0 < rr := div_pos_of_neg_of_neg hsq' hrp
  have el : |HL 0 1 / HL 1 0| = rl := by
    rw [l01, l10, ← neg_mul, mul_div_mul_right _ _ hef'.ne', div_neg, abs_neg, ← hrl,
      abs_of_pos hrl0]
  have er : |HR 0 1 / HR 1 0| = rr := by
    rw [r01, r10, ← neg_mul, mul_div_mul_right _ _ hef'.ne', neg_div, abs_neg, ← hrr,
      abs_of_pos hrr0]
  have hprod : 0 < (P 0 0 * P 1 1 + P 0 1 * P 1 0) * (e - f) ^ 2 :=
    mul_pos (add_pos (mul_pos hp hs) (mul_pos_of_neg_of_neg hq hr)) (pow_pos hef' 2)
  have hmain : ∀ x y : ℝ, x * y < 0 →
      0 < (P 0 0 * P 1 1 * f - P 0 1 * P 1 0 * e) * x * y *
        (P 0 0 * P 1 1 * e - P 0 1 * P 1 0 * f) := fun x y h => by
    linarith [mul_pos_of_neg_of_neg h hneg]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [l00, l01, l10, l11]
    refine hmain _ _ ?_
    linarith [mul_pos (mul_pos_of_neg_of_neg hpq hrs) (pow_pos hef' 2)]
  · rw [r00, r01, r10, r11]
    refine hmain _ _ ?_
    linarith [mul_pos (mul_pos_of_neg_of_neg hsq' hrp) (pow_pos hef' 2)]
  · rw [footHeight_sq hrl0 el, l01, l10, hrl]
    have := hr.ne
    have := hs.ne'
    field_simp
  · rw [l00, l10, l11]
    linarith [mul_neg_of_neg_of_pos hrs hprod]
  · rw [footHeight_sq hrr0 er, r01, r10, hrr]
    have := hr.ne
    have := hp.ne'
    field_simp
  · rw [r00, r10, r11]
    linarith [mul_neg_of_neg_of_pos hrp hprod]
  · simp only [footHeight, Real.log_exp, el, er]
    have hdiff : Real.log rl - Real.log rr = 2 * Real.log (P 0 0 / P 1 1) := by
      rw [← Real.log_div hrl0.ne' hrr0.ne', ← Nat.cast_ofNat, ← Real.log_pow]
      congr 1
      rw [hrl, hrr]
      have := hq.ne
      have := hr.ne
      field_simp
    show _ = 2 * Real.arsinh ((c ^ 2 - a ^ 2 - b ^ 2) / (2 * (a * c)))
    linarith

end FurtherTheory.TorusTwist

end
