/-
A parabolic element fixing a point of the circle of a cap of a component is parabolic in its
model.
-/
import Canon.Lemmas.Kleinian.Tile.DeepCusp
import Canon.Lemmas.Hyperbolic.Reflection.CuspedPattern
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps

/-!
# Cusps at caps

A component which contains a cap, seen from a point of its circle, contains a half-plane.  So a
parabolic element fixing that point is parabolic, and not hyperbolic, in the model of the
component, and a parabolic preserving a cap fixes a point of its circle.

## Main results

* `Kleinian.Tile.exists_moebius_cap`: a cap seen from a point.
* `Kleinian.Tile.sq_trace_le_four_of_cap`: no accidental parabolic at the circle of a cap.
* `Kleinian.Tile.idealValue_eq_zero_of_mapsTo_cap`: a parabolic preserving a cap fixes a point
  of its circle.
-/

open Complex Filter Metric Set Topology Hyperbolic
open Kleinian.Uniformisation
open scoped MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Tile

/-- Seen from a point `x`, a cap is the cap of a plane whose leading coefficient is the value at
`x` of the plane. -/
theorem exists_moebius_cap (x : OnePoint ℂ) (u : Wall) :
    ∃ (M : SL(2, ℂ)) (w : Wall), moebiusAtInfinity M x = ∞ ∧ w.a = u.idealValue x ∧
      ∀ v : ℂ, moebiusAtInfinity M⁻¹ v ∈ u.cap ↔ w.boundaryValue v < 0 := by
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨1, u, moebiusAtInfinity_one _, rfl, fun v => ?_⟩
    rw [inv_one, moebiusAtInfinity_one]
    rfl
  | coe q =>
    let M : SL(2, ℂ) := ⟨!![0, -1; 1, -q], by simp [Matrix.det_fin_two_of]⟩
    have hn := u.normal
    let w : Wall :=
      { a := u.boundaryValue q
        b := -conj (u.b + (u.a : ℂ) * q)
        d := u.a
        normal := by
          simp only [Wall.boundaryValue, normSq_apply, neg_re, neg_im, mul_re, mul_im, add_re,
            add_im, conj_re, conj_im, ofReal_re, ofReal_im] at hn ⊢
          linear_combination hn }
    have hMe : (M : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, -q] := rfl
    have hMi : ((M⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![-q, 1; -1, 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hMe, Matrix.adjugate_fin_two]
      simp
    refine ⟨M, w, ?_, rfl, fun v => ?_⟩
    · exact moebiusAtInfinity_coe_pole (by simp [hMe])
    · rcases eq_or_ne v 0 with rfl | hv
      · rw [moebiusAtInfinity_coe_pole (by simp [hMi])]
        simp [w, Wall.cap, Wall.boundaryValue]
      · rw [moebiusAtInfinity_coe_div (by simp [hMi, hv])]
        show u.boundaryValue _ < 0 ↔ _
        have hval : w.boundaryValue v = normSq v * u.boundaryValue (q - 1 / v) := by
          have hv' : normSq v ≠ 0 := (normSq_pos.2 hv).ne'
          simp only [w, Wall.boundaryValue, normSq_apply, sub_re, sub_im, one_div, inv_re, inv_im,
            neg_re, neg_im, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re,
            ofReal_im] at hv' ⊢
          have hv'' : v.re ^ 2 + v.im ^ 2 ≠ 0 := by simpa [pow_two] using hv'
          field_simp
          ring
        rw [show (M⁻¹ 0 0 * v + M⁻¹ 0 1) / (M⁻¹ 1 0 * v + M⁻¹ 1 1) = q - 1 / v by
          simp [hMi]; field_simp; ring, hval]
        exact ⟨fun h => mul_neg_of_pos_of_neg (normSq_pos.2 hv) h, fun h =>
          neg_of_mul_neg_right h (normSq_nonneg v)⟩

/-- A matrix of trace `±2` fixing infinity acts by a translation. -/
theorem exists_translation_of_trace_sq {B : SL(2, ℂ)} (hB : B.val.trace ^ 2 = 4)
    (h : moebiusAtInfinity B ∞ = ∞) :
    ∃ t : ℂ, ∀ z : ℂ, moebiusAtInfinity B z = ((z + t : ℂ) : OnePoint ℂ) := by
  have hc : B 1 0 = 0 := by
    by_contra hc
    rw [moebiusAtInfinity_infty, if_neg hc] at h
    exact OnePoint.coe_ne_infty _ h
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact B.2
  rw [hc, mul_zero, sub_zero] at hdet
  rw [Matrix.trace_fin_two] at hB
  have hsq : (B 0 0 - B 1 1) ^ 2 = 0 := by linear_combination hB - 4 * hdet
  have heq : B 0 0 = B 1 1 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
  have hd : B 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  refine ⟨B 0 1 / B 1 1, fun z => ?_⟩
  rw [moebiusAtInfinity_coe_div (by simp [hc, hd]), hc, heq, zero_mul, zero_add]
  congr 1
  field_simp

/-- Conjugation keeps the trace. -/
theorem trace_sq_conj (M B : SL(2, ℂ)) :
    (M * B * M⁻¹).val.trace ^ 2 = B.val.trace ^ 2 := by
  have h : ((M⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * M = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← mul_assoc, h, one_mul]

/-- **No accidental parabolic at the circle of a cap.**  Let `Φ` be a map of the upper half-plane,
univalent in some coordinates, which carries `f` to a matrix `B` of trace `±2`.  If the image
contains a cap whose circle passes through a fixed point of `B`, then `f` is not hyperbolic. -/
theorem sq_trace_le_four_of_cap {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hi : InjOn h {z | 0 < z.im}) {Φ : ℂ → OnePoint ℂ} {C : SL(2, ℂ)}
    (hΦ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity C (Φ z) = h z) {f : SL(2, ℝ)} {B : SL(2, ℂ)}
    (hfB : ∀ z : UpperHalfPlane,
      Φ ((f • z : UpperHalfPlane) : ℂ) = moebiusAtInfinity B (Φ z))
    (hB : B.val.trace ^ 2 = 4) {x : OnePoint ℂ} (hx : moebiusAtInfinity B x = x) {u : Wall}
    (hux : u.idealValue x = 0) (hcap : u.cap ⊆ Φ '' {z | 0 < z.im}) :
    (f 0 0 + f 1 1) ^ 2 ≤ 4 := by
  by_contra htr
  obtain ⟨M, w, hMx, hwa, hM⟩ := exists_moebius_cap x u
  have hΦi : InjOn Φ {z | 0 < z.im} := fun z hz z' hz' e =>
    hi hz hz' (OnePoint.coe_eq_coe.1 (by rw [← hΦ z hz, ← hΦ z' hz', e]))
  -- the fixed point is not in the image
  have hxim : ∀ z : ℂ, 0 < z.im → Φ z ≠ x := fun z hz e => by
    set p : UpperHalfPlane := ⟨z, hz⟩
    have h1 : ((f • p : UpperHalfPlane) : ℂ) = z :=
      hΦi (f • p).im_pos hz (by rw [hfB]; exact (congrArg _ e).trans (hx.trans e.symm))
    have h2 := sq_trace_sub_four_mul_le f p
    rw [h1, show ((p : UpperHalfPlane) : ℂ) = z from rfl, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_comm, ← le_div_iff₀' (mul_pos p.im_pos (f • p).im_pos), zero_div] at h2
    exact htr (by linarith)
  set m : SL(2, ℂ) := M * C⁻¹
  have hm : ∀ z : ℂ, 0 < z.im →
      moebiusAtInfinity m (h z : OnePoint ℂ) = moebiusAtInfinity M (Φ z) := fun z hz => by
    simp only [m]
    rw [← hΦ z hz, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  have hMi : Function.Injective (moebiusAtInfinity M) := (moebiusHomeomorph M).injective
  have hden : ∀ z : ℂ, 0 < z.im → m 1 0 * h z + m 1 1 ≠ 0 := fun z hz e =>
    hxim z hz (hMi (by rw [← hm z hz, moebiusAtInfinity_coe_pole e, hMx]))
  set g : ℂ → ℂ := fun z => (m 0 0 * h z + m 0 1) / (m 1 0 * h z + m 1 1)
  have hg : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity M (Φ z) = g z := fun z hz => by
    rw [← hm z hz, moebiusAtInfinity_coe_div (hden z hz)]
  have hgd : DifferentiableOn ℂ g {z | 0 < z.im} :=
    ((hd.const_mul _).add_const _).div ((hd.const_mul _).add_const _) hden
  have hgi : InjOn g {z | 0 < z.im} := fun z hz z' hz' e =>
    hΦi hz hz' (hMi (by rw [hg z hz, hg z' hz', e]))
  obtain ⟨t, ht⟩ := exists_translation_of_trace_sq ((trace_sq_conj M B).trans hB)
    (show moebiusAtInfinity (M * B * M⁻¹) ∞ = ∞ by
      conv_lhs => rw [← hMx]
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hx, hMx])
  have hgf : ∀ z : UpperHalfPlane, g ((f • z : UpperHalfPlane) : ℂ) = g z + t := fun z => by
    rw [← OnePoint.coe_eq_coe, ← hg _ (f • z).im_pos, ← ht, ← hg _ z.im_pos, hfB,
      moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  have hwb : w.b ≠ 0 := fun e => by
    have := w.normal
    rw [hwa, hux, e] at this
    simp at this
  refine htr (sq_trace_le_four_of_halfPlane_subset hgd hgi hgf (a := -w.b) (r := w.d / 2)
    (neg_ne_zero.2 hwb) fun v hv => ?_)
  have hv' : w.boundaryValue v < 0 := by
    simp only [mem_ofPred_eq, map_neg, mul_neg, neg_re] at hv
    rw [Wall.boundaryValue, hwa, hux, zero_mul, zero_add, mul_comm (conj w.b)]
    linarith
  obtain ⟨z, hz, hzv⟩ := hcap ((hM v).2 hv')
  refine ⟨z, hz, OnePoint.coe_eq_coe.1 ?_⟩
  rw [← hg z hz, hzv]
  simpa using moebiusAtInfinity_inv_apply M⁻¹ (v : OnePoint ℂ)

/-- A nontrivial parabolic preserving a cap fixes a point of its circle. -/
theorem idealValue_eq_zero_of_mapsTo_cap {B : SL(2, ℂ)} (hB : B.val.trace ^ 2 = 4)
    (hne : moebiusAtInfinity B ≠ id) {x : OnePoint ℂ} (hx : moebiusAtInfinity B x = x) {u : Wall}
    (hu : ∀ p, moebiusAtInfinity B p ∈ u.cap ↔ p ∈ u.cap) : u.idealValue x = 0 := by
  obtain ⟨M, w, hMx, hwa, hM⟩ := exists_moebius_cap x u
  obtain ⟨t, ht⟩ := exists_translation_of_trace_sq ((trace_sq_conj M B).trans hB)
    (show moebiusAtInfinity (M * B * M⁻¹) ∞ = ∞ by
      conv_lhs => rw [← hMx]
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hx, hMx])
  have ht0 : t ≠ 0 := fun e => hne <| funext fun p => by
    have hfix : ∀ q, moebiusAtInfinity (M * B * M⁻¹) q = q := fun q => by
      induction q using OnePoint.rec with
      | infty =>
        conv_lhs => rw [← hMx]
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hx, hMx]
      | coe q => rw [ht, e, add_zero]
    have := hfix (moebiusAtInfinity M p)
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply] at this
    exact (moebiusHomeomorph M).injective this
  have hinv : ∀ v : ℂ, w.boundaryValue (v + t) < 0 ↔ w.boundaryValue v < 0 := fun v => by
    rw [← hM, ← hM, ← ht, ← hu (moebiusAtInfinity M⁻¹ v), moebiusAtInfinity_mul,
      moebiusAtInfinity_mul]
    simp [moebiusAtInfinity_inv_apply]
  by_contra hα
  rw [← hwa] at hα
  set c : ℂ := -w.b / (w.a : ℂ)
  have hn := w.normal
  have hc : ∀ v : ℂ, w.boundaryValue (c + v) = w.a * normSq v - 1 / w.a := fun v => by
    simp only [Wall.boundaryValue, c, normSq_apply, add_re, add_im, neg_re, neg_im, mul_re,
      conj_re, conj_im, div_ofReal_re, div_ofReal_im] at hn ⊢
    field_simp
    linear_combination -hn
  have hiter : ∀ (v : ℂ) (k : ℕ), w.boundaryValue (v + (k : ℂ) * t) < 0 ↔
      w.boundaryValue v < 0 := fun v k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← hinv (v + (k : ℂ) * t), Nat.cast_succ, add_mul, one_mul, add_assoc]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (|w.a| * ‖t‖))
  have hbig : 1 < w.a ^ 2 * normSq ((k : ℂ) * t) := by
    have h1 : 1 < |w.a| * ‖(k : ℂ) * t‖ := by
      rw [norm_mul, Complex.norm_natCast]
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith
    calc (1 : ℝ) < (|w.a| * ‖(k : ℂ) * t‖) ^ 2 := one_lt_pow₀ h1 two_ne_zero
      _ = _ := by rw [mul_pow, sq_abs, Complex.sq_norm]
  have h0 := hc 0
  have hk' := hc ((k : ℂ) * t)
  have hiff := hiter c k
  rw [add_zero, map_zero, mul_zero, zero_sub] at h0
  rw [hk', h0] at hiff
  have e1 : w.a * (-(1 / w.a)) = -1 := by field_simp
  have e2 : 0 < w.a * (w.a * normSq ((k : ℂ) * t) - 1 / w.a) := by
    rw [mul_sub, show w.a * (1 / w.a) = 1 by field_simp, ← mul_assoc, ← pow_two]
    linarith
  rcases lt_or_gt_of_ne hα with hα' | hα'
  · nlinarith [hiff.1 (neg_of_mul_pos_right e2 hα'.le)]
  · nlinarith [hiff.2 (neg_of_mul_neg_right (e1.le.trans_lt neg_one_lt_zero) hα'.le)]

end Kleinian.Tile
