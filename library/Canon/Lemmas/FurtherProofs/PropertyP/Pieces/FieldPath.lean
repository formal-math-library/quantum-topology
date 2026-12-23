/-
Families of complex structures with one parameter are conjugate to a constant one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ConjugateFields
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Algebra
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap

/-!
# Families of complex structures

Left multiplication by a quaternion `q` with `q * q = -1` is a complex structure.  A smooth function
of `(a, b)` with such values, where `a` is a real number, is conjugate to a constant, since for
`b = 0` it misses a point of the two-sphere.  The conjugation has every period of the function in
the variable `a`.

## Main results

* `FurtherProofs.PropertyP.exists_conj_unitI`
-/

open scoped Manifold ContDiff Quaternion
open Set Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **Complex structures over a circle.**  A smooth family of complex structures with one parameter
is conjugate to a constant one, and the conjugation has all periods of the family. -/
theorem exists_conj_unitI {q : ℝ × B → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q) (hq1 : ∀ p, q p * q p = -1) :
    ∃ w : ℝ × B → ℍ[ℝ], ContDiff ℝ ∞ w ∧ (∀ p, ‖w p‖ = 1) ∧
      (∀ p, q p = star (w p) * unitI * w p) ∧
      ∀ a a', (∀ b, q (a, b) = q (a', b)) → ∀ b, w (a, b) = w (a', b) := by
  have hq0 : ContDiff ℝ ∞ fun a => q (a, 0) := by fun_prop
  obtain ⟨c, hc, hcq⟩ := exists_mul_self_ne (f := fun a => -q (a, 0)) (hq0.neg.of_le (by simp))
  obtain ⟨d, hd, hdc, -⟩ := exists_conj_of_mul_self (W := unitJ) unitI_mul_self hc
    (fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h)) (by rw [unitJ_mul_unitI, neg_neg])
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × B => q (p.2.1, p.1 • p.2.2) := by fun_prop
  have h2 := h1.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  obtain ⟨u, hu, hu1, -, huq, huc⟩ := exists_conj_path h2 fun p => hq1 _
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hu
  let z (a : ℝ) : ℍ[ℝ] := d * (1 - c * q (a, 0))
  have hz (a) : z a ≠ 0 := mul_ne_zero hd (one_sub_mul_ne_zero hc fun h => hcq a (by
    rw [h, neg_neg]))
  have hz1 (a) : z a * q (a, 0) = unitI * z a := by
    rw [mul_assoc, (semiconjBy_one_sub_mul hc (hq1 (a, 0))).eq, ← mul_assoc, ← hdc, mul_assoc]
  let v (a : ℝ) : ℍ[ℝ] := ‖z a‖⁻¹ • z a
  have hv (a) : ‖v a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz a))]
  have hv1 (a) : star (v a) * unitI * v a = q (a, 0) := by
    rw [mul_assoc, mul_smul_comm, ← hz1, ← smul_mul_assoc, ← mul_assoc,
      star_mul_self_of_norm_eq_one (hv a), one_mul]
  have hv2 : ContDiff ℝ ∞ v := by
    have h3 : ContDiff ℝ ∞ z := contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hq0))
    exact contDiff_iff_contDiffAt.2 fun a =>
      ((h3.contDiffAt.norm ℝ (hz a)).inv (norm_ne_zero_iff.2 (hz a))).smul h3.contDiffAt
  refine ⟨fun p => v p.1 * u (1, p), (hv2.comp contDiff_fst).mul
    (hu.contDiff.comp (contDiff_const.prodMk contDiff_id)), fun p => ?_, fun p => ?_,
      fun a a' h b => ?_⟩
  · rw [norm_mul, hv, hu1, one_mul]
  · have h6 := huq 1 p
    simp only [one_smul, zero_smul] at h6
    rw [h6, ← hv1]
    simp only [star_mul, mul_assoc]
  · simp only [v, z, h, huc (a, b) (a', b) fun t => h _]

end FurtherProofs.PropertyP
