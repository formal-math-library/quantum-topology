/-
Two forms of the representation category of a free orthogonal quantum group.
-/
import Canon.Lemmas.Links.Proofs.FreeOrthogonal.TemperleyLieb
import Canon.Lemmas.Links.Proofs.QuantumGroup.NormalizedParameter
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLWeight
import Canon.Published.FreeOrthogonal.RepresentationCategory
import Canon.Published.FreeOrthogonal.TraceWeight

/-!
# The representation category of a free orthogonal quantum group

The Temperley–Lieb operators between the tensor powers of `ℂⁿ` are the morphisms of the
representation category of a free orthogonal quantum group.  `FreeOrth.tlFamily` takes them from a
cup datum and joins to every tensor power the weight of a trace.
`Published.FreeOrthogonal.representationCategory` takes them from a matrix `F`, and the weight of
the quantum trace is `Published.FreeOrthogonal.traceWeight`, the inverse of the other one.

* `Published.Links.RepresentationCategory.tlFamily_eq`: the two agree for every cup datum.
* `Published.Links.RepresentationCategory.tlFamily_ofAdmissible`: the same for every matrix `F` that
  defines a free orthogonal quantum group.
-/

open Matrix FreeOrth Published.FreeOrthogonal

namespace Published.Links.RepresentationCategory

open FreeOrthogonalCup FreeOrthogonalTL

variable {n : ℕ}

/-! ### The weights -/

/-- For the matrix `F` of a cup datum, the operator `S* S` of the map `S ξ = F ξ̄`. -/
theorem antilinearSquare_param (D : CupData n) :
    antilinearSquare (param D) = D.mat * D.matᴴ := rfl

/-- The operator `Q` of the matrix of a cup datum. -/
theorem fundamentalWeight_param (D : CupData n) :
    fundamentalWeight (param D) = ((|D.beta|⁻¹ : ℝ) : ℂ) • (D.mat * D.matᴴ) := by
  have hb : (D.beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.beta_ne
  have ht : D.matᴴ * D.matᵀ = (D.beta : ℂ) • 1 := by
    simpa [transpose_mul, conjTranspose, transpose_map] using congrArg transpose D.mul_conj
  have hS : (D.mat * D.matᴴ)⁻¹ =
      (((D.beta ^ 2)⁻¹ : ℝ) : ℂ) • (D.matᵀ * D.mat.map (starRingEnd ℂ)) := by
    refine inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc D.matᴴ, ht, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, D.mul_conj, smul_smul, smul_smul, Complex.ofReal_inv,
      Complex.ofReal_pow, pow_two, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hb hb), one_smul]
  have h1 : (D.mat * D.matᴴ).trace = 1 := (trace_mul_comm _ _).trans D.trace_eq_one
  have h2 : (D.matᵀ * D.mat.map (starRingEnd ℂ)).trace = 1 := by
    rw [← h1, ← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]
    rfl
  rw [fundamentalWeight, antilinearSquare_param, hS, trace_smul, h1, h2, smul_eq_mul, mul_one,
    Complex.ofReal_re, Complex.one_re, div_one, Real.sqrt_inv, Real.sqrt_sq_eq_abs]

/-- The one-site weight of a cup datum is inverse to the operator `Q` of its matrix. -/
theorem weightMat_mul_fundamentalWeight (D : CupData n) :
    D.weightMat * fundamentalWeight (param D) = 1 := by
  have hb : |D.beta| ≠ 0 := abs_ne_zero.2 D.beta_ne
  rw [fundamentalWeight_param, CupData.weightMat, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (D.mat.map _), D.conj_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, D.transpose_mul_conjTranspose, smul_smul, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc _ D.beta,
    ← abs_mul_abs_self D.beta]
  field_simp
  simp

/-- **The representation category of a free orthogonal quantum group.**  Let `D` be a cup datum and
`F` the transpose of its matrix of coefficients.  The family `FreeOrth.tlFamily D` has the same
morphisms as the concrete tensor category `Published.FreeOrthogonal.representationCategory F`, and
its weights are the inverses of the weights `Published.FreeOrthogonal.traceWeight F k` of the
quantum trace. -/
theorem tlFamily_eq (D : CupData n) :
    (∀ k l, (tlFamily D).space l k = (representationCategory (param D).1).hom k l) ∧
      ∀ k, (tlFamily D).weight k = (traceWeight (param D) k)⁻¹ := by
  refine ⟨TL_eq D, fun k => (inv_eq_left_inv ?_).symm⟩
  change tensPow D.weightMat k * tensPow (fundamentalWeight (param D)) k = 1
  rw [tensPow_mul, weightMat_mul_fundamentalWeight, tensPow_one]

/-! ### Every free orthogonal quantum group -/

/-- The operator `Q` does not change when the matrix is scaled. -/
theorem fundamentalWeight_eq_of_smul {F F' : GL (Fin n) ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : (F' : Matrix (Fin n) (Fin n) ℂ) = z • (F : Matrix (Fin n) (Fin n) ℂ)) :
    fundamentalWeight F' = fundamentalWeight F := by
  have h0 : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have hS : antilinearSquare F' = ((Complex.normSq z : ℝ) : ℂ) • antilinearSquare F := by
    rw [antilinearSquare, h, transpose_smul, Matrix.map_smul' _ _ _ (star_mul' (R := ℂ)),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  have hu : IsUnit (antilinearSquare F) :=
    ((isUnit_transpose _).2 F.isUnit).mul (F.isUnit.map (starRingEnd ℂ).mapMatrix)
  have hI : (antilinearSquare F')⁻¹ =
      (((Complex.normSq z)⁻¹ : ℝ) : ℂ) • (antilinearSquare F)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [hS, Matrix.smul_mul, Matrix.mul_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_smul]
  rw [fundamentalWeight, fundamentalWeight, hI, hS, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, smul_smul, ← Complex.ofReal_mul]
  have hr : ∀ a b s : ℝ, 0 < s → √(s⁻¹ * a / (s * b)) * s = √(a / b) := fun a b s hs => by
    have h1 : √(s⁻¹ * a / (s * b)) * √(s * s) = √(a / b) := by
      rw [← Real.sqrt_mul' _ (mul_self_nonneg s)]
      congr 1
      field_simp
    rwa [Real.sqrt_mul_self hs.le] at h1
  rw [hr _ _ _ h0]

/-- For every invertible matrix `F` with `F F̄ ∈ ℝ 1`, the family `FreeOrth.tlFamily` of the cup
datum of `F` has the morphisms of `Published.FreeOrthogonal.representationCategory F` and the
inverses of the weights `Published.FreeOrthogonal.traceWeight F k`. -/
theorem tlFamily_ofAdmissible [NeZero n] {F : GL (Fin n) ℂ} {c : ℝ} (hc : c ≠ 0)
    (hF : IsAdmissibleParameter F c) :
    (∀ k l, (tlFamily (CupData.ofAdmissible F.1 c hc hF)).space l k =
      (representationCategory F.1).hom k l) ∧
        ∀ k, (tlFamily (CupData.ofAdmissible F.1 c hc hF)).weight k = (traceWeight F k)⁻¹ := by
  refine ⟨TL_ofAdmissible hc hF, fun k => ?_⟩
  obtain ⟨z, hz, h⟩ := CupData.exists_ofAdmissible_mat F.1 c hc hF
  rw [(tlFamily_eq _).2 k]
  change (tensPow _ k)⁻¹ = (tensPow _ k)⁻¹
  rw [fundamentalWeight_eq_of_smul hz]
  change (CupData.ofAdmissible F.1 c hc hF).matᵀ = _
  rw [h, transpose_smul, transpose_transpose]

end Published.Links.RepresentationCategory
