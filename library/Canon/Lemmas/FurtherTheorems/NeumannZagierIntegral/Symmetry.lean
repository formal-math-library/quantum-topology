/-
State integrals at `b` and `b⁻¹`.
-/
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Prefactor

/-!
# The symmetry of state integrals in `b` and `b⁻¹`

Division of the logarithmic shapes by `b²` turns the integrand of the state integral at `b` into
that at `b⁻¹`, and exchanges the parameters `l` and `m` up to signs.  Therefore the two half-planes
of the numbers `b²` carry the same information on the state integral.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.HasStateIntegral.inv`: the values at `b⁻¹`.
* `FurtherTheorems.NeumannZagierIntegral.IsBilinear.symm`: bilinear formulas in the other half-plane.
* `FurtherTheorems.NeumannZagierIntegral.factorizesThrough_iff`: a bilinear formula in the upper
  half-plane is enough for a factorisation.
-/

noncomputable section

open Complex MeasureTheory FurtherTheorems.StateIntegral

open scoped Matrix Real UpperHalfPlane

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}
  {s : ℂ}

/-- **The integrand at `b⁻¹`.**  The lines of integration at `b` and at `b⁻¹` are multiples of one
line, so the integrands are equal when the parameters `l` and `m` are exchanged with opposite
signs. -/
theorem integrand_inv (hb : 0 < b.re) (θ t : ι → ℝ) :
    (gaussianFactor D b⁻¹ (-m) (-l) fun j => I * (1 + b⁻¹ ^ 2) * θ j + b⁻¹ * t j) *
        ∏ j, tetrahedronDilog b⁻¹ (I * (1 + b⁻¹ ^ 2) * θ j + b⁻¹ * t j) =
      (gaussianFactor D b l m fun j => I * (1 + b ^ 2) * θ j + b * t j) *
        ∏ j, tetrahedronDilog b (I * (1 + b ^ 2) * θ j + b * t j) := by
  have h0 : b ≠ 0 := fun h => by simp [h] at hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set Y : ι → ℂ := fun j => I * (b + b⁻¹) * θ j + t j with hY
  have h1 (j) : I * (1 + b ^ 2) * θ j + b * t j = (b • Y) j := by
    simp only [hY, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h2 (j) : I * (1 + b⁻¹ ^ 2) * θ j + b⁻¹ * t j = (b⁻¹ • Y) j := by
    simp only [hY, Pi.smul_apply, smul_eq_mul]
    field_simp
  simp only [h1, h2]
  refine congrArg₂ (· * ·) (congrArg exp (congrArg₂ (· + ·) ?_ ?_))
    (Finset.prod_congr rfl fun j _ => ?_)
  · simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
    field_simp
    ring
  · rw [tetrahedronDilog, AndersenKashaev.faddeevPhiC_inv_of_re_pos hb, tetrahedronDilog]
    refine congrArg _ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- **The state integral at `b⁻¹`** with the parameters `-m` and `-l` is `b⁶` times that at `b` with
the parameters `l` and `m`. -/
theorem HasStateIntegral.inv (h : HasStateIntegral D b l m s) :
    HasStateIntegral D b⁻¹ (-m) (-l) (b ^ 6 * s) := by
  have h0 : b ≠ 0 := fun h0 => by simpa [h0] using h.1
  obtain ⟨c, x, -, hx⟩ := exists_prefactor_eq h.2.1
  have e : prefactor D b⁻¹ = b ^ 6 * prefactor D b := by
    rw [hx _ h0, hx _ (inv_ne_zero h0), ← exp_add, ← exp_add,
      show 2 * π * I * b⁻¹ ^ 2 * x + -(2 * π * I) / b⁻¹ ^ 2 * (-x : ℚ) =
        2 * π * I * b ^ 2 * x + -(2 * π * I) / b ^ 2 * (-x : ℚ) by push_cast; field_simp; ring]
    simp only [zpow_neg, inv_zpow, inv_inv]
    field_simp
  refine ⟨AndersenKashaev.inv_re_pos h.1, h.2.1, ?_⟩
  simp only [integrand_inv h.1, e]
  exact ⟨h.2.2.1, fun θ hθ => (mul_assoc _ _ _).trans (congrArg _ (h.2.2.2 θ hθ))⟩

/-- **Bilinear formulas in the two half-planes.**  A formula for the state integral in one of them
gives a formula in the other, in which the two families of series are exchanged. -/
theorem IsBilinear.symm {ε : ℤˣ} {r : ℕ} {W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ}
    (h : IsBilinear D ε W W') : IsBilinear D (-ε) W' W := by
  obtain ⟨a, n, n', x, y, ha, h⟩ := h
  refine ⟨a.transpose, fun j => -6 - n' j, fun i => -n i, y, x, by simpa using ha,
    fun τ b l m v hb hv => ?_⟩
  have h0 : b ≠ 0 := fun h0 => by simpa [h0] using hv.1
  -- the number `-1 / τ` belongs to `b⁻¹`
  set ρ : ℍ := ⟨(-τ : ℂ)⁻¹, τ.im_inv_neg_coe_pos⟩
  have hρ : (ρ : ℂ) = -(τ : ℂ)⁻¹ := inv_neg
  have hbρ : b⁻¹ * b⁻¹ = ε • (ρ : ℂ) := by
    rw [← mul_inv, hb, hρ]
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [inv_neg]
  obtain ⟨w, w', hw, hw', e⟩ := h ρ b⁻¹ (-m) (-l) _ hbρ hv.inv
  rw [neg_neg] at hw'
  simp only [hρ] at hw hw'
  refine ⟨w', w, fun j => ?_, fun i => ?_, ?_⟩
  · have hq (k : ℤ) : -(2 * π * I) / -(τ : ℂ)⁻¹ * (k + y j) = 2 * π * I * τ * (k + y j) := by
      field_simp
    simpa only [hq] using hw' j
  · have hq (k : ℤ) : 2 * π * I * -(τ : ℂ)⁻¹ * (k + x i) = -(2 * π * I) / τ * (k + x i) := by
      field_simp
    simpa only [hq] using hw i
  · have hp (i j : Fin r) : b⁻¹ ^ (n i + n' j) = b ^ 6 * b ^ (-6 - n' j + -n i) := by
      rw [← zpow_natCast, ← zpow_add₀ h0, inv_zpow']
      congr 1
      push_cast
      ring
    refine mul_left_cancel₀ (pow_ne_zero 6 h0) (e.trans ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp, Matrix.transpose_apply]
    ring

/-- **A bilinear formula in the upper half-plane is enough** for a factorisation. -/
theorem factorizesThrough_iff {r : ℕ} {W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ} :
    FactorizesThrough D W W' ↔ IsBilinear D 1 W W' :=
  ⟨And.left, fun h => ⟨h, h.symm⟩⟩

end FurtherTheorems.NeumannZagierIntegral

end
