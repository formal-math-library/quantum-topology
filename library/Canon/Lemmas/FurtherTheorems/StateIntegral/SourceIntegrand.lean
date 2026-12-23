/-
The integrand of Dimofte and Garoufalidis in the variables of the quantum dilogarithms.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Translation

/-!
# The integrand of Dimofte and Garoufalidis

Dimofte and Garoufalidis write the state integral of a Neumann–Zagier datum as an integral over the
logarithmic shapes `Z`, with a quantum dilogarithm `ψ_ħ(Z)` for each tetrahedron.  For
`ħ = 2 π i b²` and `Z = π i + ħ / 2 - 2 π b x` this function is Faddeev's `Φ_b(x)`, and the exponent
is that of `FurtherTheorems.StateIntegral.IsFundamentalPair` up to a constant.

## Main results

* `FurtherTheorems.StateIntegral.faddeevPhiC_mul_tprod`: the quotient of infinite products.
* `FurtherTheorems.StateIntegral.exists_exp_source_eq`: the exponential factor.
-/

open Complex

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

/-- **The quotient of infinite products.**  For `Im b² > 0` let `q = exp (2 π i b²)` and
`p = exp (-2 π i / b²)`.  Then `Φ_b(x)` at `Z = π i + ħ / 2 - 2 π b x` is the product of the
`1 - q ^ r exp (-Z)` for `r ≥ 1` divided by that of the `1 - p ^ r exp (-Z / b²)` for `r ≥ 0`, at
every `Z` except the poles, which are the `- j ħ - 2 π i k` for natural numbers `j` and `k`. -/
theorem faddeevPhiC_mul_tprod {b Z x : ℂ} (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im)
    (hx : Z = π * I + π * I * b ^ 2 - 2 * π * b * x)
    (hZ : ∀ j k : ℕ, Z ≠ -(j * (2 * π * I * b ^ 2) + k * (2 * π * I))) :
    faddeevPhiC b x * ∏' r : ℕ, (1 - exp (-(2 * π * I) / b ^ 2) ^ r * exp (-Z / b ^ 2)) =
      ∏' r : ℕ, (1 - exp (2 * π * I * b ^ 2) ^ (r + 1) * exp (-Z)) := by
  have hne : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have him : 0 < b.im := by
    rw [sq, mul_im] at hb'
    nlinarith
  refine Eq.trans (congrArg _ (tprod_congr fun r => ?_)) ((faddeevPhiC_mul_infProd hb him
    (z := x) fun j k h => hZ j k ?_).trans (tprod_congr fun r => ?_))
  · rw [← exp_nat_mul, ← exp_add, show 2 * π * b⁻¹ * (x + -1 * (r + 1 / 2) * b⁻¹ * I) =
      r * (-(2 * π * I) / b ^ 2) + -Z / b ^ 2 + π * I by
        rw [hx]; field_simp; ring, exp_add _ (π * I), exp_pi_mul_I, mul_neg_one, sub_eq_add_neg]
  · rw [hx, h]
    field_simp
    ring
  · rw [← exp_nat_mul, ← exp_add, show 2 * π * b * (x + 1 * (r + 1 / 2) * b * I) =
      (r + 1 : ℕ) * (2 * π * I * b ^ 2) + -Z + π * I by
        rw [hx]; push_cast; ring, exp_add _ (π * I), exp_pi_mul_I, mul_neg_one, sub_eq_add_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- **The exponential factor of Dimofte and Garoufalidis**, with the integer parameters `l` and `m`,
in the variables `x`. -/
theorem exists_exp_source_eq (hB : D.B.det ≠ 0) {b : ℂ} (hb : b ≠ 0) : ∃ C : ℂ, C ≠ 0 ∧
    ∀ (l m : ι → ℤ) (x : ι → ℂ),
      let ħ : ℂ := 2 * π * I * b ^ 2
      let Z : ι → ℂ := fun j => π * I + ħ / 2 - 2 * π * b * x j
      exp (((Z ⬝ᵥ D.quadraticMatrix *ᵥ Z) / 2 - (π * I + ħ / 2) *
        (Z ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ))) / ħ +
          ∑ j, (m j / b ^ 2 - l j) * Z j) = C * exp (exponent D b l m x) := by
  set κ : ℂ := π * I + π * I * b ^ 2 with hκ
  set n : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ) with hn
  set S : ℂ := 1 ⬝ᵥ D.quadraticMatrix *ᵥ 1 / 2 - 1 ⬝ᵥ n with hS
  refine ⟨exp (κ ^ 2 * S / (2 * π * I * b ^ 2)), exp_ne_zero _, fun l m x => ?_⟩
  intro ħ Z
  have hZ : Z = κ • 1 - (2 * π * b) • x := by
    funext j
    simp [Z, ħ, hκ]
    ring
  have hw : parameterShift D = n - D.quadraticMatrix *ᵥ 1 := by
    rw [parameterShift, hn, NeumannZagierDatum.quadraticMatrix, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_sub]
    congr 1
    funext i
    simp [Matrix.mulVec, dotProduct]
  have hQ := (quadraticMatrix_mulVec D hB).1 1 x
  have hs : ∑ j, (m j / b ^ 2 - l j) * Z j =
      ((fun j => (m j : ℂ)) ⬝ᵥ Z) / b ^ 2 - (fun j => (l j : ℂ)) ⬝ᵥ Z := by
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 (v : ι → ℂ) : v ⬝ᵥ 1 = ∑ j, v j := by simp [dotProduct]
  rw [← exp_add, exponent_eq, hs, hw, hZ]
  simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hQ, h1]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hS, dotProduct_comm n x, dotProduct_comm (D.quadraticMatrix *ᵥ 1) x]
  simp only [ħ, hκ]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end FurtherTheorems.StateIntegral
