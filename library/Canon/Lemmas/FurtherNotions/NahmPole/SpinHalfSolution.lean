/-
A solution of the Kapustin–Witten equations that differs from the Nahm pole by a term of size
`y^(-1/2)`.
-/
import Canon.Lemmas.StatementNotions.NahmPole.PolyhomogeneityCounterexample
import Canon.Published3.Gauge.NahmPoleField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A perturbation of spin one half of the Nahm pole

Where spin `1/2` occurs under a triple `t` of `su(2)`, the equations linearised at the Nahm pole
have the indicial root `-1/2`.  If the vector `X` of spin `1/2` has `X tₐ = 0` and `X² = 0`, the
perturbation solves the equations themselves: the fields are
`A = 2/3 y^(-1/2) ∑ tₐ X dxᵃ` and `Φ = y⁻¹ ∑ tₐ dxᵃ + y^(-1/2) X dy`.

## Main results

* `FurtherNotions.NahmPole.jetEquations_spinHalf`: these fields solve the equations for `y > 0`.
-/

open KapustinWitten KapustinWitten.StatementNotions
open scoped ContDiff Filter

noncomputable section

namespace FurtherNotions.NahmPole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The one-form `2/3 y^(-1/2) ∑ tₐ X dxᵃ`. -/
def spinHalfConnection (t : Fin 3 → 𝔸) (X : 𝔸) (z : Coord) : Fin 4 → 𝔸 :=
  (Real.sqrt (z 3))⁻¹ •
    ![(2 / 3 : ℝ) • (t 0 * X), (2 / 3 : ℝ) • (t 1 * X), (2 / 3 : ℝ) • (t 2 * X), 0]

/-- The one-form `y⁻¹ ∑ tₐ dxᵃ + y^(-1/2) X dy`. -/
def spinHalfHiggs (t : Fin 3 → 𝔸) (X : 𝔸) (z : Coord) : Fin 4 → 𝔸 :=
  (z 3)⁻¹ • ![t 0, t 1, t 2, 0] + (Real.sqrt (z 3))⁻¹ • ![0, 0, 0, X]

/-- The jet of a one-form with coefficients that depend on `y` alone. -/
theorem jet_smul_add_smul {f g : ℝ → ℝ} {f' g' : ℝ} {v w : Fin 4 → 𝔸} {z : Coord}
    (hf : HasDerivAt f f' (z 3)) (hg : HasDerivAt g g' (z 3)) :
    jet (fun x => f (x 3) • v + g (x 3) • w) z =
      (f (z 3) • v + g (z 3) • w, Pi.single 3 (f' • v + g' • w)) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h3 : HasFDerivAt (fun x : Coord => x 3) (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ) z :=
    (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (fun x : Coord => f (x 3) • v ν + g (x 3) • w ν) _ z :=
    ((hf.comp_hasFDerivAt z h3).smul_const (v ν)).add ((hg.comp_hasFDerivAt z h3).smul_const (w ν))
  refine (congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1)) h.fderiv).trans ?_
  rcases eq_or_ne μ 3 with rfl | hμ
  · simp
  · simp [hμ, hμ.symm]

/-- The derivative of `y^(-1/2)`. -/
theorem hasDerivAt_inv_sqrt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => (Real.sqrt y)⁻¹) (-(1 / 2) * ((Real.sqrt y)⁻¹ * y⁻¹)) y := by
  have h := (Real.hasDerivAt_sqrt hy.ne').inv (Real.sqrt_pos.2 hy).ne'
  refine h.congr_deriv ?_
  rw [Real.sq_sqrt hy.le]
  field_simp

/-- **A solution with remainder `y^(-1/2)`.** -/
theorem jetEquations_spinHalf {t : Fin 3 → 𝔸} {X : 𝔸}
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (hXt : ∀ a, X * t a = 0) (hXX : X * X = 0)
    (hX : t 0 * (t 0 * X) + t 1 * (t 1 * X) + t 2 * (t 2 * X) = -(3 / 4 : ℝ) • X) {z : Coord}
    (hz : 0 < z 3) :
    jetEquations 1 0 (jet (spinHalfConnection t X) z) (jet (spinHalfHiggs t X) z) = 0 := by
  have hA := jet_smul_add_smul (v := ![(2 / 3 : ℝ) • (t 0 * X), (2 / 3 : ℝ) • (t 1 * X),
    (2 / 3 : ℝ) • (t 2 * X), 0]) (w := 0) (hasDerivAt_inv_sqrt hz) (hasDerivAt_const (z 3) (0 : ℝ))
  have hΦ := jet_smul_add_smul (v := ![t 0, t 1, t 2, 0]) (w := ![0, 0, 0, X])
    (hasDerivAt_inv hz.ne') (hasDerivAt_inv_sqrt hz)
  simp only [smul_zero, add_zero] at hA
  have h10 : t 1 * t 0 = t 0 * t 1 - t 2 := by rw [← h01]; abel
  have h21 : t 2 * t 1 = t 1 * t 2 - t 0 := by rw [← h12]; abel
  have h02 : t 0 * t 2 = t 2 * t 0 - t 1 := by rw [← h20]; abel
  rw [show jet (spinHalfConnection t X) z = _ from hA, show jet (spinHalfHiggs t X) z = _ from hΦ]
  generalize (Real.sqrt (z 3))⁻¹ = s
  rw [← inv_pow]
  generalize (z 3)⁻¹ = r
  have hXt' : ∀ a b, X * (t a * b) = 0 := fun a b => by rw [← mul_assoc, hXt, zero_mul]
  have hc : ∀ {a b c}, t b * t a = t a * t b - t c → t b * (t a * X) = t a * (t b * X) - t c * X :=
    fun h => by rw [← mul_assoc, h, sub_mul, mul_assoc]
  refine Prod.ext ?_ ?_
  · refine add_starTwo_eq_zero (fun μ ν => ?_) (fun μ ν => ?_) ?_
    · abel
    · abel
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [smul_smul, mul_assoc, hXt, hXt', hXX, h10, h21, h02, hc h10, hc h21, hc h02] <;>
        module
  · have h : t 0 * (t 0 * X) = -(3 / 4 : ℝ) • X - t 1 * (t 1 * X) - t 2 * (t 2 * X) := by
      rw [← hX]; abel
    simp [jetEquations, divergence, Fin.sum_univ_four, Matrix.one_apply, mul_assoc, hXt, h]
    module

/-- The fields are smooth for `y > 0`. -/
theorem contDiffOn_spinHalf (t : Fin 3 → 𝔸) (X : 𝔸) :
    ContDiffOn ℝ ∞ (spinHalfConnection t X) {z | 0 < z 3} ∧
      ContDiffOn ℝ ∞ (spinHalfHiggs t X) {z | 0 < z 3} := by
  have h3 : ContDiffOn ℝ ∞ (fun z : Coord => z 3) {z | 0 < z 3} :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Coord => (Real.sqrt (z 3))⁻¹) {z | 0 < z 3} :=
    (h3.sqrt fun z hz => ne_of_gt hz).inv fun z hz => (Real.sqrt_pos.2 hz).ne'
  exact ⟨hs.smul contDiffOn_const,
    ((h3.inv fun z hz => ne_of_gt hz).smul contDiffOn_const).add (hs.smul contDiffOn_const)⟩

/-- The fields differ from the Nahm pole by terms of size `y^(-1/2)`. -/
theorem isBigO_spinHalf (t : Fin 3 → 𝔸) (X : 𝔸) (K : Set Coord) :
    spinHalfConnection t X =O[𝓟 (K ∩ {z | 0 < z 3})] (fun z => z 3 ^ (1 / 2 - 1 : ℝ)) ∧
      (spinHalfHiggs t X - Published3.KapustinWitten.nahmPole t fun _ => 1)
        =O[𝓟 (K ∩ {z | 0 < z 3})] fun z => z 3 ^ (1 / 2 - 1 : ℝ) := by
  have hs : ∀ z : Coord, 0 < z 3 → (Real.sqrt (z 3))⁻¹ = z 3 ^ (1 / 2 - 1 : ℝ) := fun z hz => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz.le]
    norm_num
  have key : ∀ v : Fin 4 → 𝔸, (fun z : Coord => (Real.sqrt (z 3))⁻¹ • v)
      =O[𝓟 (K ∩ {z | 0 < z 3})] fun z => z 3 ^ (1 / 2 - 1 : ℝ) := fun v => by
    refine Asymptotics.isBigO_principal.2 ⟨‖v‖, fun z hz => ?_⟩
    rw [hs z hz.2, norm_smul, mul_comm]
  refine ⟨key _, (key ![0, 0, 0, X]).congr_left fun z => ?_⟩
  have h : Published3.KapustinWitten.nahmPole t (fun _ => 1) z = (z 3)⁻¹ • ![t 0, t 1, t 2, 0] := by
    refine congrArg (fun v : Fin 4 → 𝔸 => (z 3)⁻¹ • v) (funext fun μ => ?_)
    fin_cases μ <;> simp [Fin.snoc, Fin.castLT, Matrix.one_apply]
  rw [Pi.sub_apply, h, spinHalfHiggs, add_sub_cancel_left]

/-- Functionals that kill the brackets with the triple kill the remainder. -/
theorem apply_spinHalf_eq_zero {t : Fin 3 → 𝔸} {X : 𝔸} (hXt : ∀ a, X * t a = 0)
    (hX : t 0 * (t 0 * X) + t 1 * (t 1 * X) + t 2 * (t 2 * X) = -(3 / 4 : ℝ) • X)
    (ℓ : 𝔸 →L[ℝ] ℝ) (hℓ : ∀ a, ∀ Y, ℓ (t a * Y - Y * t a) = 0) (z : Coord) :
    (∀ μ, ℓ (spinHalfConnection t X z μ) = 0) ∧ ℓ (spinHalfHiggs t X z 3) = 0 := by
  have h1 : ∀ a, ℓ (t a * X) = 0 := fun a => by simpa [hXt] using hℓ a X
  have h2 : ℓ X = 0 := by
    have h3 : ∀ a, ℓ (t a * (t a * X)) = 0 := fun a => by
      simpa [mul_assoc, hXt] using hℓ a (t a * X)
    have h4 := congrArg ℓ hX
    simpa [h3] using h4
  refine ⟨fun μ => ?_, by simp [spinHalfHiggs, h2]⟩
  fin_cases μ <;> simp [spinHalfConnection, h1]

/-! ### An example in the algebra of three by three matrices -/

/-- The triple of `su(2)` in the upper left corner of the three by three matrices. -/
def cornerTriple : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, -(Complex.I / 2), 0; -(Complex.I / 2), 0, 0; 0, 0, 0],
    !![0, -(1 / 2), 0; 1 / 2, 0, 0; 0, 0, 0],
    !![-(Complex.I / 2), 0, 0; 0, Complex.I / 2, 0; 0, 0, 0]]

/-- A matrix in the last column, of spin one half under the triple in the corner. -/
def cornerVector : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- The brackets of the triple in the corner. -/
theorem cornerTriple_bracket (a : Fin 3) :
    cornerTriple a * cornerTriple (a + 1) - cornerTriple (a + 1) * cornerTriple a =
      cornerTriple (a + 2) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cornerTriple] <;> ring_nf <;> simp <;> norm_num

/-- Products with the matrix in the last column vanish. -/
theorem cornerVector_mul :
    (∀ a, cornerVector * cornerTriple a = 0) ∧ cornerVector * cornerVector = 0 := by
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cornerTriple, cornerVector]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cornerVector]

/-- The matrix in the last column has spin one half. -/
theorem cornerVector_spin :
    cornerTriple 0 * (cornerTriple 0 * cornerVector) +
      cornerTriple 1 * (cornerTriple 1 * cornerVector) +
      cornerTriple 2 * (cornerTriple 2 * cornerVector) = -(3 / 4 : ℝ) • cornerVector := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerTriple, cornerVector]
  ring_nf
  simp
  norm_num

end FurtherNotions.NahmPole

end
