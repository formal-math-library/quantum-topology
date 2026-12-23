import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight

/-!
# The tetrahedral weight at complex angles

The weight of a tetrahedron in the Teichmüller TQFT is holomorphic in the dihedral angles.  The
imaginary parts of the angles translate the variable of the quantum dilogarithm and multiply the
modulus by a number.

## Main results

* `FurtherProofs.CassonInequality.norm_complexWeight`
* `FurtherProofs.CassonInequality.differentiableAt_complexWeight`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace FurtherProofs.CassonInequality

open QuantumTeichmuller

/-- The weight of a positive tetrahedron with the complex angles `π a₁` and `π a₃`. -/
def complexPosWeight (b : ℂ) (Q : ℝ) (a₁ a₃ : ℂ) (u x₀ : ℝ) : ℂ :=
  exp (2 * π * I * u * x₀ + π * Q * a₃ * u +
      π / 4 * ((a₁ * a₃ + (a₁ - a₃) / 3) * Q ^ 2 - (2 + Q ^ 2) / 6) * I) /
    faddeevPhiC b (u - (1 - a₁) * (Q / 2) * I)

/-- The weight of a tetrahedron of sign `ε` with complex angles. -/
def complexWeight (b : ℂ) (Q : ℝ) (ε : ℤˣ) (a₁ a₃ : ℂ) (u x₀ : ℝ) : ℂ :=
  if ε = 1 then complexPosWeight b Q a₁ a₃ u x₀
  else conj (complexPosWeight b Q (conj a₁) (conj a₃) u x₀)

variable {b : ℂ} {Q : ℝ}

/-- At real angles it is the weight of a positive tetrahedron. -/
theorem complexPosWeight_ofReal (a₁ a₃ u x₀ : ℝ) :
    complexPosWeight b Q a₁ a₃ u x₀ = posWeight b Q a₁ a₃ u x₀ := by
  simp only [complexPosWeight, posWeight, weightPhase]
  push_cast
  rfl

/-- At real angles it is the weight of the Teichmüller TQFT. -/
theorem complexWeight_ofReal (ε : ℤˣ) (a₁ a₃ u x₀ : ℝ) :
    complexWeight b Q ε a₁ a₃ u x₀ = extWeight b Q ε a₁ a₃ u x₀ := by
  simp only [complexWeight, extWeight, conj_ofReal, complexPosWeight_ofReal]

/-- The imaginary part of the angles translates the variable `u` and gives a real factor. -/
theorem norm_complexPosWeight (a₁ a₃ y₁ y₃ u x₀ : ℝ) :
    ‖complexPosWeight b Q (a₁ + y₁ * I) (a₃ + y₃ * I) u x₀‖ =
      Real.exp (π / 4 * Q ^ 2 * (a₃ * y₁ - a₁ * y₃ - (y₁ - y₃) / 3)) *
        ‖posWeight b Q a₁ a₃ ((u - y₁ * (Q / 2) : ℝ) : ℂ) x₀‖ := by
  rw [complexPosWeight, posWeight, norm_div, norm_div, norm_exp, norm_exp,
    ← mul_div_assoc (Real.exp _), ← Real.exp_add]
  congr 1
  · congr 1
    simp [weightPhase, ← ofReal_pow]
    ring
  · congr 2
    push_cast
    ring_nf
    simp only [I_sq]
    ring

/-- The imaginary part of the angles translates the variable `u` and gives a real factor. -/
theorem norm_complexWeight (ε : ℤˣ) (a₁ a₃ y₁ y₃ u x₀ : ℝ) :
    ‖complexWeight b Q ε (a₁ + y₁ * I) (a₃ + y₃ * I) u x₀‖ =
      Real.exp (π / 4 * Q ^ 2 * (((ε : ℤ) : ℝ) * (a₃ * y₁ - a₁ * y₃ - (y₁ - y₃) / 3))) *
        ‖extWeight b Q ε a₁ a₃ ((u - ((ε : ℤ) : ℝ) * (y₁ * (Q / 2)) : ℝ) : ℂ) x₀‖ := by
  have h : ∀ y : ℝ, (y : ℂ) * -I = ((-y : ℝ) : ℂ) * I := fun y => by push_cast; ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [complexWeight, extWeight, norm_complexPosWeight]
  · simp only [complexWeight, extWeight, show ((-1 : ℤˣ) ≠ 1) by decide, if_false, norm_conj,
      map_add, map_mul, conj_ofReal, conj_I, h, norm_complexPosWeight, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]
    congr 2
    · ring
    · ring_nf

/-- The weight is holomorphic in the angles. -/
theorem differentiableAt_complexPosWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {f g : ℂ → ℂ}
    {z : ℂ} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (h0 : 0 < (f z).re)
    (h1 : (f z).re < 2) (u x₀ : ℝ) :
    DifferentiableAt ℂ (fun z => complexPosWeight b Q (f z) (g z) u x₀) z := by
  obtain ⟨hd, hne⟩ := differentiableAt_faddeevPhiC_strip hQ hb
    (z := u - (1 - f z) * (Q / 2) * I) (by
      have e : (u - (1 - f z) * (Q / 2) * I : ℂ).im = ((f z).re - 1) * (Q / 2) := by
        simp; ring
      rw [e, abs_mul, abs_of_pos (half_pos hQ)]
      have h : |(f z).re - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      nlinarith)
  unfold complexPosWeight
  refine DifferentiableAt.div (by fun_prop) ?_ hne
  exact DifferentiableAt.comp (g := faddeevPhiC b)
    (f := fun z => (u - (1 - f z) * (Q / 2) * I : ℂ)) z hd (by fun_prop)

/-- The weight is holomorphic in the angles. -/
theorem differentiableAt_complexWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    (a₁ a₃ d₁ d₃ : ℝ) {z : ℂ} (h0 : 0 < a₁ + z.re * d₁) (h1 : a₁ + z.re * d₁ < 2) (u x₀ : ℝ) :
    DifferentiableAt ℂ (fun z => complexWeight b Q ε (a₁ + z * d₁) (a₃ + z * d₃) u x₀) z := by
  have key : ∀ z : ℂ, 0 < a₁ + z.re * d₁ → a₁ + z.re * d₁ < 2 →
      DifferentiableAt ℂ (fun z => complexPosWeight b Q (a₁ + z * d₁) (a₃ + z * d₃) u x₀) z :=
    fun z h0 h1 => differentiableAt_complexPosWeight hQ hb (by fun_prop) (by fun_prop)
      (by simpa using h0) (by simpa using h1) u x₀
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa only [complexWeight, if_true] using key z h0 h1
  · have h := (key (conj z) (by simpa using h0) (by simpa using h1)).conj_conj
    rw [conj_conj] at h
    refine h.congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp [complexWeight]

/-- The weight is continuous in the variables. -/
theorem continuous_complexWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ) {a₁ a₃ : ℂ}
    (h0 : 0 < a₁.re) (h1 : a₁.re < 2) :
    Continuous fun p : ℝ × ℝ => complexWeight b Q ε a₁ a₃ p.1 p.2 := by
  have key : ∀ a₁ a₃ : ℂ, 0 < a₁.re → a₁.re < 2 →
      Continuous fun p : ℝ × ℝ => complexPosWeight b Q a₁ a₃ p.1 p.2 := fun a₁ a₃ h0 h1 => by
    have hs : ∀ u : ℝ, |(u - (1 - a₁) * (Q / 2) * I : ℂ).im| < Q / 2 := fun u => by
      have e : (u - (1 - a₁) * (Q / 2) * I : ℂ).im = (a₁.re - 1) * (Q / 2) := by
        simp; ring
      rw [e, abs_mul, abs_of_pos (half_pos hQ)]
      have h : |a₁.re - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      nlinarith
    unfold complexPosWeight
    refine Continuous.div (by fun_prop) (continuous_iff_continuousAt.2 fun p => ?_) fun p =>
      (differentiableAt_faddeevPhiC_strip hQ hb (hs p.1)).2
    exact ContinuousAt.comp (g := faddeevPhiC b)
      (f := fun p : ℝ × ℝ => (p.1 - (1 - a₁) * (Q / 2) * I : ℂ))
      (differentiableAt_faddeevPhiC_strip hQ hb (hs p.1)).1.continuousAt (by fun_prop)
  unfold complexWeight
  split_ifs
  · exact key _ _ h0 h1
  · exact continuous_conj.comp (key _ _ (by simpa using h0) (by simpa using h1))

/-- A translation of the variable `x₀` multiplies the weight by a phase. -/
theorem complexWeight_add_right (ε : ℤˣ) (a₁ a₃ : ℂ) (u x₀ y : ℝ) :
    complexWeight b Q ε a₁ a₃ u (x₀ + y) =
      complexWeight b Q ε a₁ a₃ u x₀ * exp ((2 * π * (((ε : ℤ) : ℝ) * (y * u)) : ℝ) * I) := by
  have key : ∀ a₁ a₃ : ℂ, complexPosWeight b Q a₁ a₃ u (x₀ + y) =
      complexPosWeight b Q a₁ a₃ u x₀ * exp ((2 * π * (y * u) : ℝ) * I) := fun a₁ a₃ => by
    rw [complexPosWeight, complexPosWeight, div_mul_eq_mul_div (exp _), ← exp_add]
    congr 2
    push_cast
    ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [complexWeight] using key a₁ a₃
  · rw [complexWeight, if_neg (by decide), complexWeight, if_neg (by decide), key, map_mul,
      ← exp_conj, map_mul, conj_ofReal, conj_I]
    congr 2
    push_cast
    ring

end FurtherProofs.CassonInequality

end
