/-
Specialisation of vertex identities from generic to rational weights.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.FlagNumber
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Canon.Lemmas.TopologicalVertex.Continuation.AmplitudePolynomial
import Canon.Lemmas.TopologicalVertex.HodgeSide.Marking

/-!
# Vertices at rational weights

The continuation of the vertex asks for weights with irrational ratios.  Rational weights of sum
zero move in a line to such weights in the Laurent series in a parameter `t`, and the numbers of the
vertices, the factors of the legs and the orders of the amplitudes are regular at `t = 0`.  So
their values at rational weights are the constant terms of those on the line.

## Main definitions

* `Homfly.TorusKnot.Specializes x a`: the series `x` has no pole and constant term `a`.
* `Homfly.TorusKnot.movedWeights w`: the line through `w`.

## Main results

* `Homfly.TorusKnot.Specializes.unique`: the value is unique.
* `Homfly.TorusKnot.Specializes.flagNumber`: the numbers of the vertices.
* `Homfly.TorusKnot.Specializes.coeff_amplitude`: the orders of the amplitudes.
* `Homfly.TorusKnot.movedWeights_ratio_ne`: the ratios on the line are irrational.
-/

noncomputable section

open GromovWitten TopologicalVertex TopologicalVertex.HodgeSide

namespace Homfly.TorusKnot

variable {F : Type*} [Field F]

/-- The series `x` is regular at `t = 0` with value `a`. -/
def Specializes (x : LaurentSeries F) (a : F) : Prop :=
  ∃ φ : PowerSeries F, HahnSeries.ofPowerSeries ℤ F φ = x ∧ PowerSeries.constantCoeff φ = a

namespace Specializes

variable {x y : LaurentSeries F} {a b : F}

/-- The value is the constant term. -/
theorem coeff_zero (hx : Specializes x a) : x.coeff 0 = a := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  exact (HahnSeries.ofPowerSeries_apply_coeff φ 0).trans
    (PowerSeries.coeff_zero_eq_constantCoeff_apply φ)

/-- **The value is unique.** -/
theorem unique (hx : Specializes x a) (hx' : Specializes x b) : a = b :=
  hx.coeff_zero.symm.trans hx'.coeff_zero

/-- Rational constants. -/
theorem algebraMap [Algebra ℚ F] (q : ℚ) :
    Specializes (algebraMap ℚ (LaurentSeries F) q) (algebraMap ℚ F q) :=
  ⟨PowerSeries.C (Algebra.algebraMap ℚ F q), RingHom.congr_fun (RingHom.ext_rat
    (((HahnSeries.ofPowerSeries ℤ F).comp (PowerSeries.C : F →+* PowerSeries F)).comp
      (Algebra.algebraMap ℚ F)) _) q, PowerSeries.constantCoeff_C _⟩

/-- Natural constants. -/
theorem natCast (n : ℕ) : Specializes (n : LaurentSeries F) n :=
  ⟨(n : PowerSeries F), map_natCast _ n, map_natCast _ n⟩

/-- One. -/
theorem one : Specializes (1 : LaurentSeries F) 1 := ⟨1, map_one _, map_one _⟩

/-- Zero. -/
theorem zero : Specializes (0 : LaurentSeries F) 0 := ⟨0, map_zero _, map_zero _⟩

/-- Sums. -/
theorem add (hx : Specializes x a) (hy : Specializes y b) : Specializes (x + y) (a + b) := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  obtain ⟨ψ, rfl, rfl⟩ := hy
  exact ⟨φ + ψ, map_add _ _ _, map_add _ _ _⟩

/-- Products. -/
theorem mul (hx : Specializes x a) (hy : Specializes y b) : Specializes (x * y) (a * b) := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  obtain ⟨ψ, rfl, rfl⟩ := hy
  exact ⟨φ * ψ, map_mul _ _ _, map_mul _ _ _⟩

/-- Differences. -/
theorem sub (hx : Specializes x a) (hy : Specializes y b) : Specializes (x - y) (a - b) := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  obtain ⟨ψ, rfl, rfl⟩ := hy
  exact ⟨φ - ψ, map_sub _ _ _, map_sub _ _ _⟩

/-- Negation. -/
theorem neg (hx : Specializes x a) : Specializes (-x) (-a) := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  exact ⟨-φ, map_neg _ _, map_neg _ _⟩

/-- Powers. -/
theorem pow (hx : Specializes x a) (n : ℕ) : Specializes (x ^ n) (a ^ n) := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  exact ⟨φ ^ n, map_pow _ _ _, map_pow _ _ _⟩

/-- Finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {x : ι → LaurentSeries F} {a : ι → F}
    (h : ∀ i ∈ s, Specializes (x i) (a i)) : Specializes (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- Finite products. -/
theorem prod {ι : Type*} {s : Finset ι} {x : ι → LaurentSeries F} {a : ι → F}
    (h : ∀ i ∈ s, Specializes (x i) (a i)) : Specializes (∏ i ∈ s, x i) (∏ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self i s)).mul (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- Inverses at non-zero values. -/
theorem inv (hx : Specializes x a) (ha : a ≠ 0) : Specializes x⁻¹ a⁻¹ := by
  obtain ⟨φ, rfl, rfl⟩ := hx
  exact ⟨φ⁻¹, (eq_inv_of_mul_eq_one_left (by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ ha, map_one])), PowerSeries.constantCoeff_inv φ⟩

/-- Quotients. -/
theorem div (hx : Specializes x a) (hy : Specializes y b) (hb : b ≠ 0) :
    Specializes (x / y) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

/-- Integer powers at non-zero values. -/
theorem zpow (hx : Specializes x a) (ha : a ≠ 0) : ∀ k : ℤ, Specializes (x ^ k) (a ^ k)
  | .ofNat n => by simpa using hx.pow n
  | .negSucc n => by simpa using (hx.pow (n + 1)).inv (pow_ne_zero _ ha)

variable [Algebra ℚ F]

/-- Values of rational polynomials. -/
theorem aeval {σ : Type*} {x : σ → LaurentSeries F} {a : σ → F} (h : ∀ i, Specializes (x i) (a i))
    (p : MvPolynomial σ ℚ) :
    Specializes (MvPolynomial.aeval x p) (MvPolynomial.aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact algebraMap q
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hp.mul (h i)

/-- **The orders of the amplitude.** -/
theorem coeff_amplitude {f : Fin 3 → LaurentSeries F} {f₀ : Fin 3 → F}
    (h : ∀ i, Specializes (f i) (f₀ i)) (A B C : Multiset ℕ) (n : ℤ) :
    Specializes ((Continuation.amplitude f A B C).coeff n)
      ((Continuation.amplitude f₀ A B C).coeff n) := by
  rw [Continuation.coeff_amplitude_eq_aeval, Continuation.coeff_amplitude_eq_aeval]
  exact aeval h _

/-- The factor of a leg at a framing. -/
theorem legFactor (hx : Specializes x a) (d : ℕ) :
    Specializes (legFactor x d) (legFactor a d) := by
  rw [Homfly.TorusKnot.legFactor, Homfly.TorusKnot.legFactor]
  exact (algebraMap _).mul (prod fun k _ => ((natCast d).mul hx).add (natCast k))

/-- The factor of a marking. -/
theorem legWeight {w : Fin 3 → LaurentSeries F} {w₀ : Fin 3 → F}
    (h : ∀ i, Specializes (w i) (w₀ i)) (h₀ : ∀ i, w₀ i ≠ 0) (i : Fin 3) (n : ℕ) :
    Specializes (legWeight w i n) (legWeight w₀ i n) := by
  rw [TopologicalVertex.HodgeSide.legWeight, TopologicalVertex.HodgeSide.legWeight]
  exact (Specializes.legFactor ((h (i + 1)).div (h i) (h₀ i)) n).div (h i) (h₀ i)

/-- **The numbers of the vertices**, the two-pointed one in genus `0` where its denominator is not
zero. -/
theorem flagNumber (g : ℕ) {w : Fin 3 → LaurentSeries F} {w₀ : Fin 3 → F}
    (hw : ∀ i, Specializes (w i) (w₀ i)) (hw₀ : ∀ i, w₀ i ≠ 0) {m : ℕ}
    {z : Fin m → LaurentSeries F} {z₀ : Fin m → F} (hz : ∀ j, Specializes (z j) (z₀ j))
    (hz₀ : ∀ j, z₀ j ≠ 0) (hs : g = 0 → m = 2 → ∑ j, z₀ j ≠ 0) :
    Specializes (flagNumber g w z) (flagNumber g w₀ z₀) := by
  by_cases h2 : g = 0 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h2
    rw [flagNumber_zero_two (z := z) _ fun j h => hz₀ j ((hz j).unique (h ▸ Specializes.zero)),
      flagNumber_zero_two _ hz₀]
    exact (((hw 0).mul (hw 1)).mul (hw 2)).div ((hz 0).add (hz 1)) (by simpa using hs rfl rfl)
  rw [GromovWitten.flagNumber, GromovWitten.flagNumber, if_neg h2, if_neg h2]
  split_ifs
  · exact prod fun j _ => hz j
  · refine ((prod fun i _ => hw i).zpow (Finset.prod_ne_zero_iff.2 fun i _ => hw₀ i) _).mul
      (sum fun k _ => (prod fun j _ => ((hz j).inv (hz₀ j)).pow _).mul ?_)
    choose φ hφ hφ₀ using hw
    refine ⟨hodgeNumber g (Finset.univ.val.map fun j => (k j : ℕ))
      (∏ i, dualHodgePolynomial g (φ i)), ?_, ?_⟩
    · rw [map_hodgeNumber, map_prod]
      simp only [map_dualHodgePolynomial, hφ]
    · rw [map_hodgeNumber, map_prod]
      simp only [map_dualHodgePolynomial, hφ₀]

end Specializes

/-- The line `w + t (1, 0, -1)` through the weights `w`. -/
def movedWeights (w : Fin 3 → ℚ) : Fin 3 → LaurentSeries ℚ := fun i =>
  HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.C (w i) + PowerSeries.C (![1, 0, -1] i) * PowerSeries.X)

/-- The line passes through the weights. -/
theorem specializes_movedWeights (w : Fin 3 → ℚ) (i : Fin 3) :
    Specializes (movedWeights w i) (w i) :=
  ⟨_, rfl, by simp⟩

/-- Non-zero weights stay non-zero on the line. -/
theorem movedWeights_ne_zero {w : Fin 3 → ℚ} {i : Fin 3} (hw : w i ≠ 0) : movedWeights w i ≠ 0 :=
  fun h => hw (((specializes_movedWeights w i).unique (h ▸ Specializes.zero)))

/-- The sum stays zero on the line. -/
theorem sum_movedWeights {w : Fin 3 → ℚ} (hs : w 0 + w 1 + w 2 = 0) :
    movedWeights w 0 + movedWeights w 1 + movedWeights w 2 = 0 := by
  simp only [movedWeights, ← map_add]
  rw [show PowerSeries.C (w 0) + PowerSeries.C (![1, 0, -1] 0) * PowerSeries.X +
      (PowerSeries.C (w 1) + PowerSeries.C (![1, 0, -1] 1) * PowerSeries.X) +
      (PowerSeries.C (w 2) + PowerSeries.C (![1, 0, -1] 2) * PowerSeries.X) =
      PowerSeries.C (w 0 + w 1 + w 2) by simp; ring, hs, map_zero, map_zero]

/-- **The ratios on the line are irrational** for weights of sum zero. -/
theorem movedWeights_ratio_ne {w : Fin 3 → ℚ} (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (i : Fin 3) (r : ℚ) : movedWeights w (i + 2) / movedWeights w i ≠ (r : LaurentSeries ℚ) := by
  intro h
  rw [div_eq_iff (movedWeights_ne_zero (hw i))] at h
  have hr : (r : LaurentSeries ℚ) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C r) :=
    (map_ratCast ((HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.C : ℚ →+* PowerSeries ℚ)) r).symm
  rw [hr, movedWeights, movedWeights, ← map_mul] at h
  have h' := HahnSeries.ofPowerSeries_injective h
  have h0 := congrArg (PowerSeries.coeff 0) h'
  have h1 := congrArg (PowerSeries.coeff 1) h'
  simp only [mul_add, ← mul_assoc, ← map_mul] at h0 h1
  simp [PowerSeries.coeff_C] at h0 h1
  fin_cases i <;> simp at h0 h1
  · exact hw 1 (by subst h1; linarith)
  · exact hw 1 (by subst h1; simpa using h0)

end Homfly.TorusKnot
