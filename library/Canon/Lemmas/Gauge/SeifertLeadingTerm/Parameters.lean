/-
The classes of flat connections of a Seifert manifold with three exceptional fibres and their
contributions to the leading term.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Pi

/-!
# The summands of the leading term on a Seifert manifold

For multiplicities `p i` and numbers `q i` prime to them, an irreducible class of representations
in `SU(2)` is given by `m`, the sign `(-1) ^ m` of the fibre, and by `v i` in `(0, p i)` of the
parity of `m` with `cos (π v i q i / p i)` the half trace of the loop around the `i`-th fibre.  The
half traces `c i` belong to an irreducible triple exactly when `∑ c i ² < 1 + 2 ∏ c i`.

## Main definitions

* `Gauge.SeifertLeadingTerm.classes`: the classes.
* `Gauge.SeifertLeadingTerm.csValue`, `Gauge.SeifertLeadingTerm.flowValue`,
  `Gauge.SeifertLeadingTerm.amplitude`: the Chern-Simons value, the spectral flow modulo four and
  the square root of the torsion of a class.
* `Gauge.SeifertLeadingTerm.summand`: the contribution of a class.
-/

noncomputable section

open Real Finset

namespace Gauge.SeifertLeadingTerm

variable (p : Fin 3 → ℕ) (q : Fin 3 → ℤ)

/-- The half trace of the loop around the `i`-th fibre. -/
def halfTrace (v : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  cos (π * v i * q i / p i)

/-- The classes of irreducible representations: the parity `m` of the fibre and the numbers
`v i`. -/
def classes : Finset (ℕ × (Fin 3 → ℕ)) :=
  (range 2 ×ˢ Fintype.piFinset fun i => range (p i)).filter fun d =>
    (∀ i, 0 < d.2 i ∧ d.2 i % 2 = d.1) ∧
      ∑ i, halfTrace p q d.2 i ^ 2 < 1 + 2 * ∏ i, halfTrace p q d.2 i

/-- The Euler number of the fibration with the sign of the surgery formula. -/
def eulerSum : ℚ :=
  ∑ i, (q i : ℚ) / p i

/-- The Chern-Simons value of a class, modulo the integers. -/
def csValue (d : ℕ × (Fin 3 → ℕ)) : ℝ :=
  -∑ i, (q i : ℝ) * (d.2 i : ℝ) ^ 2 / (4 * p i)

/-- The spectral flow of a class, modulo four. -/
def flowValue (d : ℕ × (Fin 3 → ℕ)) : ℤ :=
  (if 0 < eulerSum p q then 1 else 0) +
    ∑ i, (1 + 2 * (d.1 : ℤ) +
      2 * ((d.2 i : ℤ) * q i / p i + ((d.2 i : ℤ) - 1) / p i))

/-- The square root of the torsion of a class. -/
def amplitude (d : ℕ × (Fin 3 → ℕ)) : ℝ :=
  ∏ i, 2 * |sin (π * d.2 i / p i)| / √(p i)

/-- The contribution of a class to the sum at the level `r`. -/
def summand (d : ℕ × (Fin 3 → ℕ)) (r : ℂ) : ℂ :=
  Complex.exp (2 * π * Complex.I * csValue p q d * r) * (-Complex.I) ^ flowValue p q d *
    amplitude p d

variable {p q}

/-- Membership in the classes. -/
theorem mem_classes {d : ℕ × (Fin 3 → ℕ)} : d ∈ classes p q ↔
    d.1 ≤ 1 ∧ (∀ i, 0 < d.2 i ∧ d.2 i < p i ∧ d.2 i % 2 = d.1) ∧
      ∑ i, halfTrace p q d.2 i ^ 2 < 1 + 2 * ∏ i, halfTrace p q d.2 i := by
  simp only [classes, mem_filter, mem_product, mem_range, Fintype.mem_piFinset, Nat.lt_succ_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, fun i => ⟨(h3 i).1, h2 i, (h3 i).2⟩, h4⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun i => (h2 i).2.1⟩, fun i => ⟨(h2 i).1, (h2 i).2.2⟩, h3⟩⟩

/-- A natural number congruent to the spectral flow modulo four gives its fourth root of
unity. -/
theorem exp_eq_neg_I_zpow {n : ℕ} {z : ℤ} (h : (n : ℤ) ≡ z [ZMOD 4]) :
    Complex.exp (-2 * π * Complex.I * (n : ℂ) / 4) = (-Complex.I) ^ z := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have h4 : (-Complex.I) ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, neg_pow, Complex.I_pow_four]
    norm_num
  rw [show z = (n : ℤ) + 4 * c by linarith, zpow_add₀ (neg_ne_zero.2 Complex.I_ne_zero), zpow_mul,
    h4, one_zpow, mul_one, zpow_natCast, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul]
  congr 1
  ring

end Gauge.SeifertLeadingTerm
