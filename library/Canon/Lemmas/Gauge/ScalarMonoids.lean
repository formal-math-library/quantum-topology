/-
Two monoids of real scalars as monoids of complex 1 × 1 matrices.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The unit interval and the positive reals as monoids of matrices

* `Gauge.unitIntervalMonoid`: the real numbers in `[0, 1]`, a compact simply connected monoid with
  the Lie algebra zero and with a matrix that is not invertible.
* `Gauge.positiveRealMonoid`: the positive reals, a simply connected group that is not compact,
  with the real scalars as Lie algebra, which span all `1 × 1` matrices over `ℂ`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- The entry of a product of `1 × 1` matrices is the product of the entries. -/
theorem mul_apply_zero (A B : Matrix (Fin 1) (Fin 1) ℂ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

/-- The exponential of a `1 × 1` matrix is the exponential of its entry. -/
theorem exp_apply_zero (X : Matrix (Fin 1) (Fin 1) ℂ) :
    NormedSpace.exp X 0 0 = Complex.exp (X 0 0) := by
  have hX : X = Matrix.diagonal fun _ => X 0 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hX, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
    Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The monoid of the real numbers in `[0, 1]`, as `1 × 1` matrices. -/
def unitIntervalMonoid : Submonoid (Matrix (Fin 1) (Fin 1) ℂ) where
  carrier := {M | (M 0 0).im = 0 ∧ 0 ≤ (M 0 0).re ∧ (M 0 0).re ≤ 1}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA, hA0, hA1⟩ ⟨hB, hB0, hB1⟩
    simp only [Set.mem_ofPred_eq, mul_apply_zero, Complex.mul_im, Complex.mul_re, hA, hB, mul_zero,
      zero_mul, add_zero, sub_zero, true_and]
    exact ⟨mul_nonneg hA0 hB0, mul_le_one₀ hA1 hB0 hB1⟩

/-- The monoid of the positive real numbers, as `1 × 1` matrices. -/
def positiveRealMonoid : Submonoid (Matrix (Fin 1) (Fin 1) ℂ) where
  carrier := {M | (M 0 0).im = 0 ∧ 0 < (M 0 0).re}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA, hA0⟩ ⟨hB, hB0⟩
    simp only [Set.mem_ofPred_eq, mul_apply_zero, Complex.mul_im, Complex.mul_re, hA, hB, mul_zero,
      zero_mul, add_zero, sub_zero, true_and]
    exact mul_pos hA0 hB0

/-- The real-linear entry map of `1 × 1` matrices. -/
def entryLinear : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The segment of real numbers in `[0, 1]` is convex. -/
theorem convex_unitIntervalMonoid :
    Convex ℝ (unitIntervalMonoid : Set (Matrix (Fin 1) (Fin 1) ℂ)) := by
  rintro A ⟨hA, hA0, hA1⟩ B ⟨hB, hB0, hB1⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp [hA, hB] <;> nlinarith

/-- The unit interval monoid is simply connected. -/
theorem simplyConnectedSpace_unitIntervalMonoid : SimplyConnectedSpace unitIntervalMonoid := by
  have : ContractibleSpace unitIntervalMonoid :=
    convex_unitIntervalMonoid.contractibleSpace ⟨1, one_mem unitIntervalMonoid⟩
  infer_instance

/-- The unit interval monoid is compact. -/
theorem isCompact_unitIntervalMonoid :
    IsCompact (unitIntervalMonoid : Set (Matrix (Fin 1) (Fin 1) ℂ)) := by
  have h : IsCompact ((fun r : ℝ => Matrix.of fun _ _ : Fin 1 => (r : ℂ)) '' Set.Icc 0 1) := by
    refine isCompact_Icc.image ?_
    exact continuous_pi fun _ => continuous_pi fun _ => Complex.continuous_ofReal
  convert h using 1
  ext M
  constructor
  · rintro ⟨him, h0, h1⟩
    refine ⟨(M 0 0).re, ⟨h0, h1⟩, ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    exact Complex.ext rfl him.symm
  · rintro ⟨r, ⟨h0, h1⟩, rfl⟩
    exact ⟨Complex.ofReal_im r, by simpa using h0, by simpa using h1⟩

/-- The Lie algebra of the unit interval monoid is zero. -/
theorem lieAlgebra_unitIntervalMonoid : lieAlgebra unitIntervalMonoid = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨fun t => by
    rw [smul_zero, NormedSpace.exp_zero]; exact one_mem _, fun X hX => ?_⟩
  have hent : ∀ t : ℝ, (Complex.exp (t * X 0 0)).im = 0 ∧ 0 ≤ (Complex.exp (t * X 0 0)).re ∧
      (Complex.exp (t * X 0 0)).re ≤ 1 := fun t => by
    obtain ⟨h1, h2, h3⟩ := hX t
    simp only [exp_apply_zero, Matrix.smul_apply, Complex.real_smul] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have him : (X 0 0).im = 0 := by
    by_contra h
    obtain ⟨h1, -, -⟩ := hent (Real.pi / 2 / (X 0 0).im)
    rw [Complex.exp_im] at h1
    simp [Complex.mul_im, div_mul_cancel₀ _ h, Real.exp_ne_zero] at h1
  have hre : (X 0 0).re = 0 := by
    obtain ⟨-, -, h1⟩ := hent 1
    obtain ⟨-, -, h2⟩ := hent (-1)
    simp [Complex.exp_re, him, Real.exp_le_one_iff] at h1 h2
    linarith
  ext i j
  fin_cases i
  fin_cases j
  exact Complex.ext hre him

/-- The positive reals are convex. -/
theorem convex_positiveRealMonoid :
    Convex ℝ (positiveRealMonoid : Set (Matrix (Fin 1) (Fin 1) ℂ)) := by
  rintro A ⟨hA, hA0⟩ B ⟨hB, hB0⟩ a b ha hb hab
  refine ⟨by simp [hA, hB], ?_⟩
  simp
  rcases ha.lt_or_eq with h | h
  · nlinarith [mul_pos h hA0, mul_nonneg hb hB0.le]
  · subst h
    simp at hab
    simp [hab, hB0]

/-- The monoid of positive reals is simply connected. -/
theorem simplyConnectedSpace_positiveRealMonoid : SimplyConnectedSpace positiveRealMonoid := by
  have : ContractibleSpace positiveRealMonoid :=
    convex_positiveRealMonoid.contractibleSpace ⟨1, one_mem positiveRealMonoid⟩
  infer_instance

/-- The monoid of positive reals is not compact. -/
theorem not_isCompact_positiveRealMonoid :
    ¬ IsCompact (positiveRealMonoid : Set (Matrix (Fin 1) (Fin 1) ℂ)) := fun h => by
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn entryLinear.continuous.continuousOn
  have hmem : (Matrix.of fun _ _ : Fin 1 => ((|C| + 1 : ℝ) : ℂ)) ∈ positiveRealMonoid :=
    ⟨Complex.ofReal_im _, by simpa using (by positivity : (0 : ℝ) < |C| + 1)⟩
  have h1 : ‖((|C| + 1 : ℝ) : ℂ)‖ ≤ C := hC _ hmem
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  linarith [le_abs_self C]

/-- The Lie algebra of the positive reals spans all `1 × 1` matrices over `ℂ`. -/
theorem span_lieAlgebra_positiveRealMonoid :
    Submodule.span ℂ (lieAlgebra positiveRealMonoid) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun M => ?_
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ lieAlgebra positiveRealMonoid := fun t => by
    have h : (t • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = (t : ℂ) := by simp
    refine ⟨?_, ?_⟩ <;> rw [exp_apply_zero, h, ← Complex.ofReal_exp]
    · exact Complex.ofReal_im _
    · exact Real.exp_pos t
  have : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

end Gauge

end
