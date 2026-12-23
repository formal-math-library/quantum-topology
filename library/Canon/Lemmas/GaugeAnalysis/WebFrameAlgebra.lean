/-
Rotations of frames and the invariant inner product of one-forms on a bifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.PosDef
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.GaugeAnalysis.WebRegularChart
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy

/-!
# The inner product of adjoint one-forms

The inner product `-tr (a b) / 2` is invariant under rotations, so under a change of charts at a
regular point the density `⟨a, b⟩ √g` of two one-forms changes by the absolute Jacobian.

## Main results

* `GaugeAnalysis.innerEnd_conj`, `GaugeAnalysis.innerEnd_self_eq_zero`.
* `GaugeAnalysis.oneForm_lift_eq`: the components in one chart from those in another.
* `GaugeAnalysis.innerDensity_lift`: the change of the density of two one-forms.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb
open FarTopology.Excision.FrameHolonomy (isRotation_star)

noncomputable section

namespace GaugeAnalysis

/-- The inner product is half the trace of `a* b`. -/
theorem innerEnd_eq_trace (a b : End3) :
    innerEnd a b = LinearMap.trace ℝ _ ((star a * b : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) /
      2 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), innerEnd]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The inner product is invariant under rotations. -/
theorem innerEnd_conj {T : End3} (hT : IsRotation T) (a b : End3) :
    innerEnd (T * a * star T) (T * b * star T) = innerEnd a b := by
  have h : star (T * a * star T) * (T * b * star T) = T * (star a * b * star T) := by
    rw [star_mul, star_mul, star_star]
    calc T * (star a * star T) * (T * b * star T)
        = T * (star a * (star T * T) * b * star T) := by simp only [mul_assoc]
      _ = T * (star a * b * star T) := by rw [hT.1, mul_one]
  rw [innerEnd_eq_trace, innerEnd_eq_trace, h, ContinuousLinearMap.toLinearMap_mul,
    LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul, mul_assoc, hT.1, mul_one]

/-- The inner product is additive on the left. -/
theorem innerEnd_add_left (a a' b : End3) :
    innerEnd (a + a') b = innerEnd a b + innerEnd a' b := by
  simp only [innerEnd, add_apply, inner_add_left, Finset.sum_add_distrib,
    add_div]

/-- The inner product is homogeneous on the left. -/
theorem innerEnd_smul_left (c : ℝ) (a b : End3) : innerEnd (c • a) b = c * innerEnd a b := by
  simp only [innerEnd, smul_apply, inner_smul_left, RCLike.conj_to_real,
    ← Finset.mul_sum, mul_div_assoc]

/-- The inner product is symmetric. -/
theorem innerEnd_comm (a b : End3) : innerEnd a b = innerEnd b a := by
  simp only [innerEnd, real_inner_comm]

/-- The inner product is homogeneous on the right. -/
theorem innerEnd_smul_right (c : ℝ) (a b : End3) : innerEnd a (c • b) = c * innerEnd a b := by
  rw [innerEnd_comm, innerEnd_smul_left, innerEnd_comm]

/-- The inner product as a linear form in its first argument. -/
def innerEndLeft (b : End3) : End3 →ₗ[ℝ] ℝ where
  toFun a := innerEnd a b
  map_add' a a' := innerEnd_add_left a a' b
  map_smul' c a := innerEnd_smul_left c a b

/-- The inner product of a sum on the left. -/
theorem innerEnd_sum_left {ι : Type*} (s : Finset ι) (a : ι → End3) (b : End3) :
    innerEnd (∑ k ∈ s, a k) b = ∑ k ∈ s, innerEnd (a k) b :=
  map_sum (innerEndLeft b) a s

/-- The inner product of a sum on the right. -/
theorem innerEnd_sum_right {ι : Type*} (s : Finset ι) (a : End3) (b : ι → End3) :
    innerEnd a (∑ k ∈ s, b k) = ∑ k ∈ s, innerEnd a (b k) := by
  rw [innerEnd_comm, innerEnd_sum_left]
  exact Finset.sum_congr rfl fun k _ => innerEnd_comm _ _

/-- The inner product is continuous. -/
theorem continuous_innerEnd : Continuous fun p : End3 × End3 => innerEnd p.1 p.2 := by
  unfold innerEnd
  fun_prop

/-- The inner product of an element with itself is not negative. -/
theorem innerEnd_self_nonneg (a : End3) : 0 ≤ innerEnd a a :=
  div_nonneg (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg) two_pos.le

/-- Only zero has inner product zero with itself. -/
theorem innerEnd_self_eq_zero {a : End3} (h : innerEnd a a = 0) : a = 0 := by
  rw [innerEnd, div_eq_zero_iff, or_iff_left two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at h
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun k => ?_)
  simpa using inner_self_eq_zero.1 (h k (Finset.mem_univ _))

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The components of a one-form in one chart from those in another. -/
theorem oneForm_lift_eq {a : FrameOneForm A} (ha : P.IsOneForm a) {i j : A.Index}
    {V : Set (Coord n)} {ψ : Coord n → Coord n} (h : A.IsLift i j V ψ) {r : Coord n} (hr : r ∈ V)
    (hreg : A.IsRegularPoint i r) (μ : Fin n) :
    a i r μ = star (P.transition i j r (ψ r)) * (∑ ν, jacobian ψ r ν μ • a j (ψ r) ν) *
      P.transition i j r (ψ r) := by
  have hT := P.isRotation i j r (ψ r) hreg
    (isRegularPoint_of_chart_eq hreg (h.2.2.1 hr) (h.2.2.2.2 r hr).symm) (h.2.2.2.2 r hr).symm
  rw [mul_assoc, ha.2.2.2 i j V ψ h r hr hreg.2 μ, ← mul_assoc, hT.1, one_mul]

/-- Congruent positive matrices: the determinants and the inverses. -/
theorem gram_congruence {m : Type*} [Fintype m] [DecidableEq m] {G G' J : Matrix m m ℝ}
    (hJ : J.det ≠ 0) (h : Jᵀ * G' * J = G) :
    G.det = J.det * G'.det * J.det ∧ J * G⁻¹ * Jᵀ = G'⁻¹ := by
  subst h
  refine ⟨by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose], ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.2 hJ)
  have h2 : Jᵀ⁻¹ * Jᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hJ)
  rw [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- **The change of the density of two one-forms** under a change of charts at a regular point. -/
theorem innerDensity_lift (g : BifoldMetric A) {a b : FrameOneForm A} (ha : P.IsOneForm a)
    (hb : P.IsOneForm b) {i j : A.Index} {V : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : A.IsLift i j V ψ) {r : Coord n} (hr : r ∈ V) (hreg : A.IsRegularPoint i r) :
    Perturbation.innerDensity g i a b r =
      |(jacobian ψ r).det| * Perturbation.innerDensity g j a b (ψ r) := by
  set T := P.transition i j r (ψ r) with hTdef
  have hT : IsRotation T := P.isRotation i j r (ψ r) hreg
    (isRegularPoint_of_chart_eq hreg (h.2.2.1 hr) (h.2.2.2.2 r hr).symm) (h.2.2.2.2 r hr).symm
  set J := jacobian ψ r with hJdef
  obtain ⟨hdet, hinv⟩ := gram_congruence (det_jacobian_lift_ne_zero h hr hreg)
    (g.gram_lift i j V ψ h r hr)
  have hsqrt : Real.sqrt (g.gram i r).det = |J.det| * Real.sqrt (g.gram j (ψ r)).det := by
    rw [hdet, show J.det * (g.gram j (ψ r)).det * J.det =
      J.det ^ 2 * (g.gram j (ψ r)).det by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have he : ∀ μ ν, innerEnd (a i r μ) (b i r ν) =
      ∑ α, ∑ β, J α μ * J β ν * innerEnd (a j (ψ r) α) (b j (ψ r) β) := fun μ ν => by
    rw [oneForm_lift_eq ha h hr hreg, oneForm_lift_eq hb h hr hreg]
    have := innerEnd_conj (isRotation_star hT) (∑ α, J α μ • a j (ψ r) α)
      (∑ β, J β ν • b j (ψ r) β)
    rw [star_star] at this
    rw [this, innerEnd_sum_left]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [innerEnd_smul_left, innerEnd_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [innerEnd_smul_right, mul_assoc]
  have hG : ∀ α β, (g.gram j (ψ r))⁻¹ α β = ∑ μ, ∑ ν, J α μ * (g.gram i r)⁻¹ μ ν * J β ν := by
    intro α β
    rw [← hinv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [Perturbation.innerDensity, hsqrt, he, hG, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => by ring

end GaugeAnalysis

end
