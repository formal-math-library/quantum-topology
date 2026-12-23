/-
The spectral flow to a combination of two linked perturbations.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Kernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Kernels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CrossingFlow

/-!
# The flow to linked perturbations

Let the Hessians of two perturbations be linked by the inverse of the extended Hessian.  Then the
extended Hessian with a combination of the two has a kernel only on one hyperbola of coefficients.
The spectral flow to the combinations beyond this hyperbola is one.

## Main result

* `FurtherNotions.InstantonFloer.LinkedTubes.IsLinked.eq_one_of_isSliceFlow`: the theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {S : Fin 2 → SliceTerm F}
  {hA : F.IsConnection A} {δ : Fin 2 → SmoothSection F.imaginaryPairs →ₗ[ℝ] ℝ}
  {e : Fin 2 → SmoothSection F.imaginaryPairs} {c : ℝ}

/-- The Hessian of a combination of two perturbations. -/
theorem hessian_combination (a : Fin 2 → ℝ) : (SliceTerm.combination S a).hessian hA =
    F.hessian hA.1 + ∑ k, a k • (S k).hessianTerm hA := by
  refine LinearMap.ext fun u => ?_
  rw [SliceTerm.hessian, LinearMap.add_apply, SliceTerm.hessianTerm_combination,
    LinearMap.add_apply, LinearMap.sum_apply]
  rfl

/-- **The flow to a combination of two linked perturbations** beyond the hyperbola is one. -/
theorem IsLinked.eq_one_of_isSliceFlow
    (h : IsLinked (F.hessian hA.1) (fun k => (S k).hessianTerm hA) δ e c)
    (hS : ∀ k u, 0 ≤ ⟪(S k).hessianTerm hA u, u⟫) {a : Fin 2 → ℝ} (ha : ∀ k, 0 < a k)
    (ha' : 1 < c ^ 2 * (a 0 * a 1)) {m : ℤ}
    (hm : IsSliceFlow pairSymbol (F.hessian hA.1) ((SliceTerm.combination S a).hessian hA) m) :
    m = 1 := by
  set r := Real.sqrt (c ^ 2 * (a 0 * a 1))
  have hr : 1 < r := Real.lt_sqrt_of_sq_lt (by linarith)
  have hr0 : r ≠ 0 := by linarith
  have hr2 : r ^ 2 = c ^ 2 * (a 0 * a 1) := Real.sq_sqrt (by linarith)
  set P := (SliceTerm.combination S (r⁻¹ • a)).hessianTerm hA
  have hP (s : ℝ) : F.hessian hA.1 + s • P =
      F.hessian hA.1 + ∑ k, (s * r⁻¹ * a k) • (S k).hessianTerm hA := by
    refine congrArg _ (LinearMap.ext fun u => ?_)
    rw [LinearMap.smul_apply, SliceTerm.hessianTerm_combination, Finset.smul_sum,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, LinearMap.smul_apply]
  have hprod (s : ℝ) : c ^ 2 * (s * r⁻¹ * a 0 * (s * r⁻¹ * a 1)) = s ^ 2 := by
    field_simp
    rw [hr2]
    ring
  have h1 : Module.finrank ℝ (LinearMap.ker (F.hessian hA.1 + P)) = 1 := by
    have h2 := h.finrank_ker (fun k => 1 * r⁻¹ * a k) ((hprod 1).trans (one_pow 2))
    rwa [← hP, one_smul] at h2
  refine (IsSliceFlow.eq_finrank_ker_add (P := P) F.isParallelSymbol_imaginaryPairs
    isDiracSymbol_pairSymbol inner_pairSymbol (fun s => ?_)
    (QuaternionBundle.isSymmetric_hessian hA.1) (SliceTerm.isSymmetric_hessianTerm hA)
    (SliceTerm.norm_hessianTerm_le _ hA) (fun u => ?_) hr (fun s hs hs1 => ?_) ?_).trans
      (by rw [h1, Nat.cast_one])
  · rw [hP]
    exact hessian_combination (S := S) (hA := hA) (fun k => s * r⁻¹ * a k) ▸
      SliceTerm.solvableOperator_hessian hA
  · rw [SliceTerm.hessianTerm_combination, sum_inner]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [real_inner_smul_left]
    exact mul_nonneg (mul_nonneg (by positivity) (ha k).le) (hS k u)
  · rw [hP]
    exact h.injective _ ((hprod s).trans_ne fun h2 =>
      hs1 ((pow_eq_one_iff_of_nonneg hs.1 two_ne_zero).1 h2))
  · rw [hP, mul_inv_cancel₀ hr0]
    simp only [one_mul]
    rwa [← hessian_combination]

end FurtherNotions.InstantonFloer.LinkedTubes
