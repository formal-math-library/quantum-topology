/-
Gauge covariance of the extended Hessian.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus

/-!
# Gauge covariance of the extended Hessian

For a gauge transformation `g` the conjugation `u ↦ g⁻¹ u g` of pairs carries the extended Hessian
at `A` to that at `g · A`, so gauge equivalent connections have the same eigenvalues.

* `InstantonFloer.Closed.extendedHessian_gaugeTransform`: the covariance.
* `InstantonFloer.Closed.IsSmoothPair.gaugeConj`: conjugation keeps smooth pairs smooth.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {g : M → ℍ[ℝ]}

/-- The covariant derivative along a field is carried by conjugation to that of the transformed
connection. -/
theorem deriv_conj_add_lie (hg : g ∈ gaugeGroup M) (A : Form M) {v : M → ℍ[ℝ]}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (a : Fin 3) (x : M) :
    e.deriv a (fun y => star (g y) * v y * g y) x +
        ⁅gaugeTransform e g A a x, star (g x) * v x * g x⁆ =
      star (g x) * (e.deriv a v x + ⁅A a x, v x⁆) * g x := by
  have hgd := mdifferentiableAt_of_mem_gaugeGroup hg x
  have hsd := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hg) x
  have hvd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) v x := (hv x).mdifferentiableAt (by simp)
  have hsv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y) * v y) x := hsd.mul hvd
  rw [e.deriv_fun_mul a hsv hgd, e.deriv_fun_mul a hsd hvd,
    deriv_star_of_mem_gaugeGroup e hg]
  have hgs : ∀ w : ℍ[ℝ], g x * (star (g x) * w) = w := fun w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, Ring.lie_def, mul_add, add_mul,
    mul_sub, sub_mul, neg_mul, mul_assoc, hgs]
  abel

/-- **Covariance of the extended Hessian**: conjugation by `g` carries the operator at `A` to the
operator at `g · A`. -/
theorem extendedHessian_gaugeTransform (hg : g ∈ gaugeGroup M) (A : Form M) {u : Pair M}
    (hu : IsSmoothPair u) :
    extendedHessian e (gaugeTransform e g A)
        (fun x => star (g x) * u.1 x * g x, fun a x => star (g x) * u.2 a x * g x) =
      (fun x => star (g x) * (extendedHessian e A u).1 x * g x,
        fun a x => star (g x) * (extendedHessian e A u).2 a x * g x) := by
  have h1 := fun a x => deriv_conj_add_lie e hg A hu.1 a x
  have h2 := fun b a x => deriv_conj_add_lie e hg A (hu.2.2 b).1 a x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [extendedHessian, covAdjoint, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    rw [add_right_comm, h2 a a x]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  · simp only [extendedHessian, covDeriv, starCovCurl]
    rw [h1 a x]
    have e1 := eq_sub_of_add_eq (h2 (a + 2) (a + 1) x)
    have e2 := eq_sub_of_add_eq (h2 (a + 1) (a + 2) x)
    simp only [e1, e2, mul_add, add_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
    abel

omit [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation by a gauge transformation keeps smooth pairs smooth. -/
theorem IsSmoothPair.gaugeConj {u : Pair M} (hu : IsSmoothPair u) (hg : g ∈ gaugeGroup M) :
    IsSmoothPair ((fun x => star (g x) * u.1 x * g x,
      fun a x => star (g x) * u.2 a x * g x) : Pair M) := by
  have hconj : ∀ {v : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (g x) * v x * g x := by
    intro v hv
    have hb := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff (n := ∞)
    exact hb.comp_contMDiff
      ((hb.comp_contMDiff ((star_mem_gaugeGroup hg).1.prodMk_space hv)).prodMk_space hg.1)
  have hre : ∀ x v, v.re = 0 → (star (g x) * v * g x).re = 0 := fun x v hv => by
    rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup hg x), hv]
  exact ⟨hconj hu.1, fun x => hre x _ (hu.2.1 x),
    fun a => ⟨hconj (hu.2.2 a).1, fun x => hre x _ ((hu.2.2 a).2 x)⟩⟩

end InstantonFloer.Closed
