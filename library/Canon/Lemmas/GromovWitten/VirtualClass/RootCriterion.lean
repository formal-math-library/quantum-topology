/-
A criterion for root vectors of polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.RootVector
import Canon.Lemmas.GromovWitten.VirtualClass.SphereDisc
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# A criterion for root vectors

Whether a tangent vector at a pole of a polar map is a root vector is read in any holomorphic
parameter of the curve.

## Main results

* `GromovWitten.PolarMap.isRootVector_of_comp`
* `GromovWitten.PolarMap.IsRoots.isRootVector`: the velocities of the roots.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The leading term of a monic polynomial in `u / z`. -/
theorem tendsto_pow_mul_polarPart {X : Type*} {l : Filter X} {Q : Polynomial ℂ} (hQ : Q.Monic)
    (u : ℂ) {z c : X → ℂ} (hz : Tendsto z l (𝓝[≠] 0)) (hc : Tendsto (fun y => c y / z y) l (𝓝 1)) :
    Tendsto (fun y => c y ^ Q.natDegree * polarPart Q u z y) l (𝓝 (u ^ Q.natDegree)) := by
  have h1 : Tendsto (fun w : ℂ => ∑ i ∈ Finset.range (Q.natDegree + 1),
      Q.coeff i * u ^ i * w ^ (Q.natDegree - i)) (𝓝 0) (𝓝 (u ^ Q.natDegree)) := by
    refine (Continuous.tendsto (by fun_prop) 0).trans_eq ?_
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, hQ.coeff_natDegree, Nat.sub_self,
      pow_zero, one_mul, mul_one]
    intro i hi
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.1 hi)).ne', mul_zero]
  have h2 := (hc.pow Q.natDegree).mul (h1.comp (hz.mono_right nhdsWithin_le_nhds))
  rw [one_pow, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [hz.eventually self_mem_nhdsWithin] with y hy
  have hy0 : z y ≠ 0 := hy
  rw [polarPart, Polynomial.eval_eq_sum_range, Finset.mul_sum, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi'
  rw [hd, Nat.add_sub_cancel_left, div_pow, div_pow, pow_add (z y)]
  field_simp

/-- The leading term of a function whose polar part is a monic polynomial in `u / z`. -/
theorem tendsto_pow_mul_of_sub {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p : X}
    {Q : Polynomial ℂ} (hQ : Q.Monic) (hd : 0 < Q.natDegree) (u : ℂ) {z f : X → ℂ}
    (hz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z p) (hz0 : z p = 0) (hz1 : curveDeriv z p 1 = 1)
    (hf : ContinuousAt (fun y => f y - polarPart Q u z y) p) :
    Tendsto (fun y => (chartAt ℂ p y - chartAt ℂ p p) ^ Q.natDegree * f y) (𝓝[≠] p)
      (𝓝 (u ^ Q.natDegree)) := by
  set c : X → ℂ := fun y => chartAt ℂ p y - chartAt ℂ p p
  have h1 : Tendsto (fun y => z y / c y) (𝓝[≠] p) (𝓝 1) := by
    simpa only [hz1, hz0, sub_zero] using tendsto_div_chartAt hz
  have h2 : Tendsto (fun y => c y / z y) (𝓝[≠] p) (𝓝 1) := by
    simpa only [inv_div, inv_one] using h1.inv₀ one_ne_zero
  have h3 : Tendsto z (𝓝[≠] p) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(hz0 ▸ hz.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      (h1.eventually_ne one_ne_zero).mono fun y hy h0 => hy (by rw [h0, zero_div])⟩
  have h4 : Tendsto c (𝓝[≠] p) (𝓝 0) := by
    rw [← sub_self (chartAt ℂ p p)]
    exact ((tendsto_chartAt_punctured p).mono_right nhdsWithin_le_nhds).sub_const _
  have h5 := (tendsto_pow_mul_polarPart hQ u h3 h2).add ((h4.pow Q.natDegree).mul
    (hf.tendsto.mono_left nhdsWithin_le_nhds))
  rw [zero_pow hd.ne', zero_mul, add_zero] at h5
  exact h5.congr fun y => by ring

variable {n : ℕ} {μ : Fin n → ℕ} {P : PolarMap μ} {k : Fin n}

/-- **A root vector in a parameter** `φ` of the curve. -/
theorem PolarMap.isRootVector_of_comp {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {φ : X → P.curve.carrier} {x : X} (hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x)
    (hx : φ x = P.curve.mark k) {s : ℂ}
    (h : Tendsto (fun w => (chartAt ℂ x w - chartAt ℂ x x) ^ μ k / chartInfty (P.toFun (φ w)))
      (𝓝[≠] x) (𝓝 (s ^ μ k))) : P.IsRootVector k (curveDeriv φ x s) := by
  have hψ : Tendsto hφ.localInverse (𝓝[≠] φ x) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hφ.localInverse_contMDiffAt).continuousAt.tendsto
      rw [hφ.localInverse_left_inv hφ.localInverse_mem_target] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds hφ.localInverse_eventuallyEq_right] with q hq hq' he
      exact hq (hq'.symm.trans (congrArg φ he))
  have hd : curveDeriv φ x s = curveDeriv φ x 1 * s := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hφd := hφ.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (φ x) ∘ φ) x :=
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ (φ x)) (mem_chart_source ℂ (φ x))).comp x hφd
  have hc1 := tendsto_div_chartAt hc
  rw [show curveDeriv (chartAt ℂ (φ x) ∘ φ) x 1 = curveDeriv φ x 1 by
    rw [curveDeriv, curveDeriv, hc.mfderiv, hφd.mfderiv]
    rfl] at hc1
  rw [PolarMap.IsRootVector, ← hx, hd, mul_pow]
  refine (((hc1.pow (μ k)).mul h).comp hψ).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hφ.localInverse_eventuallyEq_right,
    hψ.eventually (mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds ℂ x)),
    hψ.eventually self_mem_nhdsWithin] with q hq hqs hqx
  have h0 : chartAt ℂ x (hφ.localInverse q) - chartAt ℂ x x ≠ 0 := fun h0 =>
    hqx ((chartAt ℂ x).injOn hqs (mem_chart_source ℂ x) (sub_eq_zero.1 h0))
  have hq' : φ (hφ.localInverse q) = q := hq
  simp only [Function.comp_apply, hq', div_pow]
  field_simp

/-- **A root vector in a parameter**, where the map is a function `v` that is not zero. -/
theorem PolarMap.isRootVector_of_tendsto {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {φ : X → P.curve.carrier} {x : X} (hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x)
    (hx : φ x = P.curve.mark k) {s : ℂ} (hs : s ≠ 0) {v : X → ℂ}
    (hv : ∀ᶠ w in 𝓝[≠] x, P.toFun (φ w) = v w)
    (h : Tendsto (fun w => (chartAt ℂ x w - chartAt ℂ x x) ^ μ k * v w) (𝓝[≠] x) (𝓝 (s ^ μ k))) :
    P.IsRootVector k (curveDeriv φ x s) := by
  refine PolarMap.isRootVector_of_comp hφ hx (h.congr' ?_)
  filter_upwards [hv, h.eventually_ne (pow_ne_zero (μ k) hs)] with w hw h0
  rw [hw, chartInfty_apply, sphereInv_coe_of_ne (right_ne_zero_of_mul h0), chartZero_coe,
    div_inv_eq_mul]

/-- **The velocities of the roots** are root vectors. -/
theorem PolarMap.IsRoots.isRootVector {R : ℝ} {D : Fin n → ℂ → P.curve.carrier}
    (hD : P.IsRoots R D) (hR : 0 < R) (k : Fin n) : P.IsRootVector k (curveDeriv (D k) 0 1) := by
  have h0 : (0 : ℂ) ∈ rootDisc (μ k) R := by
    rwa [mem_rootDisc, norm_zero, zero_pow (P.order_pos k).ne']
  refine PolarMap.isRootVector_of_comp (hD.isLocalDiffeomorphAt k 0 h0) (hD.apply_zero k)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_rootDisc (μ k) R).mem_nhds h0)] with w hw hwR
  rw [hD.toFun_apply k w hwR, chartInfty_apply, sphereInv_sphereInv, chartZero_coe, one_pow]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id, sub_zero]
  exact (div_self (pow_ne_zero _ hw)).symm

end GromovWitten
