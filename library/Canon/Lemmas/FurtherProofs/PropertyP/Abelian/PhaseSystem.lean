/-
The transports of abelian forms along paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Block
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BasePoint
import Canon.Lemmas.FurtherProofs.PropertyP.End.AbelianForm

/-!
# The transports of abelian forms along paths

The transport of an abelian form along a path is given by the angles by which the functions turn, or
by the angles of roots of the functions.

## Main results

* `FurtherProofs.PropertyP.IsPhaseSystem.transport_along`: the transport.
* `FurtherProofs.PropertyP.IsPhaseSystem.isAbelianOn`: abelian forms are abelian.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] starModule_quaternion

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {ι : Type*} [Fintype ι] {κ : N → ℍ[ℝ]}
  {v : ι → N → ℂ} {x y : N}

namespace IsPhaseSystem

/-- **The transport of an abelian form** along a path. -/
theorem transport_along (hv : IsPhaseSystem q κ v) (ht : IsTwist e.toFun q) (t : ι → ℝ)
    (δ : SmoothPath e.toFun x y) {ℓ : ι → ℝ → ℝ} (hℓ : HasAngles v δ.point ℓ) (s : ℝ) :
    transport (δ.along (abelianForm e κ v t)) s =
      circleUnit (hv.mul_self x) (Circle.exp (-∑ k, t k * ℓ k s)) := by
  have hA := hv.isConnection e t ht
  have hδ := δ.contMDiff_point.continuous
  set U : ℝ → ℍ[ℝ] := fun s => circleUnit (hv.mul_self x) (Circle.exp (-∑ k, t k * ℓ k s))
  have hU : ∀ s, HasDerivAt U (-(δ.along (abelianForm e κ v t) s * U s)) s := fun s => by
    obtain ⟨V, hV, hsV, h1, h2⟩ := hv.exists_isOpen_slitPlane (δ.point s)
    have h3 := hv.isUnitGauge_abelianForm e t h1 h2
    set h : N → unitary ℍ[ℝ] := fun y => circleUnit (hv.mul_self (δ.point s))
      (Circle.exp (∑ k, t k * (v k y / v k (δ.point s)).arg))
    have h4 : h (δ.point s) = 1 := by simp [h, hv.ne_zero]
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ])) (δ.point s) :=
      (h3.1.contMDiffAt (hV.mem_nhds hsV)).mdifferentiableAt (by simp)
    have h5 : ∀ i, Manifold.frameDeriv e.toFun i (fun y => star (h y : ℍ[ℝ])) (δ.point s) =
        -abelianForm e κ v t i (δ.point s) := fun i => by
      have h6 := h3.2 _ hsV i
      rw [h4, OneMemClass.coe_one, star_one, one_mul] at h6
      refine (Manifold.frameDeriv_clm_apply e.toFun i
        (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).toContinuousLinearMap hd).trans ?_
      rw [← Quaternion.star_eq_neg.2 ((hA i).2.1 _), h6]
      rfl
    have h6 : ∀ᶠ r in 𝓝 s, U r = star (h (δ.point r) : ℍ[ℝ]) * U s := by
      have h7 : ∀ k, ∀ᶠ r in 𝓝 s, ℓ k r - ℓ k s = (v k (δ.point r) / v k (δ.point s)).arg :=
        fun k => by
          have h8 : ContinuousAt (fun r => (v k (δ.point r) / v k (δ.point s)).arg) s :=
            (Complex.continuousAt_arg (h2 _ hsV k)).comp
              (f := fun r => v k (δ.point r) / v k (δ.point s))
              (((hv.contMDiff k).continuous.comp hδ).div_const _).continuousAt
          have h9 : ContinuousAt (fun r => |ℓ k r - ℓ k s -
              (v k (δ.point r) / v k (δ.point s)).arg|) s :=
            (((hℓ.continuous k).continuousAt.sub continuousAt_const).sub h8).abs
          filter_upwards [h9.eventually (gt_mem_nhds (show _ < 2 * Real.pi by
            simp [hv.ne_zero, Real.pi_pos]))] with r hr
          refine eq_of_exp_eq ?_ hr
          have h10 := Complex.norm_mul_exp_arg_mul_I (v k (δ.point r) / v k (δ.point s))
          rw [norm_div, hv.norm_eq_one, hv.norm_eq_one, div_one, Complex.ofReal_one, one_mul] at h10
          rw [h10, hℓ.apply_eq k r, hℓ.apply_eq k s, mul_div_mul_left _ _ (hv.ne_zero k _),
            ← Complex.exp_sub, Complex.ofReal_sub, sub_mul]
      have hk : κ (δ.point s) = κ x := by rw [hv.apply_eq hδ s 0, δ.point_zero]
      filter_upwards [eventually_all.2 h7] with r hr
      show (circleUnit _ _ : ℍ[ℝ]) = ((h (δ.point r))⁻¹ * circleUnit _ _ : unitary ℍ[ℝ])
      simp only [h, hk, inv_circleUnit_mul, ← hr, mul_sub, Finset.sum_sub_distrib]
      congr 3
      ring
    have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (h y : ℍ[ℝ])) (δ.point s) :=
      ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).differentiableAt.mdifferentiableAt).comp _ hd
    have h7 := ((δ.hasVelocityAt s).hasDerivAt_comp hs).mul_const (U s)
    refine (h7.congr_of_eventuallyEq h6).congr_deriv ?_
    simp only [h5, smul_neg, Finset.sum_neg_distrib, neg_mul]
    rfl
  have h1 := (δ.isImaginaryPath_along hA).eq_transport_mul hU s
  have h2 : U 0 = 1 := by simp [U, hℓ.apply_zero]
  rw [h2, mul_one] at h1
  exact h1.symm

/-- **Abelian forms are abelian** for all roots of the functions. -/
theorem isAbelianOn (hv : IsPhaseSystem q κ v) (ht : IsTwist e.toFun q) (t : ι → ℝ) (O : Set N)
    (x : N) {c : ι → N → ℂ} {n : ι → ℕ} (hc : ∀ k y, c k y ^ n k = v k y) :
    IsAbelianOn e.toFun O c x (abelianForm e κ v t) fun k => t k * n k := by
  refine ⟨1, Complex.lift ⟨-κ x, by rw [neg_mul_neg, hv.mul_self]⟩, fun _ => norm_one,
    fun y _ δ ℓ hℓ => ?_⟩
  have h1 : HasAngles v δ.point fun k s => n k * ℓ k s :=
    ⟨fun k => continuous_const.mul (hℓ.continuous k), fun k => by simp [hℓ.apply_zero],
      fun k s => by
        rw [← hc, ← hc, hℓ.apply_eq, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
        push_cast
        rfl⟩
  rw [hv.transport_along ht t δ h1, coe_circleUnit_exp, Complex.lift_apply, Complex.liftAux_apply,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Algebra.algebraMap_eq_smul_one]
  simp [mul_assoc]

end IsPhaseSystem

end FurtherProofs.PropertyP

end
