/-
One term of the derivative of the gradient of a perturbation, as a linear map of the direction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SobolevJets
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz

/-!
# One term of the derivative of the gradient

The line derivative of one gradient is homogeneous in the direction, a smooth imaginary form, and
bounded from `L²_m` to `L²_m` by a multiple of the weight, for every `m ≥ 2`.

## Main results

* `FarTopology.InstantonClosed.isConnection_derivAlong_grad`: a smooth imaginary form.
* `FarTopology.InstantonClosed.exists_sobolevNorm_derivAlong_grad_le`: the bound.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e) (i : ℕ)
  {A b : Form M}

/-- The line derivative of one gradient is homogeneous in the direction. -/
theorem derivAlong_grad_smul (hA : IsConnection A) (hb : IsConnection b) (c : ℝ) :
    derivAlong (P.grad i) 1 A (c • b) = c • derivAlong (P.grad i) 1 A b := by
  funext a x
  simp only [derivAlong, iteratedDeriv_one, Pi.smul_apply]
  set g : ℝ → ℍ[ℝ] := fun s => P.grad i (A + s • b) a x
  have hg : HasDerivAt g (_root_.deriv g 0) 0 :=
    (((P.smooth_along i A b hA hb).2 a x).differentiable (by simp) 0).hasDerivAt
  have hg' : HasDerivAt g (_root_.deriv g 0) (0 * c) := by simpa using hg
  have h := hg'.scomp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const c)
  rw [one_mul] at h
  refine HasDerivAt.deriv (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  simp [g, smul_smul]

/-- The line derivative of one gradient is a smooth imaginary form. -/
theorem isConnection_derivAlong_grad (hA : IsConnection A) (hb : IsConnection b) :
    IsConnection (derivAlong (P.grad i) 1 A b) := by
  refine fun a => ⟨?_, fun x => ?_⟩
  · rw [show derivAlong (P.grad i) 1 A b a = fun x =>
      _root_.deriv (fun s : ℝ => P.grad i (A + s • b) a x) 0 from
        funext fun x => by simp [derivAlong, iteratedDeriv_one]]
    exact contMDiff_deriv_grad P i hA hb a
  · simp only [derivAlong, iteratedDeriv_one]
    let re : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hre : ∀ s : ℝ, re (P.grad i (A + s • b) a x) = 0 := fun s =>
      ((P.isGradient i _ (hA.add (hb.smul s))).1 a).2 x
    exact (re.hasFDerivAt.comp_hasDerivAt 0
      (((P.smooth_along i A b hA hb).2 a x).differentiable (by simp) 0).hasDerivAt).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => hre s))

omit i in
/-- **The line derivatives of the gradients are bounded on `L²_m`** by multiples of the weights. -/
theorem exists_sobolevNorm_derivAlong_grad_le (hA : IsConnection A) {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i b, IsConnection b →
      sobolevNorm e m 2 (derivAlong (P.grad i) 1 A b) ≤
        K * P.weight i * sobolevNorm e m 2 b := by
  have := P.compactSpace
  obtain ⟨K, hK⟩ := P.bound_grad_sobolev 1 m 2 le_rfl (by omega)
  have hSA : 0 ≤ sobolevNorm e m 2 A := sobolevNorm_two_nonneg m A
  refine ⟨|K| * (1 + sobolevNorm e m 2 A) ^ m, by positivity, fun i b hb => ?_⟩
  set S := sobolevNorm e m 2 b
  have hS : 0 ≤ S := sobolevNorm_two_nonneg m b
  set B := |K| * (1 + sobolevNorm e m 2 A) ^ m * P.weight i
  have hB : 0 ≤ B := mul_nonneg (by positivity) (P.weight_pos i).le
  have hscale : ∀ t : ℝ, S < t → sobolevNorm e m 2 (derivAlong (P.grad i) 1 A b) ≤ B * t := by
    intro t ht
    have ht0 : 0 < t := hS.trans_lt ht
    have h1 : sobolevNorm e m ((2 : ℕ) : ℝ) (t⁻¹ • b) ≤ 1 := by
      rw [Nat.cast_ofNat, sobolevNorm_const_smul m two_pos _ hb, abs_of_pos (inv_pos.2 ht0),
        inv_mul_le_iff₀ ht0, mul_one]
      exact ht.le
    have h2 := hK i A _ hA (hb.smul t⁻¹) h1
    rw [Nat.cast_ofNat, derivAlong_grad_smul P i hA hb,
      sobolevNorm_const_smul m two_pos _ (isConnection_derivAlong_grad P i hA hb),
      abs_of_pos (inv_pos.2 ht0), inv_mul_le_iff₀ ht0] at h2
    refine h2.trans ?_
    rw [mul_comm B t]
    refine mul_le_mul_of_nonneg_left ?_ ht0.le
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le) (by positivity))
      (le_of_eq (by ring))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (hscale (S + ε / (B + 1)) (lt_add_of_pos_right _ (by positivity))).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end FarTopology.InstantonClosed
