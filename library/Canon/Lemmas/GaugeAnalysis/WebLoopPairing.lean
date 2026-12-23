/-
The pairing of a covariant weight along a curve with a one-form of a bifold bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WebRotationFrames

/-!
# Pairing along a curve

A weight at a time of a curve gives an endomorphism in each frame over the point, conjugated by
the changes of frames.  Its inner product with a one-form on the velocity, read along any lift of
the curve, does not depend on the lift.

## Main definitions

* `GaugeAnalysis.loopPairing`.

## Main results

* `GaugeAnalysis.innerEnd_conj_swap`: conjugation moves across the inner product.
* `GaugeAnalysis.loopPairing_eq`: the pairing in any lift.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- Conjugation moves across the inner product. -/
theorem innerEnd_conj_swap (T a b : End3) :
    innerEnd (T * a * star T) b = innerEnd a (star T * b * T) := by
  rw [innerEnd_eq_trace, innerEnd_eq_trace,
    show star (T * a * star T) * b = T * (star a * star T * b) by
      simp [star_mul, mul_assoc],
    ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm,
    ← ContinuousLinearMap.toLinearMap_mul]
  simp only [mul_assoc]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

open Classical in
/-- The inner product of the weight `Φ` with the form `b` on the velocity of `c` at `t`, along a
lift of `c` to regular points; `0` where there is none. -/
def loopPairing (c : ℝ → M) (Φ : A.Index → Coord n → End3) (b : FrameOneForm A) (t : ℝ) : ℝ :=
  if h : ∃ (i : A.Index) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t ∧
      ∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = c r then
    innerEnd (Φ h.choose (h.choose_spec.choose t))
      (formPotential b h.choose (h.choose_spec.choose t) (deriv h.choose_spec.choose t))
  else 0

variable [IsManifold I ∞ M] {P : BifoldBundle A}

/-- **The pairing in any lift.** -/
theorem loopPairing_eq {b : FrameOneForm A} (hb : P.IsOneForm b) {c : ℝ → M} {t : ℝ}
    {Φ : A.Index → Coord n → End3}
    (hΦ : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = c t →
      A.chart j y = c t → Φ j y = P.transition i j x y * Φ i x * star (P.transition i j x y))
    {i : A.Index} {δ : ℝ → Coord n} (hδ : ContDiffAt ℝ 1 δ t)
    (hl : ∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = c r) :
    loopPairing c Φ b t = innerEnd (Φ i (δ t)) (formPotential b i (δ t) (deriv δ t)) := by
  have h : ∃ (i : A.Index) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t ∧
      ∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = c r := ⟨i, δ, hδ, hl⟩
  obtain ⟨hδ', hl'⟩ := h.choose_spec.choose_spec
  simp only [loopPairing, dif_pos h]
  generalize h.choose_spec.choose = δ' at hδ' hl'
  generalize h.choose = j at hl'
  obtain ⟨hi, hci⟩ := hl.self_of_nhds
  obtain ⟨hj, hcj⟩ := hl'.self_of_nhds
  obtain ⟨W, ψ, hψ, hxW, hψx, -⟩ := exists_lift_regular hi hj.1 (hci.trans hcj.symm)
  have hψs : DifferentiableAt ℝ ψ (δ t) :=
    (hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hxW)).differentiableAt (by simp)
  have he : δ' =ᶠ[𝓝 t] fun r => ψ (δ r) := by
    filter_upwards [hl, hl', (hδ.continuousAt.prodMk hδ'.continuousAt).eventually
      (eventually_eq_lift hi hj.1 (hci.trans hcj.symm) hψs.continuousAt hψx
        (eventually_of_mem (hψ.1.mem_nhds hxW) hψ.2.2.2.2))] with r hr hr' h''
    exact h'' (hr.2.trans hr'.2.symm)
  have hd : deriv δ' t = fderiv ℝ ψ (δ t) (deriv δ t) := by
    rw [he.deriv_eq]
    exact (hψs.hasFDerivAt.comp_hasDerivAt t (hδ.differentiableAt (by simp)).hasDerivAt).deriv
  set T := P.transition i j (δ t) (δ' t)
  have hT : star T * T = 1 := (P.isRotation i j _ _ hi hj (hci.trans hcj.symm)).1
  have hlaw : formPotential b j (δ' t) (deriv δ' t) * T =
      T * formPotential b i (δ t) (deriv δ t) := by
    have hv : deriv δ t = ∑ μ, deriv δ t μ • EuclideanSpace.single μ (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    rw [hd]
    nth_rewrite 1 [hv]
    simp only [formPotential_apply, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have := fun μ => hb.2.2.2 i j W ψ hψ (δ t) hxW hi.2 μ
    simp only [T, hψx] at this ⊢
    simp only [← this, jacobian, Matrix.of_apply, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum,
      smul_smul]
  rw [hΦ i j _ _ hi hj hci hcj, innerEnd_conj_swap, mul_assoc, hlaw, ← mul_assoc, hT, one_mul]

end GaugeAnalysis

end
