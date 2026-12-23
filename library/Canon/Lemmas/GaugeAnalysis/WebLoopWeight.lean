/-
The weights of the loops of a cylinder datum at given holonomies.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra

/-!
# Weights of loops

At holonomies `(g, R)` the derivative of the function of a cylinder datum along the change of the
`k`-th holonomy by an element of `so(3)` is a linear form, represented by the weight of the loop
through the inner product `-tr (a b) / 2`.  Conjugation invariance makes the weights carried once
around the loops agree in sum with those at the start.

## Main definitions

* `GaugeAnalysis.loopFunctional`, `GaugeAnalysis.loopWeight`.

## Main results

* `GaugeAnalysis.innerEnd_loopWeight`: the weight represents the form.
* `GaugeAnalysis.sum_loopFunctional_conj`: the identity from invariance.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

/-- The infinitesimal rotation about the axis `a`. -/
def soBasis (a : Fin 3) : End3 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (a + 1)).smulRight (EuclideanSpace.single (a + 2) (1 : ℝ)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (a + 2)).smulRight (EuclideanSpace.single (a + 1) (1 : ℝ))

/-- The infinitesimal rotations are skew. -/
theorem star_soBasis (a : Fin 3) : star (soBasis a) = -soBasis a := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v x
  simp [soBasis, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  ring

/-- A skew map is the combination of the infinitesimal rotations by its inner products. -/
theorem eq_sum_soBasis {β : End3} (hβ : star β = -β) :
    β = ∑ a, innerEnd (soBasis a) β • soBasis a := by
  have s := fun k l => ParallelFrame.skew_apply hβ k l
  have sd : ∀ k, β (EuclideanSpace.single k 1) k = 0 := fun k => by linarith [s k k]
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun l => PiLp.ext fun k => ?_)
  have s01 := s 0 1
  have s02 := s 0 2
  have s12 := s 1 2
  fin_cases k <;> fin_cases l <;>
    simp [soBasis, innerEnd, Fin.sum_univ_three, PiLp.inner_apply, sd] <;> linarith

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} (D : CylinderDatum A U w)

/-- The derivative of the function of the datum along the change of the `k`-th holonomy at `p` by
an endomorphism. -/
def loopFunctional (k : Fin D.l) (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) : End3 →L[ℝ] ℝ :=
  (fderiv ℝ D.h p).comp
    (((ContinuousLinearMap.single ℝ (fun _ : Fin D.l => ℍ[ℝ]) k).comp
        (if D.marked k = true then
          -((ContinuousLinearMap.mul ℝ ℍ[ℝ] (p.1 k)).comp ParallelFrame.spinCLM) else 0)).prod
      ((ContinuousLinearMap.single ℝ (fun _ : Fin D.l => End3) k).comp
        (-(ContinuousLinearMap.mul ℝ End3 (p.2 k)))))

/-- The value of the linear form. -/
theorem loopFunctional_apply (k : Fin D.l) (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) (β : End3) :
    loopFunctional D k p β = fderiv ℝ D.h p
      (Pi.single k (if D.marked k = true then -(p.1 k * spinValue β) else 0),
        Pi.single k (-(p.2 k * β))) := by
  cases h : D.marked k <;>
    simp [loopFunctional, h, ParallelFrame.spinCLM_apply, Pi.single_neg]

/-- The weight of the `k`-th loop at the holonomies `p`. -/
def loopWeight (k : Fin D.l) (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) : End3 :=
  ∑ a, loopFunctional D k p (soBasis a) • soBasis a

/-- The weight is skew. -/
theorem star_loopWeight (k : Fin D.l) (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) :
    star (loopWeight D k p) = -loopWeight D k p := by
  rw [loopWeight, ← Finset.sum_neg_distrib]
  refine (star_sum (R := End3) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [star_smul, star_trivial, star_soBasis, smul_neg]

/-- **The weight represents the linear form.** -/
theorem innerEnd_loopWeight (k : Fin D.l) (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) {β : End3}
    (hβ : star β = -β) : innerEnd (loopWeight D k p) β = loopFunctional D k p β := by
  conv_rhs => rw [eq_sum_soBasis hβ]
  simp only [loopWeight, innerEnd_sum_left, innerEnd_smul_left, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The weight is smooth in the holonomies. -/
theorem contDiff_loopWeight (k : Fin D.l) : ContDiff ℝ ∞ (loopWeight D k) := by
  refine ContDiff.sum fun a _ => ContDiff.smul_const ?_ (soBasis a)
  simp only [loopFunctional_apply]
  refine ((D.contDiff_h.fderiv_right (m := ∞) (by simp)).clm_apply (ContDiff.prodMk ?_ ?_))
  · refine (ContinuousLinearMap.single ℝ (fun _ : Fin D.l => ℍ[ℝ]) k).contDiff.comp ?_
    cases D.marked k
    · simpa using contDiff_const
    · simpa using (((contDiff_apply ℝ ℍ[ℝ] k).comp contDiff_fst).mul contDiff_const).neg
  · exact (ContinuousLinearMap.single ℝ (fun _ : Fin D.l => End3) k).contDiff.comp
      (((contDiff_apply ℝ End3 k).comp contDiff_snd).mul contDiff_const).neg

/-- Every element of `so(3)` is the velocity of a path of rotations with quaternions over it. -/
theorem exists_path_lifts {β : End3} (hβ : star β = -β) :
    ∃ (s : ℝ → ℍ[ℝ]) (G : ℝ → End3), (∀ ε, LiftsRotation (s ε) (G ε)) ∧ s 0 = 1 ∧ G 0 = 1 ∧
      HasDerivAt s (spinValue β) 0 ∧ HasDerivAt G β 0 := by
  obtain ⟨s, hs0, hs⟩ := LinearEquationLine.exists_solution
    (continuous_const : Continuous fun _ : ℝ => spinValue β)
  obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution
    (continuous_const : Continuous fun _ : ℝ => β)
  refine ⟨s, G, fun ε => liftsRotation_of_pairing ?_ fun v => ?_, hs0, hG0,
    by simpa [hs0] using hs 0, by simpa [hG0] using hG 0⟩
  · have hd : ∀ r, HasDerivAt (fun r => star (s r) * s r) 0 r := fun r => by
      refine ((hs r).star.mul (hs r)).congr_deriv ?_
      rw [star_mul, Quaternion.star_eq_neg.2 (spin_re β)]
      noncomm_ring
    rw [is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) ε 0,
      hs0, star_one, one_mul]
  · have hneg : spinValue (-β) = -spinValue β := map_neg ParallelFrame.spinCLM β
    have hd : ∀ r, HasDerivAt (fun r => star (s r) * imQuaternion (G r v) * s r) 0 r := fun r =>
      hasDerivAt_spinPairing (a := -β) (by rw [star_neg, hβ]) (by simpa using hG r)
        (by simpa [hneg] using hs r) v
    rw [is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) ε 0,
      hs0, hG0, star_one, one_mul, mul_one]
    rfl

/-- **The identity from invariance.**  Carrying `β` once around each loop does not change the
sum of the linear forms at holonomies in the lift over the rotations. -/
theorem sum_loopFunctional_conj {p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)}
    (hunit : ∀ k, p.2 k * star (p.2 k) = 1)
    (hlift : ∀ k, D.marked k = true → LiftsRotation (p.1 k) (p.2 k))
    (hone : ∀ k, D.marked k = false → p.1 k = 1) {β : End3} (hβ : star β = -β) :
    ∑ k, loopFunctional D k p (star (p.2 k) * β * p.2 k) = ∑ k, loopFunctional D k p β := by
  obtain ⟨s, G, hl, hs0, hG0, hs, hG⟩ := exists_path_lifts hβ
  have hu : HasDerivAt (fun ε => fun k => s ε * p.1 k * star (s ε))
      (fun k => spinValue β * p.1 k - p.1 k * spinValue β) 0 := hasDerivAt_pi.2 fun k => by
    refine ((hs.mul_const (p.1 k)).mul hs.star).congr_deriv ?_
    rw [hs0, star_one, Quaternion.star_eq_neg.2 (spin_re β)]
    noncomm_ring
  have hv : HasDerivAt (fun ε => fun k => G ε * p.2 k * star (G ε))
      (fun k => β * p.2 k - p.2 k * β) 0 := hasDerivAt_pi.2 fun k => by
    refine ((hG.mul_const (p.2 k)).mul hG.star).congr_deriv ?_
    rw [hG0, star_one, hβ]
    noncomm_ring
  have h0 := ((D.contDiff_h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0
    (hu.prodMk hv)
  simp only [Function.comp_def, D.invariant_h _ _ (hl _), hs0, hG0, star_one, one_mul, mul_one]
    at h0
  have key := h0.unique (hasDerivAt_const 0 (D.h p))
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← key]
  simp only [neg_sub, loopFunctional_apply, ← map_sub, ← map_sum, ← map_neg]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub] <;> funext j <;>
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun k _ hk => by simp [Pi.single_eq_of_ne hk.symm]) (by simp), Pi.sub_apply,
      Pi.single_eq_same, Pi.single_eq_same]
  · cases hj : D.marked j
    · simp [hone j hj]
    · have hs := ParallelFrame.lifts_star (hlift j hj)
      have e := spinValue_conj hs.1 hβ
      rw [star_star, star_star] at e
      obtain ⟨hq, -⟩ := ParallelFrame.unit_mul_star (hlift j hj).1
      simp only [if_true, e, ← mul_assoc, hq, one_mul]
      abel
  · simp only [← mul_assoc, hunit j, one_mul]
    abel

end GaugeAnalysis

end
