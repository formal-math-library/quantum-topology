/-
Products of decay functions with slowly decaying factors.
-/
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.FurtherTheorems.AutomorphicEquivalence

/-!
# Decay functions

* `FurtherTheorems.SpectralFlow.isDecayFunction_mul`: a decay function times a non-increasing function
  `g` with `g r * g s ≤ g (r + s)` is one.
* `FurtherTheorems.SpectralFlow.isDecayFunction_exp_mul`: the case of an exponential.
* `FurtherTheorems.SpectralFlow.isSummableWeight`: decay functions are summable weights.
-/

open Set LatticeDynamics FurtherTheorems.AutomorphicEquivalence

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [PseudoMetricSpace V] {F g : ℝ → ℝ} {C : ℝ}

/-- A decay function times a non-increasing and logarithmically superadditive function is a decay
function with the same convolution constant. -/
theorem isDecayFunction_mul (hF : IsDecayFunction V F C) (hg : ∀ r, 0 ≤ r → 0 < g r)
    (hanti : AntitoneOn g (Ici 0)) (hmul : ∀ r s, 0 ≤ r → 0 ≤ s → g r * g s ≤ g (r + s)) :
    IsDecayFunction V (fun r => g r * F r) C where
  pos r hr := mul_pos (hg r hr) (hF.pos r hr)
  antitoneOn r hr s hs hrs := mul_le_mul (hanti hr hs hrs) (hF.antitoneOn hr hs hrs)
    (hF.pos s hs).le (hg r hr).le
  exists_sum_le := by
    obtain ⟨M, hM⟩ := hF.exists_sum_le
    refine ⟨g 0 * M, fun x S => le_trans ?_ (mul_le_mul_of_nonneg_left (hM x S) (hg 0 le_rfl).le)⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (hanti self_mem_Ici dist_nonneg dist_nonneg) (hF.pos _ dist_nonneg).le
  const_pos := hF.const_pos
  sum_mul_le x y S := by
    calc _ ≤ ∑ z ∈ S, g (dist x y) * (F (dist x z) * F (dist z y)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [mul_mul_mul_comm]
          exact mul_le_mul_of_nonneg_right ((hmul _ _ dist_nonneg dist_nonneg).trans
            (hanti dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (dist_triangle x z y)))
            (mul_pos (hF.pos _ dist_nonneg) (hF.pos _ dist_nonneg)).le
      _ ≤ _ := by
          rw [← Finset.mul_sum, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hF.sum_mul_le x y S) (hg _ dist_nonneg).le

/-- A decay function times a decreasing exponential is a decay function. -/
theorem isDecayFunction_exp_mul (hF : IsDecayFunction V F C) {a : ℝ} (ha : 0 ≤ a) :
    IsDecayFunction V (fun r => Real.exp (-a * r) * F r) C :=
  isDecayFunction_mul hF (fun _ _ => Real.exp_pos _)
    (fun _ _ _ _ h => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 ha)))
    fun r s _ _ => by rw [← Real.exp_add, mul_add]

/-- A decay function of the distance is a summable weight. -/
theorem isSummableWeight (hF : IsDecayFunction V F C) :
    IsSummableWeight fun x y : V => F (dist x y) where
  nonneg _ _ := (hF.pos _ dist_nonneg).le
  convolution := ⟨C, hF.const_pos, hF.sum_mul_le⟩
  summable x := hF.exists_sum_le.elim fun _ hM =>
    summable_of_sum_le (fun _ => (hF.pos _ dist_nonneg).le) (hM x)

end FurtherTheorems.SpectralFlow
