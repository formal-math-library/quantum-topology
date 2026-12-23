/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CircleFamily
import Canon.Lemmas.KTheory.LoopMonodromy

/-!
# A twisting with monodromy along a circle

Over a space with a map to the circle, the family of representations of `KTheory.Winding.familyRep`
for the shift by `c` gives a twisting with monodromy `-c` along a loop of degree one.

## Main results

* `KTheory.Winding.hasLoopMonodromy`: its monodromy.
-/

noncomputable section

open Topology

namespace KTheory.Winding

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

variable [ContinuousSMul G X]

/-- **The monodromy.**  Along a loop of degree one, for a torus on which the character is
`y ↦ exp (2 π i ∑ m i y i)`, the monodromy is `-c m`. -/
theorem hasLoopMonodromy (c : ℤ) (χ : G →* Circle) (hχ : Continuous χ) (p : X → Circle)
    (hp : Continuous p) (hfix : ∀ (g : G) (x : X), g • x = x) {ι : Type*} [Fintype ι]
    (a : (ι → ℝ) → G) (m : ι → ℤ)
    (ha : ∀ y, χ (a y) = Circle.exp (2 * Real.pi * ∑ i, (m i : ℝ) * y i)) (γ : ℝ → X)
    (hγ : Continuous γ) (hloop : γ 1 = γ 0)
    (hpγ : ∀ t, p (γ t) = Circle.exp (2 * Real.pi * t)) :
    (familyRep c χ hχ p hp hfix).twisting.HasLoopMonodromy a γ fun i => -(c : ℝ) * m i := by
  let z : (ι → ℝ) → Circle := fun y => Circle.exp (2 * Real.pi * ∑ i, (m i : ℝ) * y i)
  have hz : Continuous z := by
    simp only [z]
    fun_prop
  refine FamilyRep.hasLoopMonodromy_twisting _ a γ hγ hloop (fun t y => moved c t (z y))
    (fun v => ((continuous_moved c v).comp
      (continuous_fst.prodMk (hz.comp continuous_snd))).continuousOn) ?_ ?_ ?_ _ ?_
  · intro t _ y y'
    rw [← map_mul]
    congr 1
    simp only [z, ← Circle.exp_add, ← mul_add, ← Finset.sum_add_distrib, Pi.add_apply]
  · intro t _ k
    have h1 : z (fun i => (k i : ℝ)) = 1 := Circle.exp_eq_one.2 ⟨∑ i, m i * k i, by
      rw [Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring⟩
    rw [h1, map_one]
  · intro t ht y
    show ∃ w : ℂ, (moved c (phase (p (γ t))) (χ (a y)) : Space →L[ℂ] Space) = _
    rw [hpγ, phase_exp, ha]
    rcases ht.2.lt_or_eq with hlt | rfl
    · rw [Int.fract_eq_self.2 ⟨ht.1, hlt⟩]
      exact ⟨1, (one_smul ℂ _).symm⟩
    · rw [Int.fract_one, moved_zero]
      refine ⟨((z y ^ c : Circle) : ℂ), ?_⟩
      rw [moved_one, smul_smul, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Circle.coe_one, one_smul]
  · intro y
    rw [moved_one, moved_zero]
    congr 2
    simp only [z, ← Circle.exp_intCast_mul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring

end KTheory.Winding

end
