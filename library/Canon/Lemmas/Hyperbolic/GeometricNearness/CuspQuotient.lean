/-
The thick part of the quotient of hyperbolic space by a horizontal translation: a cusp.
-/
import Canon.Lemmas.Hyperbolic.GeometricNearness.Quotient
import Canon.Lemmas.Hyperbolic.HalfSpaceModelTranslationGroup

/-!
# The thick part of a cusp

The quotient of hyperbolic space by the powers of the translation `τ x = x + e₀` has thin points
for every `ε > 0`, those high above the boundary, and thick points, those below.

## Main results

* `Hyperbolic.QuotientManifold.finite_zpowers_translation`: the action is properly discontinuous.
* `Hyperbolic.QuotientManifold.exists_cusp_thickPart`: the thick part of the cusp, exactly.
-/

open Set Metric

noncomputable section

namespace Hyperbolic.QuotientManifold

variable {n : ℕ} {τ : HalfSpaceModel (n + 1) ≃ᵢ HalfSpaceModel (n + 1)}

/-- The powers of a horizontal unit translation act properly discontinuously. -/
theorem finite_zpowers_translation
    (hτ : ∀ x : HalfSpaceModel (n + 1), (τ x).1 = x.1 + EuclideanSpace.single 0 (1 : ℝ))
    (c : HalfSpaceModel (n + 1)) (r : ℝ) :
    {g : HalfSpaceModel (n + 1) ≃ᵢ HalfSpaceModel (n + 1) |
      g ∈ Subgroup.zpowers τ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  set C : ℝ := Real.cosh (2 * r) with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (2 * c.height * C) ^ 2 * (C - 1))
  refine ((Finset.Icc (-(N : ℤ)) N).finite_toSet.image fun k => τ ^ k).subset ?_
  rintro g ⟨hg, -, ⟨y, hy, rfl⟩, hgy⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  refine ⟨k, ?_, rfl⟩
  rw [mem_closedBall] at hy hgy
  have hr : 0 ≤ r := dist_nonneg.trans hy
  have hyc : Real.cosh (dist y c) ≤ C := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith)]; linarith)
  have hh : 0 < y.height := y.2
  have hc0 : 0 < c.height := c.2
  have hy2 : y.height ≤ 2 * c.height * C := by
    rw [HalfSpaceModel.cosh_dist] at hyc
    have h1 : (y.height - c.height) ^ 2 ≤ ‖y.1 - c.1‖ ^ 2 := by
      have := PiLp.norm_apply_le (y.1 - c.1) (Fin.last (n + 1))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : 1 + (y.height - c.height) ^ 2 / (2 * y.height * c.height) ≤ C :=
      le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) hyc
    have h3 : (y.height - c.height) ^ 2 ≤ (C - 1) * (2 * y.height * c.height) := by
      rw [← div_le_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg c.height]
  have hd : Real.cosh (dist y ((τ ^ k) y)) ≤ C := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith)]
    linarith [dist_triangle_right y ((τ ^ k) y) c])
  rw [HalfSpaceModel.cosh_dist_of_eq_add_smul_single
    (HalfSpaceModel.zpow_apply_coe_of_add_single hτ k y)] at hd
  have hk : (k : ℝ) ^ 2 < N := by
    have h4 : (k : ℝ) ^ 2 ≤ (C - 1) * (2 * y.height ^ 2) := by
      rw [← div_le_iff₀ (by positivity)]; linarith
    have h5 : y.height ^ 2 ≤ (2 * c.height * C) ^ 2 := pow_le_pow_left₀ hh.le hy2 2
    have hC1 : 0 ≤ C - 1 := sub_nonneg.2 (Real.one_le_cosh _)
    nlinarith [mul_le_mul_of_nonneg_left h5 hC1]
  have hk' : k ^ 2 < (N : ℤ) := by exact_mod_cast hk
  simp only [Finset.coe_Icc, mem_Icc]
  constructor <;> nlinarith [sq_nonneg (k + 1), sq_nonneg (k - 1)]

/-- The cusp: the quotient by a horizontal unit translation is a hyperbolic manifold in which the
point below `p`, of height `h`, is `ε`-thick exactly when `cosh ε ≤ 1 + 1 / (2 h²)`. -/
theorem exists_cusp_thickPart (n : ℕ) :
    ∃ (τ : HalfSpaceModel (n + 1) ≃ᵢ HalfSpaceModel (n + 1))
      (S : ManifoldStructure (n + 2) (QuotientManifold (Subgroup.zpowers τ))),
      ∀ (p : HalfSpaceModel (n + 1)) (ε : ℝ), 0 ≤ ε →
        (mk _ p ∈ S.thickPart ε ↔ Real.cosh ε ≤ 1 + 1 / (2 * p.height ^ 2)) := by
  let τ : HalfSpaceModel (n + 1) ≃ᵢ HalfSpaceModel (n + 1) :=
    HalfSpaceModel.translation (EuclideanSpace.single 0 (1 : ℝ))
      HalfSpaceModel.single_zero_apply_last
  have hτ : ∀ x : HalfSpaceModel (n + 1), (τ x).1 = x.1 + EuclideanSpace.single 0 (1 : ℝ) :=
    fun _ => rfl
  have hfree : ∀ g ∈ Subgroup.zpowers τ, ∀ x : HalfSpaceModel (n + 1), g x = x → g = 1 :=
    fun g hg x hx => HalfSpaceModel.eq_one_of_mem_zpowers_of_apply_eq_of_add_single hτ hg hx
  refine ⟨τ, manifoldStructure hfree (finite_zpowers_translation hτ), fun p ε hε => ?_⟩
  have hcosh : Real.cosh (dist p (τ p)) = 1 + 1 / (2 * p.height ^ 2) := by
    rw [HalfSpaceModel.cosh_dist_of_eq_add_smul_single (k := 1) (by rw [one_smul]; exact hτ p),
      one_pow]
  have hne : τ ≠ 1 := fun h => by
    have hh : 0 < p.height := p.2
    rw [h] at hcosh
    simp at hcosh
    linarith [hcosh, hh]
  have hle : ε ≤ dist p (τ p) ↔ Real.cosh ε ≤ 1 + 1 / (2 * p.height ^ 2) := by
    rw [← hcosh, Real.cosh_le_cosh, abs_of_nonneg hε, abs_of_nonneg dist_nonneg]
  rw [mk_mem_thickPart_iff hfree (finite_zpowers_translation hτ), ← hle]
  refine ⟨fun h => h τ (Subgroup.mem_zpowers τ) hne, fun h g hg hg1 => h.trans ?_⟩
  by_contra hcon
  refine hg1 (HalfSpaceModel.eq_one_of_mem_zpowers_of_dist_lt_of_add_single hτ hg (x := p) ?_)
  rw [dist_comm (g p), dist_comm (τ p)]
  exact not_le.1 hcon

end Hyperbolic.QuotientManifold

end
