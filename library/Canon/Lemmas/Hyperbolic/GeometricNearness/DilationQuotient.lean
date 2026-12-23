/-
A hyperbolic surface whose thick part is neither empty nor everything.
-/
import Canon.Lemmas.Hyperbolic.GeometricNearness.Quotient
import Canon.Lemmas.Hyperbolic.HalfSpaceModelDilationGroup

/-!
# A proper thick part

In the quotient of the hyperbolic plane by the powers of the dilation `γ : x ↦ 2 x` the shortest
essential loop at the point below `x` has length `d(x, γ x)`, which is `log 2` on the axis and
grows away from it. So with `ε = d(x, γ x)` for the point `x = (1, 1)` the point below `x` is
thick and the point below `(0, 1)` is not.

## Main results

* `Hyperbolic.QuotientManifold.finite_zpowers_dilation`: the action is properly discontinuous.
* `Hyperbolic.QuotientManifold.exists_thickPart_proper`: the surface.
-/

open Set Metric

noncomputable section

namespace Hyperbolic.QuotientManifold

/-- The powers of the dilation `x ↦ 2 x` act properly discontinuously on the hyperbolic plane. -/
theorem finite_zpowers_dilation (c : HalfSpaceModel 1) (r : ℝ) :
    {g : HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1 |
      g ∈ Subgroup.zpowers (HalfSpaceModel.dilation 2 two_pos) ∧
        (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  set γ : HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1 := HalfSpaceModel.dilation 2 two_pos
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * Real.cosh (2 * r)) (one_lt_two (α := ℝ))
  refine ((Finset.Icc (-(N : ℤ)) N).finite_toSet.image fun k => γ ^ k).subset ?_
  rintro g ⟨hg, -, ⟨y, hy, rfl⟩, hgy⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  refine ⟨k, ?_, rfl⟩
  have hd : dist y ((γ ^ k) y) ≤ 2 * r := by
    have h1 := dist_triangle_right y ((γ ^ k) y) c
    rw [mem_closedBall] at hy hgy
    linarith
  set a : ℝ := (2 : ℝ) ^ k with ha
  have hpos : 0 < a := zpow_pos two_pos k
  have hh : 0 < y.height := y.2
  have hcosh : Real.cosh (dist y ((γ ^ k) y)) ≤ Real.cosh (2 * r) :=
    Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg dist_nonneg]
      exact hd.trans (le_abs_self _))
  rw [HalfSpaceModel.cosh_dist_of_eq_smul y _ hpos
    (HalfSpaceModel.zpow_apply_coe_of_two_smul (fun _ => rfl) k y)] at hcosh
  have hq : 1 ≤ ‖y.1‖ ^ 2 / y.height ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    refine pow_le_pow_left₀ hh.le ?_ 2
    exact (le_abs_self _).trans (PiLp.norm_apply_le y.1 (Fin.last 1))
  have hsum : a + a⁻¹ ≤ 2 * Real.cosh (2 * r) := by
    have e : (1 - a) ^ 2 * ‖y.1‖ ^ 2 / (2 * a * y.height ^ 2) =
        (1 - a) ^ 2 / (2 * a) * (‖y.1‖ ^ 2 / y.height ^ 2) := by
      field_simp
    rw [e] at hcosh
    have h3 := le_mul_of_one_le_right (show 0 ≤ (1 - a) ^ 2 / (2 * a) by positivity) hq
    have e2 : a + a⁻¹ = 2 * (1 + (1 - a) ^ 2 / (2 * a)) := by
      field_simp
      ring
    linarith
  have hbound : ∀ b : ℝ, 0 < b → b + b⁻¹ ≤ 2 * Real.cosh (2 * r) → b < (2 : ℝ) ^ (N : ℤ) :=
    fun b hb h => by
      rw [zpow_natCast]
      linarith [inv_pos.2 hb]
  have h1 : k < N := (zpow_lt_zpow_iff_right₀ one_lt_two).1 (hbound a hpos hsum)
  have h2 : -k < N := (zpow_lt_zpow_iff_right₀ one_lt_two).1 (hbound ((2 : ℝ) ^ (-k))
    (zpow_pos two_pos _) (by rw [zpow_neg, ← ha, inv_inv, add_comm]; exact hsum))
  simp only [Finset.coe_Icc, mem_Icc]
  omega

/-- A hyperbolic surface with a positive `ε` for which some points are thick and some are not. -/
theorem exists_thickPart_proper :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 2 M) (ε : ℝ),
      0 < ε ∧ (S.thickPart ε).Nonempty ∧ S.thickPart ε ≠ univ := by
  set γ : HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1 := HalfSpaceModel.dilation 2 two_pos
  have hγ : ∀ x : HalfSpaceModel 1, (γ x).1 = (2 : ℝ) • x.1 := fun _ => rfl
  have hfree : ∀ g ∈ Subgroup.zpowers γ, ∀ x : HalfSpaceModel 1, g x = x → g = 1 :=
    fun g hg x hx => HalfSpaceModel.eq_one_of_mem_zpowers_of_apply_eq hγ hg hx
  let p : HalfSpaceModel 1 := ⟨!₂[1, 1], by simp⟩
  let q : HalfSpaceModel 1 := ⟨!₂[0, 1], by simp⟩
  have hcosh : ∀ x : HalfSpaceModel 1, Real.cosh (dist x (γ x)) =
      1 + (1 - 2) ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) / (2 * 2 * x.1 1 ^ 2) := fun x => by
    rw [HalfSpaceModel.cosh_dist_of_eq_smul x (γ x) two_pos (hγ x), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, HalfSpaceModel.height]
  have hlt : dist q (γ q) < dist p (γ p) := by
    have h : Real.cosh (dist q (γ q)) < Real.cosh (dist p (γ p)) := by
      rw [hcosh, hcosh]
      simp [p, q]
      norm_num
    simpa [abs_of_nonneg dist_nonneg] using Real.cosh_lt_cosh.1 h
  have hγ1 : γ ≠ 1 := fun h => by
    rw [h] at hlt
    simp at hlt
  refine ⟨QuotientManifold (Subgroup.zpowers γ), inferInstance,
    manifoldStructure hfree finite_zpowers_dilation, dist p (γ p), dist_nonneg.trans_lt hlt,
    ⟨mk _ p, (mk_mem_thickPart_iff hfree finite_zpowers_dilation).2 fun g hg hg1 => ?_⟩,
    fun h => ?_⟩
  · by_contra hcon
    refine hg1 (HalfSpaceModel.eq_one_of_mem_zpowers_of_dist_lt hγ hg (x := p) ?_)
    rw [dist_comm _ p, dist_comm _ p]
    exact not_le.1 hcon
  · have hq : mk _ q ∈ (manifoldStructure hfree finite_zpowers_dilation).thickPart
        (dist p (γ p)) := h ▸ mem_univ _
    exact not_le.2 hlt
      ((mk_mem_thickPart_iff hfree finite_zpowers_dilation).1 hq γ
        (Subgroup.mem_zpowers γ) hγ1)

end Hyperbolic.QuotientManifold

end
