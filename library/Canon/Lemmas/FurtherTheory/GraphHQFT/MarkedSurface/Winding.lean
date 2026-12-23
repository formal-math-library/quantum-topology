/-
The angle about a marked point along the loops around it.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.AngleLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Meridians

/-!
# The angle about a marked point

The element `μ_γ` of a path that arrives in a marked point winds once around this point.

## Main results

* `FurtherTheory.GraphHQFT.MarkedSurface.Arrival.exists_rises`: the angle changes by a full turn
  along `μ_γ`.
-/

open Set Filter Topology
open scoped Manifold Real

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {p : M.Point}
  {a : M.marks} {r : ℝ}

theorem chartAngle_turn (hr : IsSmall a r) {m : M.M} (hm : m ∈ punctured a r) (θ : ℝ) :
    chartAngle (a : M.M) (turn (a : M.M) m θ) = θ + chartAngle (a : M.M) m := by
  let w := extChartAt (𝓡 2) (a : M.M) m - extChartAt (𝓡 2) (a : M.M) a
  have hw : toComplex w ≠ 0 := norm_ne_zero_iff.1 ((norm_toComplex w).trans_ne hm.2.1.ne')
  have ht := (hr.2 (extChartAt (𝓡 2) (a : M.M) a + rot θ w) (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (norm_rot θ w).trans_lt hm.2.2)).1
  rw [chartAngle, turn_eq, (extChartAt (𝓡 2) (a : M.M)).right_inv ht, add_sub_cancel_left,
    toComplex_rot, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hw, Complex.arg_exp_mul_I,
    Real.Angle.coe_toIocMod]
  rfl

/-- **The loop `μ_γ` winds once around the marked point.**  An angle that near this point is the one
of the chart, up to a constant, changes by a full turn along `μ_γ`. -/
theorem Arrival.exists_rises (γ : M.Arrival p a) (α : C(↥M.marksᶜ, Real.Angle)) {ψ : Real.Angle}
    (hα : ∀ᶠ m in 𝓝 (a : M.M), ∀ h : m ∈ M.marksᶜ, α ⟨m, h⟩ = chartAngle (a : M.M) m + ψ) :
    ∃ (β : Path p.1 p.1) (s : ℝ), γ.IsMeridian (.mk β) ∧ Rises α β s
      (s + ((if M.sign a then -1 else 1) * (M.orientation.sign a : ℤ) : ℤ) * (2 * π)) := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  let c := extChartAt (𝓡 2) (a : M.M)
  let N : ℤ := (if M.sign a then -1 else 1) * (M.orientation.sign a : ℤ)
  obtain ⟨r₀, hr₀⟩ := exists_isSmall a
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds (I := 𝓡 2) hα)
  let r := min r₀ r₁
  have hr : IsSmall a r := ⟨lt_min hr₀.1 hr₁, fun y hy =>
    hr₀.2 y (Metric.ball_subset_ball (min_le_left _ _) hy)⟩
  have hp {m : M.M} (hm : m ∈ punctured a r) :
      α ⟨m, punctured_subset hr hm⟩ = chartAngle (a : M.M) m + ψ := by
    have h : c.symm (c m) ∈ {m | ∀ h : m ∈ M.marksᶜ, α ⟨m, h⟩ = chartAngle (a : M.M) m + ψ} :=
      h₁ (mem_ball_iff_norm.2 (hm.2.2.trans_le (min_le_right _ _)))
    rw [c.left_inv hm.1] at h
    exact h _
  obtain ⟨t, ht⟩ := (γ.eventually_isLate hr).exists
  have hb : ((⟨γ.1 t, γ.2.1 t ht.1⟩ : ↥M.marksᶜ) : M.M) ∈ punctured a r := ht.2 t le_rfl ht.1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (θ : Real.Angle) = chartAngle (a : M.M) (γ.1 t) + ψ :=
    ⟨_, Real.Angle.coe_toReal _⟩
  obtain ⟨b, h⟩ := GraphHQFT.exists_rises (α := α) (a := θ) (γ.cut t ht.1).symm
    (hθ.trans (hp hb).symm)
  have hs : Rises α (spin hr hb) θ (θ + N * (2 * π)) := by
    refine ⟨⟨⟨fun s => θ + N * (2 * π * s), by fun_prop⟩, by simp, by simp⟩, fun s => ?_⟩
    refine Eq.trans ?_ (hp (turn_mem hr hb _)).symm
    rw [chartAngle_turn hr hb, add_assoc, ← hθ, ← Real.Angle.coe_add]
    refine congrArg (fun r : ℝ => (r : Real.Angle)) (?_ : θ + N * (2 * π * s) = _)
    simp only [N, spinSign]
    push_cast
    ring
  have h' : Rises α (γ.cut t ht.1) b θ := (Path.symm_symm (γ.cut t ht.1)) ▸ h.symm
  exact ⟨_, b, γ.isMeridian_around hr ht, (h'.trans hs).trans (h.add N)⟩

end MarkedSurface

end FurtherTheory.GraphHQFT
