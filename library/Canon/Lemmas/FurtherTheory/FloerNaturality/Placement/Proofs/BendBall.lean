/-
The ball of a bend, in coordinates in which the old surface is horizontal.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends

/-!
# The ball of a bend

In the chart of a bend of `U` to `V` the surface of `U` is the graph of a function of the last two
coordinates.  Sheared and scaled, the chart has a unit ball that meets the surface of `U` in a flat
disc and contains all that the bend changes.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.bendShear`: the shear.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_flatBall`: the chart.
-/

noncomputable section

open Set Metric Function Canon Canon.BirthModel FloerAnalysis.MOV
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality.Placement

/-- The cubic root is bounded by `r` where the cubic of the model is. -/
theorem abs_cubicRoot_le {t r : ℝ} (h : |t| ≤ r ^ 3 / 3 + r) : |cubicRoot t| ≤ r := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  refine abs_le.2 ⟨?_, ?_⟩
  · refine strictMono_cubic.le_iff_le.1 ?_
    simp only [cubicRoot_spec]
    linarith [neg_pow r 3]
  · refine strictMono_cubic.le_iff_le.1 ?_
    simpa only [cubicRoot_spec] using h₂

/-- The coordinates `(v, w, u - u₀)` of the model of a bend, `u₀` being the value of `u` on the
surface without a birth. -/
def bendShear : Space ≃ₜ Space where
  toFun p := !₂[p 1, p 2, p 0 - cubicRoot (p 2 ^ 2 - p 1 ^ 2)]
  invFun y := !₂[y 2 + cubicRoot (y 1 ^ 2 - y 0 ^ 2), y 0, y 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    have := contDiff_cubicRoot.continuous
    fun_prop
  continuous_invFun := by
    have := contDiff_cubicRoot.continuous
    fun_prop

/-- The shear is smooth. -/
theorem contDiff_bendShear : ContDiff ℝ ∞ bendShear := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_cubicRoot
  fin_cases i <;> simp [bendShear] <;> fun_prop

/-- The inverse of the shear is smooth. -/
theorem contDiff_bendShear_symm : ContDiff ℝ ∞ bendShear.symm := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_cubicRoot
  fin_cases i <;> simp [bendShear] <;> fun_prop

/-- In the sheared coordinates the side without a birth is the lower half space, and its frontier is
the plane. -/
theorem flat_iff_bendShear (p : Space) :
    (flat 1 (-1) p < 0 ↔ bendShear p 2 < 0) ∧ (flat 1 (-1) p = 0 ↔ bendShear p 2 = 0) := by
  have h : bendShear p 2 = p 0 - cubicRoot (p 2 ^ 2 - p 1 ^ 2) := rfl
  have h₁ := strictMono_cubic.lt_iff_lt (a := p 0) (b := cubicRoot (p 2 ^ 2 - p 1 ^ 2))
  have h₂ := strictMono_cubic.injective.eq_iff (a := p 0) (b := cubicRoot (p 2 ^ 2 - p 1 ^ 2))
  simp only [cubicRoot_spec] at h₁ h₂
  rw [h, sub_neg, sub_eq_zero, ← h₁, ← h₂, flat]
  constructor <;> constructor <;> intro h <;> linarith

/-- The shear moves no point of norm at most `46` out of the ball of radius `80`. -/
theorem norm_bendShear_le {p : Space} (hp : ‖p‖ ≤ 46) : ‖bendShear p‖ ≤ 80 := by
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hs : ‖bendShear p‖ ^ 2 =
      p 1 ^ 2 + p 2 ^ 2 + (p 0 - cubicRoot (p 2 ^ 2 - p 1 ^ 2)) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, bendShear]
  have hp2 : ‖p‖ ^ 2 ≤ 2116 := by nlinarith [norm_nonneg p]
  have hr : |cubicRoot (p 2 ^ 2 - p 1 ^ 2)| ≤ 19 := by
    refine abs_cubicRoot_le (abs_le.2 ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hr
  have h0 : |p 0| ≤ 46 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
    (by norm_num)
  obtain ⟨h₃, h₄⟩ := abs_le.1 h0
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  nlinarith [sq_nonneg (p 0 + cubicRoot (p 2 ^ 2 - p 1 ^ 2))]

/-- The inverse of the shear carries the ball of radius `90` into that of radius `128`. -/
theorem norm_bendShear_symm_le {y : Space} (hy : ‖y‖ ≤ 90) : ‖bendShear.symm y‖ ≤ 128 := by
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hs : ‖bendShear.symm y‖ ^ 2 =
      (y 2 + cubicRoot (y 1 ^ 2 - y 0 ^ 2)) ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, bendShear]
  have hp2 : ‖y‖ ^ 2 ≤ 8100 := by nlinarith [norm_nonneg y]
  have hr : |cubicRoot (y 1 ^ 2 - y 0 ^ 2)| ≤ 29 := by
    refine abs_cubicRoot_le (abs_le.2 ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hr
  have h0 : |y 2| ≤ 90 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0)])
    (by norm_num)
  obtain ⟨h₃, h₄⟩ := abs_le.1 h0
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  nlinarith [sq_nonneg (y 2 - cubicRoot (y 1 ^ 2 - y 0 ^ 2))]

variable {M : ClosedOrientedManifold 3} {K U V : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier Space}

/-- **The ball of a bend.**  There is a chart on the domain of that of a bend with the same centre
in which the old surface is horizontal.  Its unit ball lies in the ball of radius `128` of the bend,
contains the points of the old surface in the ball of radius `71`, and the two sides agree outside
it. -/
theorem exists_flatBall (h : IsBendChart K U V ψ) :
    ∃ c : OpenPartialHomeomorph M.carrier Space, c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧
      c.source = ψ.source ∧ closedBall 0 (9 / 8) ⊆ c.target ∧
      c.symm '' closedBall 0 (9 / 8) ⊆ ψ.symm '' closedBall 0 128 ∧ c.symm 0 = ψ.symm 0 ∧
      (∀ x ∈ c.source, x ∈ frontier U ↔ c x 2 = 0) ∧
      (∀ x ∈ c.source, x ∈ frontier U → ‖ψ x‖ < 71 → x ∈ c.symm '' closedBall 0 1) ∧
      ∀ x ∉ c.symm '' closedBall 0 1, x ∈ V ↔ x ∈ U := by
  obtain ⟨hψ, hball, hin, hout, -⟩ := h
  set Θ : Space ≃ₜ Space := bendShear.trans (Homeomorph.smulOfNeZero (1 / 80 : ℝ) (by norm_num))
  have hΘ : ∀ p, Θ p = (1 / 80 : ℝ) • bendShear p := fun p => rfl
  have hΘs : ∀ y, Θ.symm y = bendShear.symm ((1 / 80 : ℝ)⁻¹ • y) := fun y => rfl
  set c := ψ.transHomeomorph Θ
  have hc : ∀ x, c x = (1 / 80 : ℝ) • bendShear (ψ x) := fun x => rfl
  have hcs : ∀ y, c.symm y = ψ.symm (bendShear.symm ((1 / 80 : ℝ)⁻¹ • y)) := fun y => rfl
  have hsrc : c.source = ψ.source := rfl
  have hmem : ∀ x ∈ ψ.source, ‖bendShear (ψ x)‖ ≤ 80 → x ∈ c.symm '' closedBall 0 1 :=
    fun x hx hn => ⟨c x, mem_closedBall_zero_iff.2 (by
      rw [hc, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith), c.left_inv hx⟩
  have hfr : ∀ x ∈ ψ.source, x ∈ frontier U ↔ c x 2 = 0 := fun x hx => by
    rw [Bridge.Stable.mem_frontier_iff_flat hψ (fun y hy => (hin y hy).1) hx,
      (flat_iff_bendShear _).2, hc, PiLp.smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  have h128 : ∀ y ∈ closedBall (0 : Space) (9 / 8), Θ.symm y ∈ closedBall 0 128 := fun y hy => by
    rw [hΘs]
    refine mem_closedBall_zero_iff.2 (norm_bendShear_symm_le ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hy]
  refine ⟨c, transHomeomorph_mem_maximalAtlas_of_contDiff hψ Θ
    (contDiff_bendShear.const_smul (1 / 80 : ℝ))
    (contDiff_bendShear_symm.comp (contDiff_const_smul ((1 / 80 : ℝ)⁻¹))), hsrc,
    fun y hy => hball (h128 y hy), ?_, ?_, hfr, fun x hx hxU hn => hmem x hx ?_, fun x hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, h128 y hy, rfl⟩
  · rw [hcs, smul_zero]
    congr 1
    ext i
    have h0 : cubicRoot 0 = 0 := by simpa using cubicRoot_eq 0
    fin_cases i <;> simp [bendShear, h0]
  · have h2' : bendShear (ψ x) 2 = 0 := by
      have h2 := (hfr x hx).1 hxU
      rw [hc, PiLp.smul_apply, smul_eq_mul] at h2
      linarith
    have hs : ‖bendShear (ψ x)‖ ^ 2 = ψ x 1 ^ 2 + ψ x 2 ^ 2 + bendShear (ψ x) 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, bendShear]
    have hn' : ‖ψ x‖ ^ 2 = ψ x 0 ^ 2 + ψ x 1 ^ 2 + ψ x 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rw [h2'] at hs
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    nlinarith [norm_nonneg (ψ x), sq_nonneg (ψ x 0)]
  · refine Bridge.Stable.mem_iff_of_notMem_core hin hout fun hxs => ?_
    by_contra! hlt
    exact hx (hmem x hxs (norm_bendShear_le hlt.le))

end FurtherTheory.FloerNaturality.Placement

end
