/-
The shell in which a framing spirals about a base point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Frame

/-!
# The shell of the spiral

The spiral at a base point changes a framing in a compact shell about the base point only.

## Main results

* `FurtherProofs.KuperbergFramed.spiralFrame`: the changed framing.
* `FurtherProofs.KuperbergFramed.spiralShell`: the shell.
* `FurtherProofs.KuperbergFramed.eventually_image_closedBall_subset`: small spirals are near the
  base point.
* `FurtherProofs.KuperbergFramed.inner_rotor_screw_le`: the turned first vector stays away from
  the directions near the normal.
-/

open Set Filter Module Topology Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Turns about an axis are unit quaternions. -/
theorem normSq_axisTurn {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    Quaternion.normSq (axisTurn a u) = 1 := by
  have h1 := norm_sq_three u
  rw [hu] at h1
  simp [Quaternion.normSq_def', axisTurn]
  linear_combination -Real.sin a ^ 2 * h1 + Real.cos_sq_add_sin_sq a

/-- The first coordinate vector after the turn. -/
theorem rotor_screw_single (a : ℝ) (u : VecThree) : rotor (screw a u) (EuclideanSpace.single 0 1) =
    rotor (axisTurn a u) (EuclideanSpace.single 0 1) := by
  rw [screw_eq, rotor_mul_apply, rotor_axisTurn_self (by simp)]

/-- A turn about an axis does not change the part of the first coordinate vector along the axis. -/
theorem inner_rotor_screw_self {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    inner ℝ u (rotor (screw a u) (EuclideanSpace.single 0 1)) = u 0 := by
  rw [rotor_screw_single, real_inner_comm, inner_rotor_left (normSq_axisTurn hu a), star_axisTurn,
    rotor_axisTurn_self hu, EuclideanSpace.inner_single_left]
  simp

/-- A turn about an axis near the first coordinate vector does not move this vector far. -/
theorem norm_rotor_screw_sub_le {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    ‖rotor (screw a u) (EuclideanSpace.single 0 1) - EuclideanSpace.single 0 1‖ ≤
      2 * ‖u - EuclideanSpace.single 0 1‖ := by
  have h1 : ‖rotor (axisTurn a u) (EuclideanSpace.single 0 1) - u‖ =
      ‖u - EuclideanSpace.single 0 1‖ := by
    rw [norm_sub_rev u, ← norm_rotor (normSq_axisTurn hu a) (EuclideanSpace.single 0 1 - u),
      map_sub, rotor_axisTurn_self hu]
  rw [rotor_screw_single, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans (by rw [h1])

/-- **The turned first vector stays away from the directions near the normal**, if the axis makes a
smaller angle with the normal than with the first vector. -/
theorem inner_rotor_screw_le {u V n : VecThree} {c : ℝ} (a : ℝ) (hu : ‖u‖ = 1) (hV : ‖V‖ = 1)
    (hc : 0 ≤ c) (hgap : u 0 + c ≤ inner ℝ u n) (hVn : ‖V - n‖ ≤ c / 2) :
    inner ℝ V (rotor (screw a u) (EuclideanSpace.single 0 1)) ≤ 1 - c ^ 2 / 8 := by
  set T := rotor (screw a u) (EuclideanSpace.single 0 1) with hT
  have hT1 : ‖T‖ = 1 := by
    rw [hT, norm_rotor (normSq_screw hu a)]
    simp
  have h1 : inner ℝ u T = u 0 := inner_rotor_screw_self hu a
  have h2 : |inner ℝ u (V - n)| ≤ ‖u‖ * ‖V - n‖ := abs_real_inner_le_norm _ _
  have h3 : inner ℝ u (V - T) ≤ ‖u‖ * ‖V - T‖ := real_inner_le_norm _ _
  have h4 : inner ℝ u (V - T) = inner ℝ u (V - n) + inner ℝ u n - inner ℝ u T := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have h5 : c / 2 ≤ ‖V - T‖ := by
    rw [hu, one_mul] at h2 h3
    linarith [(abs_le.1 h2).1]
  have h6 : ‖V - T‖ ^ 2 = 2 - 2 * inner ℝ V T := by
    rw [norm_sub_sq_real, hV, hT1]
    ring
  nlinarith

/-- The points of the bowls on which the framing is changed. -/
def shellPoints (δ : ℝ) : Set VecThree := {x | ‖planeCoord x‖ ≤ 1 + δ ∧ x 2 ∈ Icc (-(3 / 4)) 0}

variable {M : Type} {χ : VecThree → M} {r δ : ℝ}

/-- These points form a compact set. -/
theorem isCompact_shellPoints (hδ : 0 ≤ δ) : IsCompact (shellPoints δ) := by
  have h1 : IsClosed {x : VecThree | ‖planeCoord x‖ ≤ 1 + δ} :=
    isClosed_le planeCoord.continuous.norm continuous_const
  have h2 : IsClosed {x : VecThree | x 2 ∈ Icc (-(3 / 4)) 0} :=
    isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine (isCompact_closedBall (0 : VecThree) (2 + δ + 1)).of_isClosed_subset (h1.inter h2)
    fun x hx => ?_
  by_contra h1
  rcases le_norm_or_le_abs (by linarith) h1 with h2 | h2
  · linarith [hx.1]
  · rw [abs_of_nonpos hx.2.2] at h2
    linarith [hx.2.1]

/-- **The shell of the spiral.** -/
def spiralShell (χ : VecThree → M) (r δ : ℝ) : Set M := (fun x => χ (bowl r x)) '' shellPoints δ

/-- The shell is in a ball about the base point. -/
theorem spiralShell_subset (hr : 0 < r) (hδ1 : δ ≤ 1) :
    spiralShell χ r δ ⊆ χ '' Metric.closedBall 0 (12 * r) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
  have h1 : Real.exp (-x 2) ≤ 3 := (Real.exp_le_exp.2 (by linarith [hx.2.1])).trans
    Real.exp_one_lt_three.le
  have h2 : x 0 ^ 2 + x 1 ^ 2 ≤ 4 := by
    rw [← norm_planeCoord_sq]
    nlinarith [norm_nonneg (planeCoord x), hx.1]
  have h3 : ‖(!₂[x 0, x 1, x 0 ^ 2 + x 1 ^ 2 - 1] : VecThree)‖ ≤ 4 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h4 := Real.exp_pos (-x 2)
  rw [bowl, norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul h1 h3 (norm_nonneg _) (by norm_num)]

variable [TopologicalSpace M]

/-- The shell is compact. -/
theorem isCompact_spiralShell (hχ : Continuous χ) (hδ : 0 ≤ δ) : IsCompact (spiralShell χ r δ) :=
  (isCompact_shellPoints hδ).image (hχ.comp (contDiff_bowl r).continuous)

/-- **Small shells are near the base point.** -/
theorem eventually_image_closedBall_subset (hχ : Continuous χ) {U : Set M} (hU : U ∈ 𝓝 (χ 0)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, χ '' Metric.closedBall 0 (12 * r) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hχ.continuousAt.preimage_mem_nhds hU)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 12 by positivity)] with r hr
  rintro _ ⟨y, hy, rfl⟩
  exact hball (Metric.closedBall_subset_ball (by linarith [hr.2]) hy)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : M → ℝ} {N : VecThree → VecThree} {σ : ℤ} {p : M}

/-- The turn is trivial off the shell. -/
theorem screw_spiral_eq_one_of_notMem_shellPoints (hN : IsNormalField N r) (hδ : 0 < δ)
    {x : VecThree} (hx : x ∉ shellPoints δ) :
    screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x) = 1 := by
  by_cases h1 : 1 + δ ≤ ‖planeCoord x‖
  · exact screw_spiral_eq_one hN hδ (.inl h1)
  refine screw_of_sin_eq_zero ?_ _
  by_cases h2 : 0 ≤ x 2
  · rw [spiralAngle_of_ge h2, Real.sin_int_mul_pi]
  have h3 : x 2 < -(3 / 4) := by
    by_contra! h3
    exact hx ⟨(not_le.1 h1).le, h3, (not_le.1 h2).le⟩
  have h4 : 2 ≤ Real.exp (-x 2) := by
    have h5 := Real.quadratic_le_exp_of_nonneg (x := -x 2) (by linarith)
    nlinarith
  rw [spiralAngle, max_eq_left (min_le_of_right_le (by linarith)), mul_zero, mul_zero,
    Real.sin_zero]

/-- **The framing changes in the shell only.** -/
theorem spiralQuat_eq_one (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ)
    (hp : p ∉ spiralShell χ r δ) : spiralQuat χ N r δ σ p = 1 := by
  by_cases h1 : ∃ x, χ (bowl r x) = p
  · obtain ⟨x, rfl⟩ := h1
    rw [spiralQuat_apply hχ hN.pos]
    exact screw_spiral_eq_one_of_notMem_shellPoints hN hδ fun hx => hp ⟨x, hx, rfl⟩
  · exact Function.extend_apply' _ _ _ h1

/-- Nothing changes near the points off the shell. -/
theorem eventually_spiralQuat_eq_one [T2Space M] (hχ : IsSurfaceChart o h χ)
    (hN : IsNormalField N r) (hδ : 0 < δ) (hp : p ∉ spiralShell χ r δ) :
    ∀ᶠ x in 𝓝 p, spiralQuat χ N r δ σ x = 1 :=
  ((isCompact_spiralShell hχ.1.continuous hδ.le).isClosed.isOpen_compl.eventually_mem hp).mono
    fun _ hx => spiralQuat_eq_one hχ hN hδ hx

/-- The base point is not in the shell. -/
theorem apply_zero_notMem_spiralShell (hχ : IsSurfaceChart o h χ) (hr : 0 < r) :
    χ 0 ∉ spiralShell χ r δ := by
  rintro ⟨x, -, hx⟩
  exact bowl_ne_zero hr x (hχ.2.1 hx)

/-- **The framing with a spiral** at the base point `χ 0`. -/
def spiralFrame (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ) (χ : VecThree → M)
    (r δ : ℝ) (σ : ℤ) : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  frameMul F fun p => rotor (spiralQuat χ (fun y => unitNormal F h (χ y)) r δ σ p)

/-- The turns of the spiral preserve the orientation. -/
theorem det_rotor_spiralQuat_pos (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ)
    (p : M) : 0 < (rotor (spiralQuat χ N r δ σ p)).det := by
  rw [det_rotor, normSq_spiralQuat hχ hN hδ, one_pow]
  exact one_pos

section Frame

variable (hχ : IsSurfaceChart o h χ) (hN : IsNormalField (fun y => unitNormal F h (χ y)) r)
  (hδ : 0 < δ)

include hχ hN hδ

/-- The vectors of the framing with a spiral. -/
theorem spiralFrame_apply (p : M) (v : VecThree) : spiralFrame F h χ r δ σ p v =
    F p (rotor (spiralQuat χ (fun y => unitNormal F h (χ y)) r δ σ p) v) :=
  frameMul_apply F _ (bijective_of_det_pos (det_rotor_spiralQuat_pos hχ hN hδ p)) v

/-- Off the shell the framing does not change. -/
theorem spiralFrame_eq_self (hp : p ∉ spiralShell χ r δ) : spiralFrame F h χ r δ σ p = F p :=
  frameMul_eq_self (by rw [spiralQuat_eq_one hχ hN hδ hp, rotor_one])

/-- **The framing with a spiral is a framing.** -/
theorem isFraming_spiralFrame [T2Space M] (hF : IsFraming o F) (hδ1 : δ ≤ 1) :
    IsFraming o (spiralFrame F h χ r δ σ) :=
  isFraming_frameMul hF (continuous_rotor.comp (continuous_spiralQuat hχ hN hδ hδ1 σ))
    (det_rotor_spiralQuat_pos hχ hN hδ)

end Frame

end FurtherProofs.KuperbergFramed

end
