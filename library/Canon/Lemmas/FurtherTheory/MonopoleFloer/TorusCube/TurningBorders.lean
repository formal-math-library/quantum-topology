/-
The borders that orient the trajectories between the eigenspaces in the flow with sixteen critical
classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Borders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Datum
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Values

/-!
# Borders for the trajectories between the eigenspaces

## Main results

* `TorusCube.isPlaneBorder_turnPath`: the borders with two equations.
* `TorusCube.exists_isPlaneBorder_turnPath`, `TorusCube.exists_isCompleted_turnPath`: they exist.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1)
include ex ey hx hy

/-- **The spinors turn** in the plane of `x` and `y`. -/
theorem isMovingFrame_turnSpinor :
    IsMovingFrame (turnSpinor x y) (fun t => flowUnstable t • x - flowStable t • y)
      (fun t => flowStable t ^ 2 - flowUnstable t ^ 2)
      fun t => 2 * (flowUnstable t * flowStable t) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := inner_products ex ey
  have h6 := (real_inner_comm x y).trans h1
  have sS := contDiff_flowStable
  have sP := contDiff_flowUnstable
  refine ⟨⟨(sS.smul contDiff_const).add (sP.smul contDiff_const), (sP.smul contDiff_const).sub
    (sS.smul contDiff_const), contDiff_const.mul (sP.mul sS)⟩,
    fun t => ⟨norm_turnSpinor ex ey hx hy t, ?_⟩, fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩,
    fun t => ⟨?_, ?_⟩⟩
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h1, hx,
      hy, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    linarith [flowUnstable_sq_add t]
  · simp only [turnSpinor, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h1, h6, real_inner_self_eq_norm_sq, hx, hy]
    ring
  · simp only [turnSpinor, add_mul, smul_mul_assoc, inner_add_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm x (x * unitI),
      real_inner_comm y (x * unitI), real_inner_comm x (y * unitI), real_inner_comm y (y * unitI),
      h2, h3, h4, h5]
    ring
  · rw [(inner_turnSpinor ex ey hx hy 0 t).1, turnSpinor]
    match_scalars
    · linear_combination -flowStable t * flowUnstable_sq_add t
    · linear_combination flowUnstable t * flowUnstable_sq_add t
  · rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ex, ey,
      turnSpinor]
    match_scalars
    · linear_combination -flowUnstable t * flowUnstable_sq_add t
    · linear_combination -flowStable t * flowUnstable_sq_add t
  · refine (((hasDerivAt_flowStable t).smul_const x).add
      ((hasDerivAt_flowUnstable t).smul_const y)).congr_deriv ?_
    module
  · refine (((hasDerivAt_flowUnstable t).smul_const x).fun_sub
      ((hasDerivAt_flowStable t).smul_const y)).congr_deriv ?_
    rw [turnSpinor]
    module

omit ex ey hx hy in
/-- The coefficient of the normal equation between the eigenspaces. -/
theorem exists_hasRatesAt_turn (ν m : Fin 3 → ℝ) (β : ℝ) : ∃ h, HasRatesAt
    (fun t => flowStable t ^ 2 - flowUnstable t ^ 2 + ν ⬝ᵥ m + β) h (1 + ν ⬝ᵥ m + β)
      (-1 + ν ⬝ᵥ m + β) := by
  obtain ⟨H, hH⟩ : ∃ H, HasRatesAt _ H _ _ := ⟨_, hasRatesAt_crossForm (ν ⬝ᵥ m + β) (-1 / 2)⟩
  refine ⟨H, ?_⟩
  convert hH using 1
  · exact funext fun t => by
      rw [crossForm]
      ring
  · ring
  · ring

variable {ν m : Fin 3 → ℝ} {β : ℝ} (hm : ∀ k, m k ^ 2 = 1)
include hm

/-- **The border with two equations**, for the value of the spinor at the origin, orients the
solutions as the section does. -/
theorem isPlaneBorder_turnPath {N : ℕ} {χ : Fin N → ℝ → ℝ} (hχ : ∀ j, IsSlow (χ j))
    (h : IsSolved (fun t => flowStable t ^ 2 - flowUnstable t ^ 2 + ν ⬝ᵥ m + β) χ False) :
    IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (valueSection (x - y))
      (turnPath m x y)
      (cubeBorder χ (turnSpinor x y) ![(0, (x - y) * unitI), (0, x - y)]) := by
  have F := isMovingFrame_turnSpinor ex ey hx hy
  have h1 (k : Fin 3) : IsSolved (fun _ => 4 * m k) ![] False := by
    have h1 := (hasRatesAt_crossForm (4 * m k) 0).isSolved (E := False) (by nlinarith [hm k]) id
    simpa using h1
  have h2 : IsSolved (fun t => -2 * (flowStable t ^ 2 - flowUnstable t ^ 2)) ![] True := by
    have h1 := (hasRatesAt_crossForm 0 1).isSolved_initial (E := True) (by norm_num) (by norm_num)
      trivial
    convert h1 using 1
    exact funext fun t => by
      rw [crossForm]
      ring
  have hPS : flowUnstable 0 = flowStable 0 := by simp [flowUnstable, flowStable]
  have hP := (flowUnstable_pos 0).ne'
  have hn : flowUnstable 0 • x - flowStable 0 • y = flowUnstable 0 • (x - y) := by
    rw [← hPS, smul_sub]
  have hI : ‖unitI‖ = 1 := norm_imQ_single 0
  have h3 : ‖x - y‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, (inner_products ex ey).1, hx, hy]
    norm_num
  have hw (r : Fin 2 → ℝ) : ∃ b : (Fin 3 → ℝ) × ℍ[ℝ], ∀ a : (Fin 3 → ℝ) × ℍ[ℝ],
      ((∀ k : Fin 3, False → a.1 k = b.1 k) ∧ (True →
        ⟪flowUnstable 0 • x - flowStable 0 • y, a.2⟫ =
            ⟪flowUnstable 0 • x - flowStable 0 • y, b.2⟫ ∧
          ⟪(flowUnstable 0 • x - flowStable 0 • y) * unitI, a.2⟫ =
            ⟪(flowUnstable 0 • x - flowStable 0 • y) * unitI, b.2⟫) ∧
        (False → ⟪turnSpinor x y 0, a.2⟫ = ⟪turnSpinor x y 0, b.2⟫)) ↔
      ∀ i, (![((0 : Fin 3 → ℝ), (x - y) * unitI), (0, x - y)] i).1 ⬝ᵥ a.1 +
        ⟪(![((0 : Fin 3 → ℝ), (x - y) * unitI), (0, x - y)] i).2, a.2⟫ = r i := by
    refine ⟨(0, (r 0 / 2) • ((x - y) * unitI) + (r 1 / 2) • (x - y)), fun a => ?_⟩
    have h4 := inner_self_mul_unitI (x - y)
    have h5 := (real_inner_comm (x - y) ((x - y) * unitI)).trans h4
    simp only [hn, smul_mul_assoc, real_inner_smul_left, mul_right_inj' hP]
    simp [Fin.forall_fin_two, inner_add_right, real_inner_smul_right, h3, h4, h5, hI, and_comm]
  have hD (r : Fin 2 → ℝ) : ∃ w ∈ weightedPaths (FlatTorus 3),
      pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (turnPath m x y)
        (fun _ => 0) w = 0 ∧
      ∀ i, (![((0 : Fin 3 → ℝ), (x - y) * unitI), (0, x - y)] i).1 ⬝ᵥ (w 0).2.1 0 +
        ⟪(![((0 : Fin 3 → ℝ), (x - y) * unitI), (0, x - y)] i).2, (w 0).2.2 0⟫ = r i := by
    obtain ⟨b, hb⟩ := hw r
    obtain ⟨z, hz, ez, i1, i2, -⟩ := F.exists_solution h1 h2 h (y := (0, b)) False.elim
    refine ⟨constantPath z, constantPath_mem hz, (cubeOperator_constantPath
      (fun t => (F.norm_eq_one t).1) hz.contDiff).trans ?_, (hb (z 0).2).1 ⟨i1, i2, False.elim⟩⟩
    rw [funext ez]
    exact map_zero _
  refine ⟨F.isFraming (isConverging_turnTime x y) h1 h2 h hχ hw, rfl, ?_⟩
  obtain ⟨w₀, hw₀, e₀, i₀⟩ := hD ![1, 0]
  obtain ⟨w₁, hw₁, e₁, i₁⟩ := hD ![0, 1]
  refine ⟨![w₀, w₁], fun j => ?_, ?_, ?_⟩
  · fin_cases j
    exacts [⟨hw₀, e₀⟩, ⟨hw₁, e₁⟩]
  · rw [Matrix.det_fin_two]
    refine (congrArg₂ (· - ·) (congrArg₂ (· * ·) (i₀ 0) (i₁ 1))
      (congrArg₂ (· * ·) (i₁ 0) (i₀ 1))).symm ▸ ?_
    norm_num
  · rw [sectionDeriv_valueSection, sectionDeriv_valueSection]
    have h4 (w : ExtendedPath (FlatTorus 3)) : pairing (x - y)
        ((toTangent (torusFrame (d := 3)) (turnPath m x y 0) (w 0).2).2.2 0) =
          ⟨⟪x - y, (w 0).2.2 0⟫, -⟪(x - y) * unitI, (w 0).2.2 0⟫⟩ := by
      obtain ⟨hX, hY⟩ := pairing_sub ex ey hx hy
      have h5 : pairing (x - y) (turnSpinor x y 0) = 0 := by
        simp [turnSpinor, hX, hY, hPS]
      refine (map_sub (pairing (x - y)) _ _).trans ?_
      rw [map_smul]
      refine (congrArg (_ - _ • ·) h5).trans ?_
      rw [smul_zero, sub_zero, pairing_apply, real_inner_comm, real_inner_comm ((x - y) * unitI)]
    have j0 := i₀ 0
    have j1 := i₀ 1
    have k0 := i₁ 0
    have k1 := i₁ 1
    simp at j0 j1 k0 k1
    refine (congrArg₂ (fun a b => ((starRingEnd ℂ) a * b).im) (h4 w₀) (h4 w₁)).symm ▸ ?_
    simp [j0, j1, k0, k1]

/-- **Borders for the trajectories** between the eigenspaces that join two stable or two unstable
classes. -/
theorem exists_isPlaneBorder_turnPath (h : 0 < (1 + ν ⬝ᵥ m + β) * (-1 + ν ⬝ᵥ m + β)) :
    ∃ b, IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (valueSection (x - y)) (turnPath m x y) b ∧ b.m = 0 := by
  obtain ⟨_, hr⟩ := exists_hasRatesAt_turn ν m β
  exact ⟨_, isPlaneBorder_turnPath ex ey hx hy hm (fun j => j.elim0) (hr.isSolved h id), rfl⟩

/-- **Borders for the trajectories** between the eigenspaces from a stable to an unstable class. -/
theorem exists_isCompleted_turnPath (h0 : 0 < 1 + ν ⬝ᵥ m + β) (h1 : -1 + ν ⬝ᵥ m + β < 0) :
    ∃ b, IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (valueSection (x - y)) (turnPath m x y) b ∧ b.m = 1 ∧
        ∀ j, IsObstructingVector (turnPath m x y) (b.ψ j) := by
  obtain ⟨_, hr⟩ := exists_hasRatesAt_turn ν m β
  obtain ⟨χ, hχ, hc, h2, h3⟩ := exists_cutoff
  have hs := isSlow_of_hasCompactSupport hχ hc
  exact ⟨_, isPlaneBorder_turnPath ex ey hx hy hm (χ := ![χ]) (fun j => by simpa using hs)
    (hr.isSolved_unknown h0 h1 id hs h2 h3), isCompleted_cubeBorder hχ hc h2 h3 _ _ _⟩

end FurtherTheory.TorusCube
