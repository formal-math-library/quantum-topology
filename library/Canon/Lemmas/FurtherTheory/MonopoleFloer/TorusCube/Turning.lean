/-
The two-dimensional reducible moduli spaces of the flow with sixteen critical classes on the flat
three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossPath

/-!
# Trajectories between the eigenspaces

Over a one-form at rest the spinor moves from one eigenspace to the other.

## Main definition

* `TorusCube.turnPath`: such a path.

## Main results

* `TorusCube.radius_eq_zero_of_isTrajectory`, `TorusCube.hasDimension_iff`: for some parameters all
  trajectories are reducible, and so are their variations.
* `TorusCube.isTrajectory_turnPath`, `TorusCube.hasReducibleDimension_turnPath`: the path is a
  trajectory, and the reducible moduli space has dimension two.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- The path of spinors from `x` to `y`. -/
def turnSpinor (x y : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] := flowStable t • x + flowUnstable t • y

/-- The variations of the path of spinors from `x` to `y`: `c 0` and `c 1` turn `x` and `y`, and
`c 2` moves the time. -/
def turnVariation (x y : ℍ[ℝ]) (c : Fin 3 → ℝ) (t : ℝ) : ℍ[ℝ] :=
  (c 0 * flowStable t) • (x * unitI) + (c 1 * flowUnstable t) • (y * unitI) +
    (c 2 * (flowUnstable t * flowStable t)) • (flowUnstable t • x - flowStable t • y)

/-- **A decaying rate keeps solutions from vanishing at both ends.** -/
theorem eq_zero_of_antitone {c ρ : ℝ → ℝ} (hc : Antitone c)
    (hρ : ∀ t, HasDerivAt ρ (-(c t * ρ t)) t) (h0 : Tendsto ρ atBot (𝓝 0))
    (h1 : Tendsto ρ atTop (𝓝 0)) (t : ℝ) : ρ t = 0 := by
  have hd (s : ℝ) : HasDerivAt (fun s => ρ s ^ 2) (-(2 * c s * ρ s ^ 2)) s :=
    ((hρ s).fun_pow 2).congr_deriv (by norm_num; ring)
  have hcont : Continuous fun s => ρ s ^ 2 := continuous_iff_continuousAt.2 fun s =>
    (hd s).continuousAt
  refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
  rcases le_total 0 (c t) with h | h
  · have ha : AntitoneOn (fun s => ρ s ^ 2) (Iic t) := antitoneOn_of_deriv_nonpos (convex_Iic t)
      hcont.continuousOn (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Iic] at hs
        rw [(hd s).deriv]
        have := mul_nonneg (h.trans (hc hs.le)) (sq_nonneg (ρ s))
        linarith
    exact ge_of_tendsto (by simpa using h0.pow 2)
      ((eventually_le_atBot t).mono fun s hs => ha hs self_mem_Iic hs)
  · have ha : MonotoneOn (fun s => ρ s ^ 2) (Ici t) := monotoneOn_of_deriv_nonneg (convex_Ici t)
      hcont.continuousOn (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s).deriv]
        have := mul_nonneg (neg_nonneg.2 ((hc hs.le).trans h)) (sq_nonneg (ρ s))
        linarith
    exact ge_of_tendsto (by simpa using h1.pow 2)
      ((eventually_ge_atTop t).mono fun s hs => ha self_mem_Ici hs hs)

/-- **The rate decays along trajectories** if it does not grow with the form. -/
theorem antitone_rate_add {ν : Fin 3 → ℝ} {β : ℝ} (hν : ν ≤ 0) {m : ℝ → Fin 3 → ℝ} {r : ℝ → ℝ}
    {p : ℝ → ℍ[ℝ]} (hF : IsCubePath ν β m r p) {m₀ m₁ : Fin 3 → ℝ} (h0 : Tendsto m atBot (𝓝 m₀))
    (h1 : Tendsto m atTop (𝓝 m₁)) :
    Antitone fun t => ⟪p t, unitI * p t * unitI⟫ + ν ⬝ᵥ m t + β := by
  have hm (k : Fin 3) : Monotone fun t => m t k := by
    rcases eq_const_or_eq_crossForm (fun t => hF.hasDerivAt_form t k) (tendsto_pi_nhds.1 h0 k)
      (tendsto_pi_nhds.1 h1 k) with ⟨-, h1⟩ | ⟨-, -, τ, h1⟩
    · exact fun s t _ => (h1 s).trans_le (h1 t).ge
    · intro s t hst
      simp only [h1]
      exact monotone_crossForm (add_le_add_left hst τ)
  have hd : Antitone fun t => ν ⬝ᵥ m t := fun s t hst =>
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonpos_left (hm k hst) (hν k)
  exact ((antitone_rate hF.norm_eq_one hF.hasDerivAt_spinor).add hd).add_const β

section Reducible

variable {ν : Fin 3 → ℝ} {β : ℝ} (hν : ν ≤ 0) (h0 : HasRates ν β)
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
  {γ : ℝ → BlownUp (FlatTorus 3)}
  (h : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
include hν h0 h

/-- **All trajectories are reducible** if the rate does not grow with the form. -/
theorem radius_eq_zero_of_isTrajectory (t : ℝ) : (γ t).radius = 0 := by
  obtain ⟨m, r, p, hF, ⟨_, _, -, hm0, hr0, -⟩, ⟨_, _, -, hm1, hr1, -⟩, rfl⟩ :=
    exists_isCubePath_of_isTrajectory h0 h
  exact eq_zero_of_antitone (antitone_rate_add hν hF hm0 hm1) hF.hasDerivAt_radius hr0 hr1 t

/-- **The moduli spaces have the dimension of their reducible parts** if the rate does not grow with
the form. -/
theorem hasDimension_iff {n : ℕ} :
    HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ n ↔
      HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ n := by
  have h1 {w : ℝ → Tangent (FlatTorus 3)} (hw : IsDecaying isLocalFrameOn_torus (torusFrame 0) γ w)
      (hw0 : linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ w = 0) :
      w ∈ boundaryVariations := by
    have hr := radius_eq_zero_of_isTrajectory hν h0 h
    obtain ⟨m, r, p, hF, ⟨_, _, -, hm0, -⟩, ⟨_, _, -, hm1, -⟩, rfl⟩ :=
      exists_isCubePath_of_isTrajectory h0 h
    obtain ⟨x, ρ, n, hv, rfl⟩ := exists_isCubeVariation hF hw hw0
    obtain ⟨_, f₀, -, -, -, -, hρ₀, -⟩ := exists_limits hF hw.2.1
    obtain ⟨_, f₁, -, -, -, -, hρ₁, -⟩ := exists_limits hF hw.2.2
    exact eq_zero_of_antitone (antitone_rate_add hν hF hm0 hm1)
      (fun t => (hv.hasDerivAt_radius t).congr_deriv (by
        rw [show r t = 0 from hr t, mul_zero, add_zero]
        rfl)) hρ₀ hρ₁
  refine exists_congr fun v => and_congr (forall_congr' fun i => ?_) (forall_congr' fun w => ?_)
  · exact ⟨fun hv => ⟨h1 hv.2.1 hv.2.2, hv.2⟩, fun hv => ⟨mem_univ _, hv.2⟩⟩
  · exact ⟨fun hw _ => hw (mem_univ _), fun hw _ hd h0 => hw (h1 hd h0) hd h0⟩

end Reducible

/-- The path of spinors from `x` to `y` over the constant form `m`. -/
def turnPath (m : Fin 3 → ℝ) (x y : ℍ[ℝ]) (t : ℝ) : BlownUp (FlatTorus 3) :=
  cubePoint m 0 (turnSpinor x y t)

section Basis

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y)
include ex ey

/-- The eigenspaces are orthogonal. -/
theorem inner_products : ⟪x, y⟫ = 0 ∧ ⟪x, x * unitI⟫ = 0 ∧ ⟪x, y * unitI⟫ = 0 ∧
    ⟪y, x * unitI⟫ = 0 ∧ ⟪y, y * unitI⟫ = 0 ∧ ⟪x * unitI, y * unitI⟫ = 0 := by
  have h1 (a b : ℍ[ℝ]) (ha : unitI * a * unitI = a) (hb : unitI * b * unitI = -b) : ⟪a, b⟫ = 0 := by
    have h2 := inner_unitI_mul_mul a b
    rw [ha, hb, inner_neg_right] at h2
    exact self_eq_neg.1 h2.symm
  have h2 (a : ℍ[ℝ]) : ⟪a, a * unitI⟫ = 0 := by
    have h4 := inner_mul_unitI a a
    rw [real_inner_comm a (a * unitI)] at h4
    exact self_eq_neg.1 h4
  have ex' : unitI * (x * unitI) * unitI = x * unitI := by rw [← mul_assoc, ex]
  have ey' : unitI * (y * unitI) * unitI = -(y * unitI) := by rw [← mul_assoc, ey, neg_mul]
  refine ⟨h1 _ _ ex ey, h2 x, h1 _ _ ex ey', ?_, h2 y, h1 _ _ ex' ey'⟩
  rw [real_inner_comm]
  exact h1 _ _ ex' ey

variable (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
include hx hy

/-- Every spinor is the sum of its parts in the two eigenspaces. -/
theorem eq_sum_inner (n : ℍ[ℝ]) : n = ⟪x, n⟫ • x + ⟪x * unitI, n⟫ • (x * unitI) +
    (⟪y, n⟫ • y + ⟪y * unitI, n⟫ • (y * unitI)) := by
  have ex' : unitI * (x * unitI) * unitI = x * unitI := by rw [← mul_assoc, ex]
  have ey' : unitI * (y * unitI) * unitI = -(y * unitI) := by rw [← mul_assoc, ey, neg_mul]
  have h1 := eq_smul_add_smul (s := 1) (n := (1 / 2 : ℝ) • (n + unitI * n * unitI)) hx
    (by rw [ex, one_smul]) (by
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, unitI_unitI_mul_mul]
      module)
  have h2 := eq_smul_add_smul (s := -1) (n := (1 / 2 : ℝ) • (n - unitI * n * unitI)) hy
    (by rw [ey, neg_one_smul]) (by
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, unitI_unitI_mul_mul]
      module)
  simp only [real_inner_smul_right, inner_add_right, inner_sub_right, inner_unitI_mul_mul, ex, ex',
    ey, ey', inner_neg_left] at h1 h2
  calc n = (1 / 2 : ℝ) • (n + unitI * n * unitI) + (1 / 2 : ℝ) • (n - unitI * n * unitI) := by
        module
    _ = _ := by
      rw [h1, h2]
      module

/-- The products of the path with its image under the conjugation. -/
theorem inner_turnSpinor (c : Fin 3 → ℝ) (t : ℝ) :
    unitI * turnSpinor x y t * unitI = flowStable t • x - flowUnstable t • y ∧
    ⟪turnSpinor x y t, unitI * turnSpinor x y t * unitI⟫ = flowStable t ^ 2 - flowUnstable t ^ 2 ∧
      ⟪turnSpinor x y t, turnVariation x y c t⟫ = 0 ∧
      ⟪turnVariation x y c t, unitI * turnSpinor x y t * unitI⟫ =
        c 2 * (flowUnstable t * flowStable t) * (2 * (flowUnstable t * flowStable t)) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := inner_products ex ey
  have h6 : unitI * turnSpinor x y t * unitI = flowStable t • x - flowUnstable t • y := by
    simp only [turnSpinor, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ex, ey]
    module
  have hx' := real_inner_self_eq_norm_sq x
  have hy' := real_inner_self_eq_norm_sq y
  rw [hx, one_pow] at hx'
  rw [hy, one_pow] at hy'
  have h7 := (real_inner_comm x y).trans h1
  have h8 := (real_inner_comm x (x * unitI)).trans h2
  have h9 := (real_inner_comm x (y * unitI)).trans h3
  have h10 := (real_inner_comm y (x * unitI)).trans h4
  have h11 := (real_inner_comm y (y * unitI)).trans h5
  rw [h6]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [turnSpinor, turnVariation, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hx', hy', h1, h2, h3, h4, h5, h7, h8, h9, h10, h11] <;> ring

/-- The path of spinors moves by the flow. -/
theorem hasDerivAt_turnSpinor (t : ℝ) : HasDerivAt (turnSpinor x y)
    (-(unitI * turnSpinor x y t * unitI -
      ⟪turnSpinor x y t, unitI * turnSpinor x y t * unitI⟫ • turnSpinor x y t)) t := by
  obtain ⟨h1, h2, -⟩ := inner_turnSpinor ex ey hx hy 0 t
  have h := flowUnstable_sq_add t
  refine (((hasDerivAt_flowStable t).smul_const x).add
    ((hasDerivAt_flowUnstable t).smul_const y)).congr_deriv ?_
  rw [h2, h1, turnSpinor]
  match_scalars
  · linear_combination -flowStable t * h
  · linear_combination flowUnstable t * h

/-- The variations solve the linearised equation. -/
theorem hasDerivAt_turnVariation (c : Fin 3 → ℝ) (t : ℝ) : HasDerivAt (turnVariation x y c)
    (-(unitI * turnVariation x y c t * unitI -
      ⟪turnSpinor x y t, unitI * turnSpinor x y t * unitI⟫ • turnVariation x y c t -
        (2 * ⟪turnVariation x y c t, unitI * turnSpinor x y t * unitI⟫) • turnSpinor x y t)) t := by
  obtain ⟨-, h2, -, h4⟩ := inner_turnSpinor ex ey hx hy c t
  have h := flowUnstable_sq_add t
  have ex' : unitI * (x * unitI) * unitI = x * unitI := by rw [← mul_assoc, ex]
  have ey' : unitI * (y * unitI) * unitI = -(y * unitI) := by rw [← mul_assoc, ey, neg_mul]
  have hS := hasDerivAt_flowStable t
  have hP := hasDerivAt_flowUnstable t
  refine ((((hS.const_mul (c 0)).smul_const (x * unitI)).add
    ((hP.const_mul (c 1)).smul_const (y * unitI))).add ((((hP.fun_mul hS).const_mul (c 2))).fun_smul
      ((hP.smul_const x).fun_sub (hS.smul_const y)))).congr_deriv ?_
  rw [h2, h4]
  simp only [turnVariation, turnSpinor, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, ex, ey, ex', ey']
  match_scalars
  · linear_combination -(c 0 * flowStable t) * h
  · linear_combination (c 1 * flowUnstable t) * h
  · linear_combination -(c 2 * flowUnstable t ^ 2 * flowStable t) * h
  · linear_combination -(c 2 * flowUnstable t * flowStable t ^ 2) * h

/-- **The solutions of the linearised equation** orthogonal to the path. -/
theorem exists_eq_turnVariation {n : ℝ → ℍ[ℝ]} (hn : ∀ t, ⟪turnSpinor x y t, n t⟫ = 0)
    (dn : ∀ t, HasDerivAt n (-(unitI * n t * unitI -
      ⟪turnSpinor x y t, unitI * turnSpinor x y t * unitI⟫ • n t -
        (2 * ⟪n t, unitI * turnSpinor x y t * unitI⟫) • turnSpinor x y t)) t) :
    ∃ c, n = turnVariation x y c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inner_products ex ey
  have ex' : unitI * (x * unitI) * unitI = x * unitI := by rw [← mul_assoc, ex]
  have ey' : unitI * (y * unitI) * unitI = -(y * unitI) := by rw [← mul_assoc, ey, neg_mul]
  have hS := hasDerivAt_flowStable
  have hP := hasDerivAt_flowUnstable
  have hS0 (t : ℝ) := (flowStable_pos t).ne'
  have hP0 (t : ℝ) := (flowUnstable_pos t).ne'
  have e0 (q : ℍ[ℝ]) (t : ℝ) : HasDerivAt (fun t => ⟪q, n t⟫) (-⟪unitI * q * unitI, n t⟫ +
      (flowStable t ^ 2 - flowUnstable t ^ 2) * ⟪q, n t⟫ +
        2 * (flowStable t * ⟪x, n t⟫ - flowUnstable t * ⟪y, n t⟫) *
          (flowStable t * ⟪q, x⟫ + flowUnstable t * ⟪q, y⟫)) t := by
    obtain ⟨e1, e2, -⟩ := inner_turnSpinor ex ey hx hy 0 t
    refine ((hasDerivAt_const t q).inner ℝ (dn t)).congr_deriv ?_
    rw [e2, e1, turnSpinor]
    simp only [inner_neg_right, inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_zero_left, inner_unitI_mul_mul, real_inner_comm _ (n t), inner_sub_left,
      real_inner_smul_left]
    ring
  have e1 (t : ℝ) : flowStable t * ⟪x, n t⟫ + flowUnstable t * ⟪y, n t⟫ = 0 := by
    have h := hn t
    rwa [turnSpinor, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
  -- the three coefficients
  have k0 := exists_eq_smul_of_hasDerivAt hS0 hS fun t => (e0 (x * unitI) t).congr_deriv (by
    rw [ex', real_inner_comm x, h2, real_inner_comm y, h4, smul_eq_mul]
    linear_combination ⟪x * unitI, n t⟫ * flowUnstable_sq_add t)
  have k1 := exists_eq_smul_of_hasDerivAt hP0 hP fun t => (e0 (y * unitI) t).congr_deriv (by
    rw [ey', real_inner_comm x, h3, real_inner_comm y, h5, smul_eq_mul, inner_neg_left]
    linear_combination -⟪y * unitI, n t⟫ * flowUnstable_sq_add t)
  have k2 := exists_eq_smul_of_hasDerivAt (h := fun t => flowUnstable t ^ 2 * flowStable t)
    (f' := fun t => 4 * flowStable t ^ 2 - 2 * flowUnstable t ^ 2)
    (fun t => mul_ne_zero (pow_ne_zero 2 (hP0 t)) (hS0 t))
    (fun t => (((hP t).fun_pow 2).fun_mul (hS t)).congr_deriv (by norm_num; ring))
    fun t => (e0 x t).congr_deriv (by
      rw [ex, h1, real_inner_self_eq_norm_sq, hx, smul_eq_mul]
      linear_combination ⟪x, n t⟫ * flowUnstable_sq_add t - 2 * flowStable t * e1 t)
  refine ⟨![(flowStable 0)⁻¹ * ⟪x * unitI, n 0⟫, (flowUnstable 0)⁻¹ * ⟪y * unitI, n 0⟫,
    (flowUnstable 0 ^ 2 * flowStable 0)⁻¹ * ⟪x, n 0⟫], funext fun t => ?_⟩
  have k3 : ⟪y, n t⟫ = -(flowStable t / flowUnstable t * ⟪x, n t⟫) := by
    field_simp [hP0 t]
    linarith [e1 t]
  rw [eq_sum_inner ex ey hx hy (n t), k0 t, k1 t, k3, k2 t]
  simp only [turnVariation, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  match_scalars
  · ring
  · ring
  · field_simp [hP0 t]
  · ring

/-- The coefficients of the variations as products. -/
theorem inner_turnVariation (c : Fin 3 → ℝ) (t : ℝ) :
    ⟪x * unitI, turnVariation x y c t⟫ = c 0 * flowStable t ∧
      ⟪y * unitI, turnVariation x y c t⟫ = c 1 * flowUnstable t ∧
        ⟪x, turnVariation x y c t⟫ = c 2 * (flowUnstable t ^ 2 * flowStable t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inner_products ex ey
  have hi (q : ℍ[ℝ]) (hq : ‖q‖ = 1) : ⟪q * unitI, q * unitI⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_mul, hq, show ‖unitI‖ = 1 from norm_imQ_single 0]
    norm_num
  have h7 := (real_inner_comm x (x * unitI)).trans h2
  have h8 := (real_inner_comm x (y * unitI)).trans h3
  have h9 := (real_inner_comm y (x * unitI)).trans h4
  have h10 := (real_inner_comm y (y * unitI)).trans h5
  have h11 := (real_inner_comm (x * unitI) (y * unitI)).trans h6
  have hx' := real_inner_self_eq_norm_sq x
  rw [hx, one_pow] at hx'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [turnVariation, inner_add_right, inner_sub_right,
    real_inner_smul_right, hi x hx, hi y hy, hx', h1, h2, h3, h6, h7, h8, h9, h10, h11] <;> ring

/-- The spinors have norm one. -/
theorem norm_turnSpinor (t : ℝ) : ‖turnSpinor x y t‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [turnSpinor, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, (inner_products ex ey).1, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs, mul_zero, mul_zero, mul_zero, add_zero, add_comm]
  exact flowUnstable_sq_add t

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {τ : ℝ}

/-- The path over a form at rest moves by the flow. -/
theorem isCubePath_turnSpinor {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1) :
    IsCubePath ν β (fun _ => m) (fun _ => 0) (turnSpinor x y) where
  contDiff := ⟨contDiff_const, contDiff_const, (contDiff_flowStable.smul contDiff_const).add
    (contDiff_flowUnstable.smul contDiff_const)⟩
  norm_eq_one := norm_turnSpinor ex ey hx hy
  nonneg _ := le_rfl
  hasDerivAt_form t k := (hasDerivAt_const t (m k)).congr_deriv (by rw [hm]; simp)
  hasDerivAt_radius t := (hasDerivAt_const t 0).congr_deriv (by simp)
  hasDerivAt_spinor := hasDerivAt_turnSpinor ex ey hx hy

/-- The variations solve the linearised equation. -/
theorem isCubeVariation_turnVariation (c : Fin 3 → ℝ) :
    IsCubeVariation ν β m (fun _ => 0) (fun t => turnSpinor x y (t + τ)) (fun _ => 0) (fun _ => 0)
      fun t => turnVariation x y c (t + τ) where
  contDiff := by
    have hS := contDiff_flowStable
    have hP := contDiff_flowUnstable
    have h : ContDiff ℝ ∞ (turnVariation x y c) :=
      (((contDiff_const.mul hS).smul contDiff_const).add
        ((contDiff_const.mul hP).smul contDiff_const)).add ((contDiff_const.mul (hP.mul hS)).smul
          ((hP.smul contDiff_const).sub (hS.smul contDiff_const)))
    exact ⟨contDiff_const, contDiff_const, h.comp (contDiff_id.add contDiff_const)⟩
  inner_eq_zero t := (inner_turnSpinor ex ey hx hy c (t + τ)).2.2.1
  hasDerivAt_form t _ := (hasDerivAt_const t 0).congr_deriv (by simp)
  hasDerivAt_radius t := (hasDerivAt_const t 0).congr_deriv (by simp)
  hasDerivAt_spinor t := (hasDerivAt_turnVariation ex ey hx hy c (t + τ)).comp_add_const t τ

omit ex ey hx hy in
/-- The limits of the path and of its variations. -/
theorem tendsto_turnSpinor (c : Fin 3 → ℝ) :
    (Tendsto (fun t => turnSpinor x y (t + τ)) atBot (𝓝 x) ∧
      Tendsto (fun t => turnVariation x y c (t + τ)) atBot (𝓝 (c 0 • (x * unitI)))) ∧
    Tendsto (fun t => turnSpinor x y (t + τ)) atTop (𝓝 y) ∧
      Tendsto (fun t => turnVariation x y c (t + τ)) atTop (𝓝 (c 1 • (y * unitI))) := by
  have h {l : Filter ℝ} {P S : ℝ} (hP : Tendsto flowUnstable l (𝓝 P))
      (hS : Tendsto flowStable l (𝓝 S)) :
      Tendsto (turnSpinor x y) l (𝓝 (S • x + P • y)) ∧
        Tendsto (turnVariation x y c) l (𝓝 ((c 0 * S) • (x * unitI) + (c 1 * P) • (y * unitI) +
          (c 2 * (P * S)) • (P • x - S • y))) :=
    ⟨(hS.smul_const x).add (hP.smul_const y), (((hS.const_mul (c 0)).smul_const _).add
      ((hP.const_mul (c 1)).smul_const _)).add (((hP.mul hS).const_mul (c 2)).smul
        ((hP.smul_const x).sub (hS.smul_const y)))⟩
  have h0 := h tendsto_flow_atBot.1 tendsto_flow_atBot.2
  have h1 := h tendsto_flow_atTop.1 tendsto_flow_atTop.2
  simp only [one_smul, zero_smul, add_zero, zero_add, mul_one, mul_zero] at h0 h1
  have k0 := tendsto_atBot_add_const_right atBot τ tendsto_id
  have k1 := tendsto_atTop_add_const_right atTop τ tendsto_id
  exact ⟨⟨h0.1.comp k0, h0.2.comp k0⟩, h1.1.comp k1, h1.2.comp k1⟩

/-- **The variations are decaying solutions** of the linearised flow. -/
theorem isDecaying_turnVariation
    (h : IsCubePath ν β m (fun _ => 0) fun t => turnSpinor x y (t + τ)) {m₀ m₁ : Fin 3 → ℝ}
    (h0 : Tendsto m atBot (𝓝 m₀)) (h1 : Tendsto m atTop (𝓝 m₁)) (c : Fin 3 → ℝ) :
    IsDecaying isLocalFrameOn_torus (torusFrame 0)
        (fun t => cubePoint (m t) 0 (turnSpinor x y (t + τ)))
        (fun t => cubeTangent 0 0 (turnVariation x y c (t + τ))) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (turnSpinor x y (t + τ)))
        (fun t => cubeTangent 0 0 (turnVariation x y c (t + τ))) = 0 := by
  obtain ⟨⟨l0, k0⟩, l1, k1⟩ := tendsto_turnSpinor (x := x) (y := y) (τ := τ) c
  exact (isCubeVariation_turnVariation ex ey hx hy c).isDecaying h
    ⟨_, _, _, _, h0, tendsto_const_nhds, l0, tendsto_const_nhds, tendsto_const_nhds, k0⟩
    ⟨_, _, _, _, h1, tendsto_const_nhds, l1, tendsto_const_nhds, tendsto_const_nhds, k1⟩

/-- The decaying solutions along a path over a form at rest. -/
theorem exists_eq_cubeTangent_of_turnPath {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1)
    {w : ℝ → Tangent (FlatTorus 3)}
    (hd : IsDecaying isLocalFrameOn_torus (torusFrame 0) (turnPath m x y) w)
    (h0 : linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (turnPath m x y) w = 0) :
    ∃ c, w = fun t => cubeTangent 0 0 (turnVariation x y c t) := by
  have hF : IsCubePath ν β (fun _ => m) (fun _ => 0) (turnSpinor x y) :=
    isCubePath_turnSpinor ex ey hx hy hm
  obtain ⟨X, ρ, n, hv, rfl⟩ := exists_isCubeVariation hF hd h0
  obtain ⟨_, f₀, -, -, -, hX₀, hρ₀, -⟩ := exists_limits hF hd.2.1
  obtain ⟨_, f₁, -, -, -, hX₁, hρ₁, -⟩ := exists_limits hF hd.2.2
  obtain ⟨c, rfl⟩ := exists_eq_turnVariation ex ey hx hy hv.inner_eq_zero hv.hasDerivAt_spinor
  have h1 (t : ℝ) : X t = 0 := funext fun k => by
    have hmk : m k ≠ 0 := fun h => by simpa [h] using hm k
    exact eq_zero_of_hasDerivAt_smul (c := -(4 * m k)) (by simpa using hmk)
      (fun t => (hv.hasDerivAt_form t k).congr_deriv (by rw [smul_eq_mul, neg_mul]))
      ⟨_, tendsto_pi_nhds.1 (hX₀.tendsto 0) k⟩ ⟨_, tendsto_pi_nhds.1 (hX₁.tendsto 0) k⟩ t
  have h2 : Antitone fun t => ⟪turnSpinor x y t, unitI * turnSpinor x y t * unitI⟫ + ν ⬝ᵥ m + β :=
    ((antitone_rate hF.norm_eq_one hF.hasDerivAt_spinor).add_const _).add_const _
  have h3 (t : ℝ) : ρ t = 0 := eq_zero_of_antitone h2
    (fun t => (hv.hasDerivAt_radius t).congr_deriv (by rw [mul_zero, add_zero])) hρ₀ hρ₁ t
  exact ⟨c, funext fun t => by rw [h1, h3]⟩

/-- **The reducible moduli space has dimension two** at the path. -/
theorem hasReducibleDimension_turnPath {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1) :
    HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (turnPath m x y) 2 := by
  have hF : IsCubePath ν β (fun _ => m) (fun _ => 0) (fun t => turnSpinor x y (t + 0)) := by
    simpa using isCubePath_turnSpinor ex ey hx hy hm
  have h1 (c : Fin 3 → ℝ) := isDecaying_turnVariation ex ey hx hy hF tendsto_const_nhds
    tendsto_const_nhds c
  simp only [add_zero] at h1
  refine ⟨![fun t => cubeTangent 0 0 (turnVariation x y ![1, 0, 0] t),
    fun t => cubeTangent 0 0 (turnVariation x y ![0, 0, 1] t)], fun i => ?_, fun w _ hd h0 => ?_⟩
  · fin_cases i
    · exact ⟨fun t => rfl, h1 _⟩
    · exact ⟨fun t => rfl, h1 _⟩
  obtain ⟨c, rfl⟩ := exists_eq_cubeTangent_of_turnPath ex ey hx hy hm hd h0
  refine ⟨![c 0 - c 1, c 2], ⟨fun _ => -c 1, contMDiff_const, fun t => ?_⟩, ?_⟩
  · rw [turnPath, gaugeDirection_cubePoint, neg_neg, Fin.sum_univ_two]
    refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun z => ?_))
    · simp [cubeTangent]
    · simp [cubeTangent]
    · simp [cubeTangent, turnVariation, turnSpinor, add_mul]
      module
  · rintro v ⟨f, -, hv⟩
    have h2 : turnVariation x y c 0 = v 0 • turnVariation x y ![1, 0, 0] 0 +
        v 1 • turnVariation x y ![0, 0, 1] 0 - f 0 • (turnSpinor x y 0 * unitI) := by
      have h3 := congrFun (congrArg (fun v => v.2.2) (hv 0)) 0
      rw [Fin.sum_univ_two] at h3
      simpa [cubeTangent, gaugeDirection, spinorSMul_I_torus, turnPath, cubePoint,
        ← sub_eq_add_neg] using h3
    rw [show turnSpinor x y 0 * unitI = turnVariation x y ![1, 1, 0] 0 by
      simp [turnSpinor, turnVariation, add_mul]] at h2
    have h3 (q : ℍ[ℝ]) := congrArg (fun n => ⟪q, n⟫) h2
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at h3
    have k (c : Fin 3 → ℝ) := inner_turnVariation ex ey hx hy c 0
    have k1 := h3 (x * unitI)
    have k2 := h3 (y * unitI)
    have k3 := h3 x
    simp only [(k _).1, (k _).2.1, (k _).2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at k1 k2 k3
    have hS := (flowStable_pos 0).ne'
    have hP := (flowUnstable_pos 0).ne'
    have e1 : c 0 = v 0 - f 0 := mul_right_cancel₀ hS (by linarith)
    have e2 : c 1 = -f 0 := mul_right_cancel₀ hP (by linarith)
    have e3 : c 2 = v 1 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hP) hS) (by linarith)
    funext i
    fin_cases i
    · show v 0 = c 0 - c 1
      linarith
    · exact e3.symm

/-- The path is a trajectory. -/
theorem isTrajectory_turnPath {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1)
    {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 x))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m 0 y)) :
    IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b
      (turnPath m x y) := by
  have h := tendsto_turnSpinor (x := x) (y := y) (τ := 0) 0
  simp only [add_zero] at h
  exact (isCubePath_turnSpinor ex ey hx hy hm).isTrajectory
    ⟨_, _, ha, tendsto_const_nhds, tendsto_const_nhds, h.1.1⟩
    ⟨_, _, hb, tendsto_const_nhds, tendsto_const_nhds, h.2.1⟩

end Basis

end FurtherTheory.TorusCube
