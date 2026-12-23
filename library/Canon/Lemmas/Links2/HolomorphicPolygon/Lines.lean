/-
Holomorphic functions on the disk with boundary values on lines.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.Links2.HolomorphicPolygon.Disk
import Canon.Lemmas.Links2.HolomorphicPolygon.Plane
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Polygons on lines through the origin

For lines `T_0, …, T_m` through the origin of the plane, each turned by `π / (m + 1)` from the one
before, the holomorphic function `∏ (1 - z / v_j) ^ (1 / (m + 1))`, where `v_j` are the vertices,
has values on these lines along the sides of a polygon, up to a rotation and a factor.

## Main results

* `Published2.HolomorphicPolygon.mem_tangentVectors_line_iff`: the tangent vectors of a line.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real

open FloerAnalysis HeegaardFloer Metric Complex Set

noncomputable section

namespace Published2.HolomorphicPolygon

/-- The line of the plane through the origin with the angle `θ`. -/
def line (θ : ℝ) : Set (Fin 1 → ℂ) := {p | (p 0 * cexp (-(θ * I))).im = 0}

/-- The tangent vectors of a line are its vectors. -/
theorem mem_tangentVectors_line_iff {θ : ℝ} {p v : Fin 1 → ℂ} (hp : p ∈ line θ) :
    v ∈ tangentVectors (line θ) p ↔ v ∈ line θ := by
  have h := Orientation.tangentVectors_line (imCLM.comp
    (((ContinuousLinearMap.mul ℝ ℂ).flip (cexp (-(θ * I)))).comp (ContinuousLinearMap.proj 0))) hp
  exact Set.ext_iff.1 h v

/-- The powers of a complex number in polar form. -/
theorem polar_cpow {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioc (-π) π) (a : ℝ) :
    ((r : ℂ) * cexp (α * I)) ^ (a : ℂ) = (r ^ a : ℝ) * cexp ((a * α : ℝ) * I) := by
  have h1 : (r : ℂ) * cexp (α * I) = cexp (Real.log r + α * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h1, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simpa using hα.1) (by simpa using hα.2),
    add_mul, exp_add, Real.rpow_def_of_pos hr]
  push_cast
  ring_nf

/-- The power of `1 - exp (i φ)` for an angle between `-2π` and `0`. -/
theorem one_sub_exp_cpow_of_neg {φ : ℝ} (h : φ ∈ Ioo (-(2 * π)) 0) (a : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (1 - cexp (φ * I)) ^ (a : ℂ) = ρ * cexp ((a * (φ / 2 + π / 2) : ℝ) * I) := by
  have hs : 0 < 2 * Real.sin (-(φ / 2)) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2]) (by linarith [h.1]))
  refine ⟨_, Real.rpow_pos_of_pos hs a, ?_⟩
  rw [← polar_cpow hs ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩, one_sub_exp]
  push_cast
  rw [add_mul, exp_add, exp_pi_div_two_mul_I]

/-- The power of `1 - exp (i φ)` for an angle between `0` and `2π`. -/
theorem one_sub_exp_cpow_of_pos {φ : ℝ} (h : φ ∈ Ioo 0 (2 * π)) (a : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (1 - cexp (φ * I)) ^ (a : ℂ) = ρ * cexp ((a * (φ / 2 - π / 2) : ℝ) * I) := by
  obtain ⟨ρ, hρ, e⟩ := one_sub_exp_cpow_of_neg (φ := φ - 2 * π)
    ⟨by linarith [h.1], by linarith [h.2]⟩ a
  refine ⟨ρ, hρ, ?_⟩
  have h1 : cexp ((φ - 2 * π : ℝ) * I) = cexp (φ * I) := by
    push_cast
    rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
  rw [← h1, e]
  ring_nf

section Weight

variable {m : ℕ}

/-- The product of the functions `(1 - z / v_j) ^ (1 / (m + 1))` over the vertices `v_j`. -/
def weight (P : PolygonVertices m) (z : ℂ) : ℂ :=
  ∏ j : Fin (m + 1), (1 - z * conj (cexp (P.angle j.castSucc * I))) ^ (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ)

/-- Away from the point `v` of the circle the number `1 - z / v` lies in the right half plane. -/
theorem one_sub_mul_conj_mem_slitPlane {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ = 1) (hne : z ≠ v) :
    1 - z * conj v ∈ slitPlane := by
  refine Or.inl ?_
  have h1 : ‖z * conj v‖ ≤ 1 := by rw [norm_mul, norm_conj, hv, mul_one]; exact hz
  rw [sub_re, one_re, sub_pos]
  refine ((re_le_norm _).trans h1).lt_of_ne fun h => hne ?_
  have h2 : z * conj v = 1 := by
    refine Complex.ext h ?_
    have h3 := normSq_eq_norm_sq (z * conj v)
    rw [normSq_apply, h] at h3
    have h4 : ‖z * conj v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    have h5 : (z * conj v).im * (z * conj v).im = 0 :=
      le_antisymm (by linarith) (mul_self_nonneg _)
    simpa using h5
  have h6 : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; simp
  linear_combination v * h2 - z * h6

theorem hasDerivAt_factor {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ = 1) (hne : z ≠ v) (a : ℂ) :
    HasDerivAt (fun z => (1 - z * conj v) ^ a) (a * (1 - z * conj v) ^ (a - 1) * (-conj v)) z := by
  have h1 : HasDerivAt (fun z => 1 - z * conj v) (-conj v) z := by
    simpa using ((hasDerivAt_id z).mul_const (conj v)).const_sub 1
  exact h1.cpow_const (one_sub_mul_conj_mem_slitPlane hz hv hne)

theorem contDiffAt_factor {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ = 1) (hne : z ≠ v) (a : ℂ) :
    ContDiffAt ℝ ∞ (fun z => (1 - z * conj v) ^ a) z := by
  have hc : Continuous fun z : ℂ => 1 - z * conj v :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have ho : IsOpen {z : ℂ | 1 - z * conj v ∈ slitPlane} := isOpen_slitPlane.preimage hc
  have hd : DifferentiableOn ℂ (fun z => (1 - z * conj v) ^ a) {z | 1 - z * conj v ∈ slitPlane} :=
    fun z hz => (((differentiableAt_id.mul_const (conj v)).const_sub 1).cpow
      (differentiableAt_const a) hz).differentiableWithinAt
  exact ((hd.contDiffOn ho).contDiffAt (ho.mem_nhds
    (one_sub_mul_conj_mem_slitPlane hz hv hne))).restrict_scalars ℝ

/-- The derivative of a holomorphic function is bounded by its value at `1`. -/
theorem norm_fderiv_le {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) : ‖fderiv ℝ f z‖ ≤ ‖f'‖ := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  simp [mul_comm]

/-- The factor of a vertex decays there. -/
theorem decaysAt_factor {v : ℂ} (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 < a) :
    DecaysAt (fun z => (1 - z * conj v) ^ (a : ℂ)) v := by
  have hn : ∀ z : ℂ, ‖1 - z * conj v‖ = ‖z - v‖ := fun z => by
    have h : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; simp
    rw [show 1 - z * conj v = (v - z) * conj v by linear_combination -h, norm_mul, norm_conj, hv,
      mul_one, norm_sub_rev]
  refine ⟨a, ha, max 1 a, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 := mem_ball_zero_iff.1 hz
  constructor
  · rw [norm_cpow_real, hn]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · refine (norm_fderiv_le (hasDerivAt_factor hz1.le hv
      (fun h => by simp [h, hv] at hz1) a)).trans ?_
    have h1 : (a : ℂ) - 1 = (a - 1 : ℝ) := by push_cast; ring
    rw [norm_mul, norm_mul, norm_neg, norm_conj, hv, mul_one, h1, norm_cpow_real, hn, norm_real,
      Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The product with a function that is smooth at the vertex decays too. -/
theorem DecaysAt.mul {B N : ℂ → ℂ} {v : ℂ} (hv : ‖v‖ = 1) (hB : DecaysAt B v)
    (hBd : DifferentiableOn ℝ B (ball 0 1)) (hN : ContDiffAt ℝ 1 N v) :
    DecaysAt (fun z => B z * N z) v := by
  obtain ⟨δ, hδ, C, h⟩ := hB
  set K := max (‖N v‖ + 1) (‖fderiv ℝ N v‖ + 1) with hK
  have hK0 : 0 ≤ K := le_max_of_le_left (by positivity)
  have h1 : ∀ᶠ z in 𝓝 v, ‖N z‖ < ‖N v‖ + 1 :=
    hN.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ z in 𝓝 v, ‖fderiv ℝ N z‖ < ‖fderiv ℝ N v‖ + 1 :=
    (hN.continuousAt_fderiv one_ne_zero).norm.eventually_lt_const (lt_add_one _)
  refine ⟨δ, hδ, |C| * K + |C| * K, ?_⟩
  filter_upwards [h, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
    nhdsWithin_le_nhds (hN.eventually (by simp)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (closedBall_mem_nhds v one_pos)] with z hz k1 k2 k3 hzb hz1
  have hzv : 0 < ‖z - v‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by simp [e, hv] at hzb)
  have hz1' : ‖z - v‖ ≤ 1 := by rwa [← dist_eq_norm]
  have hC : ∀ e : ℝ, C * ‖z - v‖ ^ e ≤ |C| * ‖z - v‖ ^ e := fun e =>
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have k1' : ‖N z‖ ≤ K := k1.le.trans (le_max_left _ _)
  have k2' : ‖fderiv ℝ N z‖ ≤ K := k2.le.trans (le_max_right _ _)
  have a1 := hz.1.trans (hC δ)
  have a2 := hz.2.trans (hC (δ - 1))
  have hp : 0 ≤ |C| * ‖z - v‖ ^ δ := by positivity
  constructor
  · rw [norm_mul]
    calc ‖B z‖ * ‖N z‖ ≤ |C| * ‖z - v‖ ^ δ * K := mul_le_mul a1 k1' (norm_nonneg _) hp
      _ ≤ (|C| * K + |C| * K) * ‖z - v‖ ^ δ := by
          nlinarith [mul_nonneg hp hK0]
  · have d1 := (hBd z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
    rw [(d1.hasFDerivAt.fun_mul (k3.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    have e3 : ‖z - v‖ ^ δ ≤ ‖z - v‖ ^ (δ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hzv hz1' (by linarith)
    calc _ ≤ ‖B z‖ * ‖fderiv ℝ N z‖ + ‖N z‖ * ‖fderiv ℝ B z‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul]
      _ ≤ |C| * ‖z - v‖ ^ (δ - 1) * K + K * (|C| * ‖z - v‖ ^ (δ - 1)) :=
          add_le_add (mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left e3 (abs_nonneg C))) k2'
            (norm_nonneg _) (by positivity)) (mul_le_mul k1' a2 (norm_nonneg _) hK0)
      _ = _ := by ring

variable (P : PolygonVertices m)

theorem norm_vertex (j : Fin (m + 1)) : ‖cexp (P.angle j.castSucc * I)‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- The angles of the vertices lie in one turn. -/
theorem angle_mem (j : Fin (m + 1)) :
    P.angle j.castSucc ∈ Ioc (P.angle 0 - 2 * π) (P.angle 0) :=
  P.angle_last ▸ ⟨P.strictAnti_angle (Fin.castSucc_lt_last j),
    P.strictAnti_angle.antitone (Fin.zero_le _)⟩

theorem vertex_injective :
    Function.Injective fun j : Fin (m + 1) => cexp (P.angle j.castSucc * I) := fun i j h =>
  Fin.castSucc_injective _ (P.strictAnti_angle.injective
    (Circle.exp_injOn_Ioc (by linarith) (angle_mem P i) (angle_mem P j)
      (Subtype.ext (by simpa using h))))

/-- The weight is smooth away from the vertices. -/
theorem contDiffAt_weight {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : ∀ j : Fin (m + 1), z ≠ cexp (P.angle j.castSucc * I)) : ContDiffAt ℝ ∞ (weight P) z :=
  contDiffAt_prod fun j _ => contDiffAt_factor hz (norm_vertex P j) (h j) _

theorem ne_vertex {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (j : Fin (m + 1)) :
    z ≠ cexp (P.angle j.castSucc * I) := fun h => by
  rw [h, mem_ball_zero_iff, norm_vertex] at hz
  exact lt_irrefl _ hz

theorem differentiableOn_weight : DifferentiableOn ℂ (weight P) (ball 0 1) := fun _ hz =>
  DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_finsetProd fun j _ =>
    (hasDerivAt_factor (mem_ball_zero_iff.1 hz).le (norm_vertex P j) (ne_vertex P hz j)
      _).differentiableAt)

theorem weight_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : weight P z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [cpow_ne_zero_iff_of_exponent_ne_zero (by
      rw [ofReal_ne_zero]
      positivity)]
    exact slitPlane_ne_zero (one_sub_mul_conj_mem_slitPlane (mem_ball_zero_iff.1 hz).le
      (norm_vertex P j) (ne_vertex P hz j))

/-- The weight decays at the vertices. -/
theorem decaysAt_weight_mul (j : Fin (m + 1)) {N : ℂ → ℂ} (hN : ContDiff ℝ ∞ N) :
    DecaysAt (fun z => weight P z * N z) (cexp (P.angle j.castSucc * I)) := by
  classical
  set f : Fin (m + 1) → ℂ → ℂ := fun j z =>
    (1 - z * conj (cexp (P.angle j.castSucc * I))) ^ (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ) with hf
  have h1 : (fun z => weight P z * N z) =
      fun z => f j z * ((∏ i ∈ Finset.univ.erase j, f i z) * N z) := funext fun z => by
    rw [← mul_assoc, Finset.mul_prod_erase Finset.univ (fun i => f i z) (Finset.mem_univ j)]
    rfl
  rw [h1]
  refine (decaysAt_factor (norm_vertex P j) (by positivity)).mul (norm_vertex P j)
    (fun z hz => ?_) ?_
  · exact (((hasDerivAt_factor (mem_ball_zero_iff.1 hz).le (norm_vertex P j) (ne_vertex P hz j)
      _).differentiableAt).restrictScalars ℝ).differentiableWithinAt
  · refine ContDiffAt.mul (contDiffAt_prod fun i hi => ?_) hN.contDiffAt |>.of_le (by simp)
    exact contDiffAt_factor (norm_vertex P j).le (norm_vertex P i)
      ((vertex_injective P).ne (Finset.ne_of_mem_erase hi).symm) _

/-- The argument of the weight along the sides. -/
theorem exists_weight_eq {k : Fin (m + 1)} {t : ℝ}
    (ht : t ∈ Ioo (P.angle k.succ) (P.angle k.castSucc)) :
    ∃ ρ : ℝ, 0 < ρ ∧ weight P (cexp (t * I)) = ρ * cexp ((t / 2 + π * k / (m + 1) +
      (π / (m + 1) - π / 2 -
        (∑ j : Fin (m + 1), P.angle j.castSucc) / (2 * (m + 1))) : ℝ) * I) := by
  set a : Fin (m + 1) → ℝ := fun j =>
    (t - P.angle j.castSucc) / 2 - π / 2 + if j ≤ k then π else 0 with ha
  have h1 : ∀ j : Fin (m + 1), ∃ ρ : ℝ, 0 < ρ ∧
      (1 - cexp (t * I) * conj (cexp (P.angle j.castSucc * I))) ^ (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ) =
        ρ * cexp (((m + 1 : ℝ)⁻¹ * a j : ℝ) * I) := fun j => by
    have h2 : cexp (t * I) * conj (cexp (P.angle j.castSucc * I)) =
        cexp ((t - P.angle j.castSucc : ℝ) * I) := by
      rw [← exp_conj, ← exp_add]
      simp only [map_mul, conj_ofReal, conj_I]
      push_cast
      ring_nf
    have hj := angle_mem P j
    have hk := angle_mem P k
    rw [h2]
    by_cases h : j ≤ k
    · have h3 : P.angle k.castSucc ≤ P.angle j.castSucc := P.strictAnti_angle.antitone
        (Fin.castSucc_le_castSucc_iff.2 h)
      have h4 : P.angle (Fin.last (m + 1)) ≤ P.angle k.succ :=
        P.strictAnti_angle.antitone (Fin.le_last _)
      rw [P.angle_last] at h4
      obtain ⟨ρ, hρ, e⟩ := one_sub_exp_cpow_of_neg (φ := t - P.angle j.castSucc)
        ⟨by linarith [ht.1, hj.2], by linarith [ht.2]⟩ (m + 1 : ℝ)⁻¹
      refine ⟨ρ, hρ, e.trans ?_⟩
      simp only [ha, if_pos h]
      ring_nf
    · have h3 : P.angle j.castSucc ≤ P.angle k.succ := P.strictAnti_angle.antitone
        (Fin.succ_le_castSucc_iff.2 (not_le.1 h))
      obtain ⟨ρ, hρ, e⟩ := one_sub_exp_cpow_of_pos (φ := t - P.angle j.castSucc)
        ⟨by linarith [ht.1], by linarith [ht.2, hk.2, hj.1]⟩ (m + 1 : ℝ)⁻¹
      refine ⟨ρ, hρ, e.trans ?_⟩
      simp only [ha, if_neg h]
      ring_nf
  choose ρ hρ h2 using h1
  refine ⟨∏ j, ρ j, Finset.prod_pos fun j _ => hρ j, ?_⟩
  have h3 : ∑ j, (m + 1 : ℝ)⁻¹ * a j = t / 2 + π * k / (m + 1) +
      (π / (m + 1) - π / 2 - (∑ j : Fin (m + 1), P.angle j.castSucc) / (2 * (m + 1))) := by
    have h4 : ∑ j : Fin (m + 1), (if j ≤ k then π else 0) = (k + 1) * π := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        Finset.filter_ge_eq_Iic, Fin.card_Iic, nsmul_eq_mul]
      push_cast
      ring
    rw [← Finset.mul_sum, ha, Finset.sum_add_distrib, h4, Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  unfold weight
  simp only [h2]
  rw [Finset.prod_mul_distrib, ← exp_sum, ← h3]
  push_cast
  rw [Finset.sum_mul]

/-- **Solutions with values on the lines.**  For a right-hand side with compact support in the open
disk the inhomogeneous equation has a solution with values on the line of angle `π k / (m + 1)`
along the side of index `k`, which decays at the vertices. -/
theorem exists_line_solution {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∃ r < 1, ∀ z, r < ‖z‖ → φ z = 0) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g (closedBall 0 1 \ range fun j => cexp (P.angle j * I)) ∧
      (∀ k : Fin (m + 1), ∀ t ∈ Ioo (P.angle k.succ) (P.angle k.castSucc),
        (g (cexp (t * I)) * cexp (-((π * k / (m + 1) : ℝ) * I))).im = 0) ∧
      (∀ j : Fin (m + 1), DecaysAt g (cexp (P.angle j.castSucc * I))) ∧
      ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ g z I - I * fderiv ℝ g z 1 = φ z := by
  set c : ℝ := π / (m + 1) - π / 2 - (∑ j : Fin (m + 1), P.angle j.castSucc) / (2 * (m + 1)) with hc
  obtain ⟨N, hN, hre, heq⟩ := exists_weighted_solution
    (B := fun z => weight P z * cexp ((π / 2 - c : ℝ) * I))
    ((differentiableOn_weight P).mul_const _)
    (fun z hz => mul_ne_zero (weight_ne_zero P hz) (exp_ne_zero _)) hφ hs
  refine ⟨fun z => weight P z * cexp ((π / 2 - c : ℝ) * I) * N z, fun z hz => ?_, fun k t ht => ?_,
    fun j => ?_, heq⟩
  · exact (((contDiffAt_weight P (mem_closedBall_zero_iff.1 hz.1) fun j h =>
      hz.2 ⟨j.castSucc, h.symm⟩).mul contDiffAt_const).mul hN.contDiffAt).contDiffWithinAt
  · obtain ⟨ρ, -, h⟩ := exists_weight_eq P ht
    have h1 : weight P (cexp (t * I)) * cexp ((π / 2 - c : ℝ) * I) * N (cexp (t * I)) *
        cexp (-((π * k / (m + 1) : ℝ) * I)) = ρ * (cexp (t / 2 * I) * I * N (cexp (t * I))) := by
      have h2 : cexp ((t / 2 + π * k / (m + 1) + c : ℝ) * I) * cexp ((π / 2 - c : ℝ) * I) *
          cexp (-((π * k / (m + 1) : ℝ) * I)) = cexp (t / 2 * I) * I := by
        have h3 : cexp (t / 2 * I) * I = cexp (t / 2 * I + π / 2 * I) := by
          rw [exp_add, exp_pi_div_two_mul_I]
        rw [← exp_add, ← exp_add, h3]
        congr 1
        push_cast
        ring
      rw [h, ← h2]
      ring
    rw [h1, im_ofReal_mul, hre t, mul_zero]
  · simp only [mul_assoc]
    exact decaysAt_weight_mul P j (contDiff_const.mul hN)

/-- The powers of the points of the lines are real. -/
theorem im_pow_eq_zero {w : ℂ} {k n : ℕ} (hn : n ≠ 0)
    (h : (w * cexp (-((π * k / n : ℝ) * I))).im = 0) : (w ^ n).im = 0 := by
  set r := (w * cexp (-((π * k / n : ℝ) * I))).re with hr
  have h1 : w * cexp (-((π * k / n : ℝ) * I)) = r := Complex.ext (by simp [hr]) (by simpa using h)
  have h2 : w = r * cexp ((π * k / n : ℝ) * I) := by
    rw [← h1, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have h3 : cexp ((π * k / n : ℝ) * I) ^ n = (-1) ^ k := by
    rw [← exp_nat_mul, ← exp_pi_mul_I, ← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [h2, mul_pow, h3, ← ofReal_pow, im_ofReal_mul]
  have h4 : ((-1 : ℂ) ^ k) = ((-1 : ℝ) ^ k : ℝ) := by push_cast; rfl
  rw [h4, ofReal_im, mul_zero]

end Weight

/-- Every holomorphic polygon of the plane is a holomorphic function. -/
theorem _root_.Published2.IsHolomorphicPolygon.diffContOnCl {m : ℕ} {P : PolygonVertices m}
    {T : Fin (m + 1) → Set (Fin 1 → ℂ)} {x : Fin m → Fin 1 → ℂ} {y : Fin 1 → ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1) P T x y u) :
    DiffContOnCl ℂ (fun z => diskExtension u z 0) (ball 0 1) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨-, -, f, hf, hs, heq⟩ := h
    have h1 : (fun z => diskExtension u z 0) =ᶠ[𝓝 z] fun z => f z 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [diskExtension_of_mem u (ball_subset_closedBall hw), ← hf]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ h1).differentiableWithinAt
    have h2 : DifferentiableAt ℝ f z := ((contMDiffOn_iff_contDiffOn.1
      (hs.mono (ball_subset_sdiff_vertices P))).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have h3 : ∀ v : ℂ, fderiv ℝ (fun z => f z 0) z v = fderiv ℝ f z v 0 := fun v => by
      rw [fderiv_pi fun i => differentiableAt_pi.1 h2 i]
      rfl
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨differentiableAt_pi.1 h2 0, ?_⟩
    have h4 := heq z hz
    rw [mfderiv_eq_fderiv] at h4
    rw [h3, h3]
    exact congrFun h4 0
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    exact (continuous_apply 0).comp_continuousOn (continuousOn_diskExtension u)

/-- **The polygons on lines are constant.** -/
theorem diskExtension_eq_zero_of_lines {m : ℕ} {P : PolygonVertices (m + 1)}
    {x : Fin (m + 1) → Fin 1 → ℂ} {y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1) P
      (fun k => line (π * k / (m + 2 : ℕ))) x y u) :
    ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = 0 := by
  have hside : ∀ k : Fin (m + 2), ∀ t ∈ Icc (P.angle k.succ) (P.angle k.castSucc),
      (diskExtension u (cexp (t * I)) 0 * cexp (-((π * k / (m + 2 : ℕ) : ℝ) * I))).im = 0 :=
    fun k t ht => by
    have h1 : cexp (t * I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
    rw [diskExtension_of_mem u h1]
    exact h.1.2.2 k t ht ⟨_, h1⟩ rfl
  obtain ⟨r, hr⟩ := eq_const_of_re_eq_zero (k := fun z => I * diskExtension u z 0 ^ (m + 2)) (by
    have h1 := h.diffContOnCl
    exact ⟨(h1.differentiableOn.pow _).const_mul I,
      continuousOn_const.mul (h1.continuousOn.pow _)⟩) fun z hz => by
    rw [I_mul_re, neg_eq_zero]
    by_cases hv : ∃ j : Fin (m + 2), z = cexp (P.angle j.castSucc * I)
    · obtain ⟨j, rfl⟩ := hv
      exact im_pow_eq_zero (by positivity) (hside j _
        ⟨(P.strictAnti_angle (Fin.castSucc_lt_succ)).le, le_rfl⟩)
    · push Not at hv
      obtain ⟨j, t, ht, rfl⟩ := exists_mem_side P hz hv
      exact im_pow_eq_zero (by positivity) (hside j t (Ioo_subset_Icc_self ht))
  -- the first vertex lies on two lines
  have h0 : diskExtension u (cexp (P.angle 0 * I)) 0 = 0 := by
    have h1 := hside 0 (P.angle 0) ⟨(P.strictAnti_angle (Fin.castSucc_lt_succ (i := 0))).le, le_rfl⟩
    have h2 := hside (Fin.last (m + 1)) (P.angle (Fin.last (m + 2)))
      ⟨le_rfl, (P.strictAnti_angle (Fin.castSucc_lt_succ (i := Fin.last (m + 1)))).le⟩
    have h3 : cexp (P.angle (Fin.last (m + 2)) * I) = cexp (P.angle 0 * I) := by
      rw [P.angle_last]
      push_cast
      rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
    rw [h3] at h2
    set w := diskExtension u (cexp (P.angle 0 * I)) 0
    have h4 : w.im = 0 := by simpa using h1
    have h5 : w = w.re := Complex.ext (by simp) (by simp [h4])
    set α : ℝ := π * (Fin.last (m + 1) : Fin (m + 2)) / (m + 2 : ℕ) with hα
    have h6 : 0 < Real.sin α := by
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · rw [hα, Fin.val_last]
        positivity
      · rw [hα, Fin.val_last, div_lt_iff₀ (by positivity)]
        push_cast
        nlinarith [Real.pi_pos]
    have h7 : cexp (-((α : ℝ) * I)) = cexp ((-α : ℝ) * I) := by push_cast; rw [neg_mul]
    rw [h5, im_ofReal_mul, h7, exp_ofReal_mul_I_im, Real.sin_neg, mul_neg, neg_eq_zero] at h2
    rw [h5, (mul_eq_zero.1 h2).resolve_right h6.ne', ofReal_zero]
  have hr0 : (r : ℂ) * I = 0 := by
    rw [← hr (cexp (P.angle 0 * I)) (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le), h0]
    simp
  intro z hz
  have h1 := hr z hz
  rw [hr0, mul_eq_zero, pow_eq_zero_iff (by positivity)] at h1
  exact funext fun i => by rw [Subsingleton.elim i 0]; exact h1.resolve_left I_ne_zero

end Published2.HolomorphicPolygon

end
