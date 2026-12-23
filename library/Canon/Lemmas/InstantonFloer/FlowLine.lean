/-
Trajectories of the Chern-Simons flow: the standard instanton on the cylinder over the 3-sphere,
constant trajectories, and convergence of trajectories to their ends.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.Instanton

/-!
# The standard instanton on `ℝ × S³` as a trajectory

The path `A(t) = φ(t) θ`, with `θ` the Maurer-Cartan form of the 3-sphere of unit quaternions and
`φ(t) = 1 / (1 + exp(-2t))`, is a trajectory of the unperturbed Chern-Simons flow for the round
metric, from the zero connection to the flat connection `θ`.

## Main results

* `SingularInstanton.isFlowLine_standardInstanton`: the standard instanton is a trajectory
  from `0` to `θ`.
* `SingularInstanton.isFlowLine_const_iff`: a constant path is a trajectory exactly at a
  critical point.
* `SingularInstanton.IsFlowLine.tendsto_atTop`, `SingularInstanton.IsFlowLine.tendsto_atBot`:
  for the round metric a trajectory converges to its ends.
* `SingularInstanton.not_isFlowLine_standardInstanton_neg`: the instanton run backwards is not a
  trajectory.
-/

open scoped Quaternion ContDiff
open Metric Polynomial

noncomputable section

namespace SingularInstanton

/-! ### The standard instanton is a trajectory -/

/-- The standard instanton lies in the configuration space of the zero connection for the round
metric, over every subset of the sphere. -/
theorem standardInstanton_mem_configurationSpace (V : Set ℍ[ℝ]) (t : ℝ) :
    standardInstanton t ∈ configurationSpace V 1 0 := by
  have h : ((0 : ℍ[ℝ] → ℍ[ℝ]), standardInstanton t - 0) = thetaPair (Real.sigmoid (2 * t)) := by
    refine Prod.ext rfl ?_
    funext a x
    simp [thetaPair, standardInstanton]
  show IsOrbifoldSmooth V 1 0 (0, standardInstanton t - 0)
  rw [h]
  exact isOrbifoldSmooth_thetaPair V _

/-- The standard instanton is a trajectory of the unperturbed Chern-Simons flow on the round
sphere, from the zero connection to the Maurer-Cartan form `θ`. -/
theorem isFlowLine_standardInstanton :
    IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) 0 (fun a _ => imUnit a) standardInstanton := by
  refine ⟨fun t a x _ => ?_, fun a => (contDiff_standardInstanton a).contDiffOn,
    fun t => standardInstanton_mem_configurationSpace _ t, ?_, ?_⟩
  · rw [starOne_one, variation_zero_sphere, Pi.zero_apply, Pi.zero_apply, add_zero]
    exact deriv_standardInstanton_add_curvatureForm t a x
  · rw [pair_standardInstanton_sub_zero]
    exact isExpSmall_thetaPair_Iic _ dvd_rfl
  · rw [pair_standardInstanton_sub_theta]
    exact isExpSmall_thetaPair_Ici _ ⟨-1, by ring⟩

/-! ### Constant paths -/

/-- A constant path that is a trajectory sits at a critical point. -/
theorem IsFlowLine.isCriticalPoint_of_const {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    {α β B : Form} (h : IsFlowLine V G A₀ f α β fun _ => B) : IsCriticalPoint V f B := by
  intro a x hx
  have h1 := h.1 0 a x hx
  have h2 : (fun (c : Fin 3) (y : ℍ[ℝ]) => deriv (fun _ : ℝ => B c y) 0) = (0 : Form) := by
    funext c y
    simp
  rwa [h2, starOne_zero, Pi.zero_apply, Pi.zero_apply, zero_add] at h1

/-- The constant path at a smooth connection `B` of the configuration space is a trajectory from
`B` to `B` exactly when `B` is a critical point. -/
theorem isFlowLine_const_iff {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ} {B : Form}
    (hB : ∀ a, SmoothOn (B a) V) (hc : B ∈ configurationSpace V G A₀) :
    IsFlowLine V G A₀ f B B (fun _ => B) ↔ IsCriticalPoint V f B := by
  refine ⟨fun h => h.isCriticalPoint_of_const,
    fun h => ⟨fun t a x hx => ?_, fun a => ?_, fun _ => hc, ?_, ?_⟩⟩
  · have h2 : (fun (c : Fin 3) (y : ℍ[ℝ]) => deriv (fun _ : ℝ => B c y) t) = (0 : Form) := by
      funext c y
      simp
    rw [h2, starOne_zero, Pi.zero_apply, Pi.zero_apply, zero_add]
    exact h a x hx
  · exact (hB a).comp contDiff_snd.contDiffOn fun p hp => hp
  · have h0 : (fun _ : ℝ => ((0 : ℍ[ℝ] → ℍ[ℝ]), B - B)) = fun _ => 0 := by
      rw [sub_self]
      rfl
    exact h0 ▸ isExpSmall_zero V G A₀ _
  · have h0 : (fun _ : ℝ => ((0 : ℍ[ℝ] → ℍ[ℝ]), B - B)) = fun _ => 0 := by
      rw [sub_self]
      rfl
    exact h0 ▸ isExpSmall_zero V G A₀ _

/-! ### Convergence to the ends, for the round metric -/

/-- For the round metric, a trajectory converges at every point of `V` to its end. -/
theorem IsFlowLine.tendsto_atTop {V : Set ℍ[ℝ]} {A₀ : Form} {f : Form → ℝ} {α β : Form}
    {A : ℝ → Form} (h : IsFlowLine V 1 A₀ f α β A) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    Filter.Tendsto (fun t => A t a x) Filter.atTop (nhds (β a x)) := by
  have h1 := h.2.2.2.2.tendsto_atTop a hx
  have h2 := h1.add_const (β a x)
  simpa using h2

/-- For the round metric, a trajectory converges at every point of `V` to its starting point. -/
theorem IsFlowLine.tendsto_atBot {V : Set ℍ[ℝ]} {A₀ : Form} {f : Form → ℝ} {α β : Form}
    {A : ℝ → Form} (h : IsFlowLine V 1 A₀ f α β A) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    Filter.Tendsto (fun t => A t a x) Filter.atBot (nhds (α a x)) := by
  have h1 := h.2.2.2.1.tendsto_atBot a hx
  have h2 := h1.add_const (α a x)
  simpa using h2

/-! ### Paths that are not trajectories -/

/-- The standard instanton run backwards violates the flow equation, whatever the ends. -/
theorem not_isFlowLine_standardInstanton_neg (α β : Form) :
    ¬IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) α β fun t => standardInstanton (-t) := by
  intro h
  have h1 := h.1 0 0 1 (by simp)
  have hd : HasDerivAt (fun s : ℝ => standardInstanton (-s) 0 1)
      ((-1 : ℝ) • ((2 * Real.sigmoid (2 * -0) * (1 - Real.sigmoid (2 * -0))) • imUnit 0)) 0 :=
    (hasDerivAt_standardInstanton (-0) 0 1).scomp 0 (hasDerivAt_neg 0)
  rw [starOne_one, variation_zero_sphere, hd.deriv,
    show (fun t => standardInstanton (-t)) 0 = fun b _ => Real.sigmoid (2 * -0) • imUnit b from rfl,
    curvatureForm_smul_imUnit] at h1
  simp only [neg_zero, mul_zero, Real.sigmoid_zero, Pi.zero_apply, add_zero, smul_smul,
    ← add_smul] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · norm_num at h2
  · exact imUnit_ne_zero 0 h2

/-- The standard instanton does not end at the zero connection: it is not a trajectory from the
zero connection to itself. -/
theorem not_isFlowLine_standardInstanton_zero_zero :
    ¬IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) 0 0 standardInstanton := by
  intro h
  have h1 := h.tendsto_atTop 0 (x := 1) (by simp)
  have h2 : Filter.Tendsto (fun t : ℝ => standardInstanton t 0 1) Filter.atTop
      (nhds (imUnit 0)) := by
    have h3 : Filter.Tendsto (fun t : ℝ => Real.sigmoid (2 * t)) Filter.atTop (nhds 1) :=
      Real.tendsto_sigmoid_atTop.comp (Filter.tendsto_id.const_mul_atTop two_pos)
    have h4 := h3.smul_const (imUnit 0)
    rw [one_smul] at h4
    exact h4
  exact imUnit_ne_zero 0 (tendsto_nhds_unique h2 h1)

/-- The constant path at the connection `θ / 2`, which is not flat, is not a trajectory of the
unperturbed flow, whatever the ends. -/
theorem not_isFlowLine_const_half (α β : Form) :
    ¬IsFlowLine (sphere 0 1) 1 0 (fun _ => 0) α β
      fun _ a _ => (1 / 2 : ℝ) • imUnit a := by
  intro h
  have h1 := h.isCriticalPoint_of_const 0 1 (by simp)
  rw [variation_zero_sphere, curvatureForm_smul_imUnit] at h1
  simp only [Pi.zero_apply, add_zero] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · norm_num at h2
  · exact imUnit_ne_zero 0 h2

end SingularInstanton
