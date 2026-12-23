/-
The irreducible trajectory from an unstable class on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Orientations

/-!
# The irreducible trajectory

## Main definitions

* `RadialCube.radialPath`: the path of constant data whose radius grows from zero.
* `RadialCube.radialTime`: its radius on `[-∞, ∞]`.

## Main results

* `RadialCube.isConverging_radialTime`: the radius converges.
* `RadialCube.velocity_radialPath_mem`: the velocity solves the linearised equation.
* `RadialCube.isRigidBorder_radialPath`: **a border with one equation**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open FurtherTheory.TorusCube

noncomputable section

namespace FurtherTheory.RadialCube

/-- Bounded smooth paths in another time. -/
private theorem isBddSmooth_comp_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (θ : ℝ)
    {j : ℕ} {u : ℝ → X} (h : IsBddSmooth j u) : IsBddSmooth j fun t => u (θ * t) := by
  induction j generalizing u with
  | zero =>
    obtain ⟨hc, C, hC⟩ := h
    exact ⟨hc.comp (continuous_const.mul continuous_id), C, fun t => hC _⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hu, h'⟩ := h
    refine ⟨⟨C, fun t => hC _⟩, fun t => θ • u' (θ * t), fun t => ?_,
      (ih h').map (θ • ContinuousLinearMap.id ℝ X)⟩
    exact ((hu (θ * t)).scomp t ((hasDerivAt_id t).const_mul θ)).congr_deriv (by simp)

/-- The radius at which the trajectory ends. -/
def finalRadius (θ : ℝ) : ℝ := √(8 * θ * (1 + 2 * θ))

/-- The radius of the trajectory on the closed line. -/
def radialTime (θ : ℝ) : EReal → ℝ :=
  EReal.rec (motive := fun _ => ℝ) 0 (radius θ) (finalRadius θ)

/-- The radius of the trajectory converges. -/
theorem isConverging_radialTime {θ : ℝ} (hθ : 0 < θ) : IsConverging (radialTime θ) := by
  have h := (isConverging_turnTime 0 1).map (finalRadius θ • innerSL ℝ (1 : ℍ[ℝ]))
  have h1 : (fun t : ℝ => radialTime θ t) = fun t : ℝ =>
      (finalRadius θ • innerSL ℝ (1 : ℍ[ℝ])) (turnTime 0 1 ((θ * t : ℝ) : EReal)) :=
    funext fun t => by
      show finalRadius θ * flowUnstable (θ * t) = finalRadius θ * ⟪1, turnSpinor 0 1 (θ * t)⟫
      simp [turnSpinor, Quaternion.inner_def]
  have h2 : (finalRadius θ • innerSL ℝ (1 : ℍ[ℝ])) (turnTime 0 1 ⊥) = radialTime θ ⊥ := by
    show finalRadius θ * ⟪1, (0 : ℍ[ℝ])⟫ = 0
    simp
  have h3 : (finalRadius θ • innerSL ℝ (1 : ℍ[ℝ])) (turnTime 0 1 ⊤) = radialTime θ ⊤ := by
    show finalRadius θ * ⟪1, (1 : ℍ[ℝ])⟫ = finalRadius θ
    simp
  refine ⟨fun j => h1 ▸ isBddSmooth_comp_mul θ (h.isBddSmooth j), ?_, ?_⟩
  · rw [h1, ← h2]
    exact h.tendsto_atBot.comp (tendsto_id.const_mul_atBot hθ)
  · rw [h1, ← h3]
    exact h.tendsto_atTop.comp (tendsto_id.const_mul_atTop hθ)

/-- The path of constant data whose radius grows from zero. -/
def radialPath (θ : ℝ) (m : Fin 3 → ℝ) (p : ℍ[ℝ]) (t : ℝ) : BlownUp (FlatTorus 3) :=
  cubePoint m (radius θ t) p

variable {θ : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]}

/-- The velocity of the path. -/
theorem velocity_radialPath (τ : ℝ) :
    velocity (fun t => radialPath θ m p (t + τ)) =
      constantPath fun t => deriv (radius θ) (t + τ) • (0, 0, p) := by
  funext t
  have h1 : deriv (fun t => radius θ (t + τ)) t = deriv (radius θ) (t + τ) :=
    deriv_comp_add_const ..
  refine Prod.ext (funext fun _ => (smul_zero _).symm) (Prod.ext (funext fun _ => ?_)
    (funext fun _ => ?_))
  · funext k
    simp [velocity, tangentTimeDeriv, coordinates, radialPath, cubePoint, constantPath_apply]
  · simp [velocity, tangentTimeDeriv, coordinates, radialPath, cubePoint, constantPath_apply, h1]

/-- The velocity of a translate is the translate of the velocity. -/
theorem shift_velocity_radialPath (θ : ℝ) (m : Fin 3 → ℝ) (p : ℍ[ℝ]) (τ : ℝ) :
    shift (-τ) (velocity (radialPath θ m p)) = velocity fun t => radialPath θ m p (t + τ) := by
  have h := velocity_radialPath (θ := θ) (m := m) (p := p) 0
  simp only [add_zero] at h
  rw [velocity_radialPath, h]
  funext t
  simp [shift, constantPath]

variable (hθ : 0 < θ) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = -p)
include hθ hp hs

/-- **The velocity solves the linearised equation.** -/
theorem velocity_radialPath_mem : velocity (radialPath θ m p) ∈ weightedPaths (FlatTorus 3) ∧
    pathOperator isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
      (radialPath θ m p) (fun _ => 0) (velocity (radialPath θ m p)) = 0 := by
  have h := velocity_radialPath (θ := θ) (m := m) (p := p) 0
  simp only [add_zero] at h
  have h1 := isSlow_deriv_radius hθ
  have hx : IsSlow fun t => deriv (radius θ) t • ((0, 0, p) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    h1.of_le (h1.contDiff.smul contDiff_const) ‖((0, 0, p) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ])‖ fun t => by
      rw [norm_smul, mul_comm]
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [h]
  refine ⟨constantPath_mem hx, (radialOperator_constantPath (s := -1) (fun t =>
    (radius_pos hθ t).le) hp (hs.trans (neg_one_smul ℝ p).symm) hx).trans
      ((congrArg constantPath (funext fun t => ?_)).trans (map_zero _))⟩
  rw [((hasDerivAt_deriv_radius hθ t).smul_const _).deriv]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · simp [radialHessian, constantHessian, real_inner_smul_right, real_inner_comm,
      inner_self_mul_unitI]
  · simp [radialHessian, constantHessian]
  · simp only [radialHessian, constantHessian, hs, real_inner_smul_right, real_inner_smul_left,
      hpp, mul_smul_comm, smul_mul_assoc, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, smul_zero,
      zero_smul, inner_neg_right, zero_dotProduct, Prod.snd_zero]
    change _ = (0 : ℍ[ℝ])
    module

omit hp hs in
/-- The radius is small. -/
theorem radialTime_bounds (a : EReal) :
    0 ≤ radialTime θ a ∧ radialTime θ a ^ 2 ≤ 8 * θ * (1 + 2 * θ) := by
  have h1 : 0 ≤ 8 * θ * (1 + 2 * θ) := by positivity
  induction a with
  | bot => exact ⟨le_rfl, by simpa [radialTime] using h1⟩
  | top => exact ⟨Real.sqrt_nonneg _, (Real.sq_sqrt h1).le⟩
  | coe t =>
    refine ⟨(radius_pos hθ t).le, (radius_sq hθ t).trans_le ?_⟩
    nlinarith [(abs_le.1 (abs_crossForm_le (θ * t))).2]

/-- **The border with one equation** along the trajectory. -/
theorem isRigidBorder_radialPath (h1 : θ ≤ 1 / 64) (hm : ∀ k, m k ^ 2 = 1) :
    IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
      (radialPath θ m p) (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) ![(0, p)]) := by
  have hs' : unitI * p * unitI = (-1 : ℝ) • p := hs.trans (neg_one_smul ℝ p).symm
  have hb := radialTime_bounds hθ
  refine ⟨isFraming_radialOperator (isConverging_radialTime hθ) (fun a => (hb a).1) hp hs'
    (fun t => (hb t).2) (radius_bound hθ h1) fun f hf y => ?_, rfl, fun i => ?_⟩
  · obtain ⟨n, F⟩ := exists_isMovingFrame hp hs'
    have hconst (c : ℝ) (hc : c ≠ 0) : IsSolved (fun _ => c) (![] : Fin 0 → ℝ → ℝ) False := by
      have h := (hasRatesAt_crossForm c 0).isSolved (E := False)
        (by simpa using mul_self_pos.2 hc) id
      simpa using h
    obtain ⟨h, hr⟩ := hasRatesAt_coefficient hθ
    refine (existsUnique_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ?_).1
      (existsUnique_constants F (fun k => hconst _ fun h => ?_) (hconst _ (by norm_num))
        (hr.isSolved_initial (by linarith) (by linarith) trivial) (isSolved_growth hθ).1
          (isSolved_growth hθ).2 contDiff_growth (hasDerivAt_growth hθ) (abs_growth_le hθ) hf (y 0))
    · simp
    · have := hm k
      nlinarith
  · have h := velocity_radialPath (θ := θ) (m := m) (p := p) 0
    simp only [add_zero] at h
    have h2 : (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) ![(0, p)]).Q
        (velocity (radialPath θ m p)) i = deriv (radius θ) 0 := by
      refine (congrArg (fun u => Border.Q (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) ![(0, p)])
        u i) h).trans ?_
      rw [Subsingleton.elim (α := Fin 1) i 0]
      simp [cubeBorder, Border.Q, constantPath_apply, real_inner_smul_right, hp]
    exact h2 ▸ deriv_radius_pos hθ 0

end FurtherTheory.RadialCube
