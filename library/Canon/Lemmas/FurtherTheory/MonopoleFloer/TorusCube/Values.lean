/-
The trajectories at whose time zero a section of the line bundle of the origin vanishes, in the flow
with sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Crossing
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Turning
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# Zeros of a section of the line bundle of the origin

## Main definition

* `TorusCube.valueSection`: the section that pairs the value of the spinor at the origin with a
  fixed spinor.

## Main results

* `TorusCube.isGenericSection_valueSection`: for some parameters it is generic.
* `TorusCube.cutReducibleTrajectories_turnPath`: it vanishes on one reducible trajectory between the
  eigenspaces over a one-form at rest.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (equivalence_gauge setOf_eq_setOf_iff const_mem_gaugeGroup)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The complex product with the spinor `w`, a real linear map. -/
def pairing (w : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => spinorInner (Pi.single 0 1) q w
      map_add' := fun q q' => spinorInner_add_left _ q q' w
      map_smul' := fun r q => by simp [spinorInner_smul_left] }

/-- The complex product in terms of real ones. -/
theorem pairing_apply (w q : ℍ[ℝ]) : pairing w q = ⟨⟪q, w⟫, -⟪q, w * unitI⟫⟩ := by
  show spinorInner (Pi.single 0 1) q w = _
  rw [spinorInner, Quaternion.inner_def, Quaternion.inner_def]
  simp [spinorSMul, unitI]

/-- The product is complex linear. -/
theorem pairing_mul_phase (w q : ℍ[ℝ]) (z : ℂ) : pairing w (q * phase z) = z * pairing w q := by
  rw [pairing_apply, pairing_apply]
  apply Complex.ext
  · simp [phase, unitI, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  · simp [phase, unitI, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- The section that pairs the value of the spinor at the origin with `w`. -/
def valueSection (w : ℍ[ℝ]) (c : BlownUp (FlatTorus 3)) : ℂ :=
  spinorInner (direction isLocalFrameOn_torus (torusFrame 0) 0) (c.spinor 0) w

/-- The section in terms of the product. -/
theorem valueSection_eq (w : ℍ[ℝ]) (c : BlownUp (FlatTorus 3)) :
    valueSection w c = pairing w (c.spinor 0) := by
  rw [valueSection, direction_torus]
  rfl

/-- The values form a section of the line bundle of the origin. -/
theorem isBasepointSection_valueSection (w : ℍ[ℝ]) :
    IsBasepointSection torusFrame (direction isLocalFrameOn_torus (torusFrame 0)) 0
      (valueSection w) := by
  refine (isBasepointSection_direction_iff isLocalFrameOn_torus (torusFrame 0)).2
    ⟨fun c g _ _ => ?_, fun k F hF => ?_⟩
  · rw [valueSection_eq, valueSection_eq, ← pairing_mul_phase]
    refine congrArg (pairing w) ?_
    simp [BlownUp.gauge, gaugeField, spinorSMul, direction_torus, phase, unitI]
  · have h1 : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (F x).spinor 0 :=
      hF.1.2.comp (contMDiff_id.prodMk contMDiff_const)
    simp only [valueSection_eq]
    exact (pairing w).contDiff.comp h1.contDiff

/-- The derivative of the section along a variation. -/
theorem sectionDeriv_valueSection (w : ℍ[ℝ]) (γ : ℝ → BlownUp (FlatTorus 3))
    (v : ℝ → Tangent (FlatTorus 3)) :
    sectionDeriv (valueSection w) γ v = pairing w ((v 0).2.2 0) := by
  have h (s : ℝ) : valueSection w ((γ 0).move s (v 0)) =
      pairing w ((γ 0).spinor 0) + s • pairing w ((v 0).2.2 0) := by
    rw [valueSection_eq, ← map_smul, ← map_add]
    rfl
  rw [sectionDeriv, funext h]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul _ _)

/-- Unit vectors in one eigenspace differ by a phase. -/
theorem exists_eq_mul_phase {s : ℝ} {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : unitI * p * unitI = s • p) (h' : unitI * q * unitI = s • q) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ q = p * phase z := by
  have h1 : q = p * phase ⟨⟪p, q⟫, -⟪p * unitI, q⟫⟩ := by
    rw [phase, mul_sub, Quaternion.mul_coe_eq_smul, neg_smul, mul_neg, sub_neg_eq_add,
      mul_smul_comm]
    exact eq_smul_add_smul hp h h'
  refine ⟨_, ?_, h1⟩
  rwa [h1, norm_mul, hp, one_mul, norm_phase] at hq

/-- The data of a critical point. -/
theorem exists_eigenvalue {ν : Fin 3 → ℝ} {β : ℝ} (h0 : HasRates ν β) {m : Fin 3 → ℝ} {r : ℝ}
    {p : ℍ[ℝ]} (h : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint m r p)) :
    (∀ k, m k ^ 2 = 1) ∧ ‖p‖ = 1 ∧ ∃ s : ℝ, s ^ 2 = 1 ∧ unitI * p * unitI = s • p := by
  obtain ⟨m', s, p', hm, hp, hs, h1⟩ := (isCriticalPoint_cube_iff h0).1 h
  obtain rfl : p = p' := congrFun (congrArg BlownUp.spinor h1) 0
  obtain rfl : m = m' := by
    simpa [cubePoint] using congrFun (congrArg BlownUp.form h1) 0
  exact ⟨hm, hp, s, sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs, hs⟩

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1)
include ex ey hx hy

/-- The products of two unit vectors in the eigenspaces with their difference. -/
theorem pairing_sub : pairing (x - y) x = 1 ∧ pairing (x - y) y = -1 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := inner_products ex ey
  have h6 := (real_inner_comm x y).trans h1
  constructor <;> apply Complex.ext <;>
    simp [pairing_apply, inner_sub_right, sub_mul, h1, h2, h3, h4, h5, h6, hx, hy]

variable {ν : Fin 3 → ℝ} {β : ℝ} (h0 : HasRates ν β)
include h0

/-- **The section is generic** if all trajectories are reducible. -/
theorem isGenericSection_valueSection (hν : ν ≤ 0) :
    IsGenericSection isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0
      (valueSection (x - y)) := by
  refine ⟨isBasepointSection_valueSection _, fun a b γ hγ hz => ?_⟩
  have hr := radius_eq_zero_of_isTrajectory hν h0 hγ
  suffices h : IsTransverseAt isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (valueSection (x - y)) boundaryVariations γ from
    ⟨fun z => (h z).imp fun _ hv => ⟨mem_univ _, hv.2⟩, fun _ => h⟩
  intro z
  obtain ⟨hX, hY⟩ := pairing_sub ex ey hx hy
  obtain ⟨m, r, p, hF, ⟨m₀, p₀, ⟨ha, -⟩, hm0, hr0, hp0⟩, ⟨m₁, p₁, ⟨hb, -⟩, hm1, hr1, hp1⟩, rfl⟩ :=
    exists_isCubePath_of_isTrajectory h0 hγ
  obtain rfl : r = fun _ => 0 := funext hr
  obtain ⟨-, n0, s₀, hs₀, e0⟩ := exists_eigenvalue h0 ha
  obtain ⟨-, n1, s₁, hs₁, e1⟩ := exists_eigenvalue h0 hb
  rw [valueSection_eq] at hz
  have hpair {s : ℝ} {q : ℍ[ℝ]} (hs : s ^ 2 = 1) (hq : ‖q‖ = 1) (e : unitI * q * unitI = s • q) :
      pairing (x - y) q ≠ 0 := by
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl
    · obtain ⟨w, hw, rfl⟩ := exists_eq_mul_phase hx hq (by rw [ex, one_smul]) e
      rw [pairing_mul_phase, hX, mul_one]
      exact norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
    · obtain ⟨w, hw, rfl⟩ := exists_eq_mul_phase hy hq (by rw [ey, neg_one_smul]) e
      rw [pairing_mul_phase, hY, mul_neg_one]
      exact neg_ne_zero.2 (norm_ne_zero_iff.1 (hw ▸ one_ne_zero))
  rcases eq_const_or_eq_flow hF.norm_eq_one hF.hasDerivAt_spinor hp0 hp1 e0 e1 with
    ⟨-, h1⟩ | ⟨rfl, rfl, τ, h1⟩
  · exact (hpair hs₀ n0 e0 ((congrArg (pairing (x - y)) (h1 0)).symm.trans hz)).elim
  have hp : p = fun t => turnSpinor p₀ p₁ (t + τ) := funext h1
  subst hp
  rw [one_smul] at e0
  rw [neg_one_smul] at e1
  have hS := flowStable_pos τ
  set S := flowStable τ with hS'
  set P := flowUnstable τ with hP'
  set X := pairing (x - y) p₀ with hX'
  have hX0 : (S : ℂ) * X ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hS.ne') (hpair hs₀ n0 (by rw [e0, one_smul]))
  have h2 : (S : ℂ) * X + P * pairing (x - y) p₁ = 0 := by
    simpa [cubePoint, turnSpinor] using hz
  have hI (q : ℍ[ℝ]) : pairing (x - y) (q * unitI) = -Complex.I * pairing (x - y) q := by
    rw [← pairing_mul_phase]
    simp [phase]
  set W := z / (S * X) with hW
  refine ⟨_, fun t => rfl, (isDecaying_turnVariation e0 e1 n0 n1 hF hm0 hm1 ![-W.im, 0, W.re]).1,
    (isDecaying_turnVariation e0 e1 n0 n1 hF hm0 hm1 ![-W.im, 0, W.re]).2, ?_⟩
  rw [sectionDeriv_valueSection]
  show pairing (x - y) (turnVariation p₀ p₁ ![-W.im, 0, W.re] (0 + τ)) = z
  have h3 : (P : ℂ) ^ 2 + S ^ 2 = 1 := by exact_mod_cast flowUnstable_sq_add τ
  rw [zero_add]
  have h4 : z = S * X * (W.re + W.im * Complex.I) := by
    rw [Complex.re_add_im, hW, mul_div_cancel₀ _ hX0]
  rw [h4]
  simp only [turnVariation, map_add, map_smul, map_sub, hI, ← hS', ← hP', ← hX',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.real_smul]
  push_cast
  linear_combination W.re * S * X * h3 - W.re * S ^ 2 * h2

variable {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
  {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1) (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 x))
  (hb : b.IsRepresentedBy _ _ _ (cubePoint m 0 y))
include hm ha hb

omit h0 ha hb hm in
/-- The section vanishes at time zero of the path from `x` to `y`. -/
theorem valueSection_turnPath : valueSection (x - y) (turnPath m x y 0) = 0 := by
  obtain ⟨hX, hY⟩ := pairing_sub ex ey hx hy
  rw [valueSection_eq]
  simp [turnPath, cubePoint, turnSpinor, hX, hY, flowStable, flowUnstable]

omit hm in
/-- A reducible trajectory on which the section vanishes at time zero is a gauge transform of the
path from `x` to `y`. -/
theorem gaugeOrbit_eq_of_valueSection {γ : ℝ → BlownUp (FlatTorus 3)}
    (h : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
    (hr : ∀ t, (γ t).radius = 0) (hz : valueSection (x - y) (γ 0) = 0) :
    gaugeOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) γ =
      gaugeOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (turnPath m x y) := by
  obtain ⟨M, q, z₀, z₁, -, rfl, hz₀, hz₁, hM, hq⟩ := exists_eq_of_isTrajectory h0 hx hy
    (s₀ := 1) (s₁ := -1) (by rw [ex, one_smul]) (by rw [ey, neg_one_smul]) ha hb h hr
  have hM (t : ℝ) : M t = m := funext fun k =>
    ((hM k).resolve_right fun h => by linarith [h.1, h.2.1]).2 t
  obtain ⟨-, -, τ, hq⟩ := hq.resolve_left fun h => by norm_num at h
  obtain ⟨hX, hY⟩ := pairing_sub ex ey hx hy
  have h1 : (flowStable τ : ℂ) * z₀ = flowUnstable τ * z₁ := by
    have h2 : pairing (x - y) (q 0) = 0 := (valueSection_eq _ _).symm.trans hz
    simp only [hq, map_add, map_smul, pairing_mul_phase, hX, hY, zero_add, Complex.real_smul] at h2
    linear_combination h2
  have h2 : flowStable τ = flowUnstable τ := by
    have h3 := congrArg norm h1
    rwa [norm_mul, norm_mul, hz₀, hz₁, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (flowStable_pos τ).le, Real.norm_of_nonneg (flowUnstable_pos τ).le] at h3
  obtain rfl : z₀ = z₁ := mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (flowStable_pos τ).ne') (h2 ▸ h1)
  obtain rfl : τ = 0 := by
    have h3 := Real.exp_injective ((div_left_inj' (flowNorm_pos τ).ne').1 h2)
    linarith
  have h3 := setOf_eq_setOf_iff (equivalence_gauge (he := isLocalFrameOn_torus)
    (u := torusFrame (d := 3) 0) (torusFrame_ne_zero 0) ⊥) (a := turnPath m x y)
    (b := fun t => cubePoint (M t) 0 (q t))
  simp only [AddSubgroup.mem_bot, exists_eq_left, add_zero] at h3
  refine (h3.2 ⟨_, const_mem_gaugeGroup hz₀, funext fun t => ?_⟩).symm
  rw [turnPath, gauge_cubePoint, hM, hq, add_zero, turnSpinor, add_mul, smul_mul_assoc,
    smul_mul_assoc]

/-- **The section vanishes on one reducible trajectory** between the eigenspaces over a form. -/
theorem cutReducibleTrajectories_turnPath :
    cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (valueSection (x - y)) a b = {gaugeOrbit (e := torusFrame (d := 3)) isLocalFrameOn_torus
        (torusFrame 0) (turnPath m x y)} := by
  refine Set.ext fun P => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, hr, -, hz, rfl⟩
    exact gaugeOrbit_eq_of_valueSection ex ey hx hy h0 ha hb hγ hr hz
  · rintro rfl
    exact ⟨_, isTrajectory_turnPath ex ey hx hy hm ha hb, fun t => rfl,
      hasReducibleDimension_turnPath ex ey hx hy hm, valueSection_turnPath ex ey hx hy, rfl⟩

end FurtherTheory.TorusCube
