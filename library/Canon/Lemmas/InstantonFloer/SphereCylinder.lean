/-
The trivial connection over the whole cylinder `ℝ × S³`, where the linearised anti-self-duality
operator has the parallel sections in its cokernel.
-/
import Canon.Lemmas.InstantonFloer.NonRegular
import Canon.Lemmas.InstantonFloer.PointCylinder

/-!
# The trivial connection over `ℝ × S³`

Over the whole slices, with the round product metric and no perturbation, the function part of
the operator of the zero connection on `u = γ dt + b` is `∂γ/∂t + ∑ₖ e_k(b_k)`.  The integral over
the sphere of its pairing with a fixed quaternion is the time derivative of that of `γ`, so a
target whose integral has one sign is not the image of a decaying section.

## Main results

* `SingularInstanton.hasDerivAt_sphereIntegral`: differentiation under the integral over the
  sphere of a function that is smooth on `ℝ × S³`.
* `SingularInstanton.SphereCylinder.exists_target_forall_ne`: the operator is not onto at a
  connection whose values are multiples of `i`, whatever the perturbation.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric MeasureTheory Polynomial Filter

noncomputable section

namespace SingularInstanton

/-- The integral over the sphere of a function that is smooth on `ℝ × S³` is differentiable in
the time, with derivative the integral of the time derivative, which is integrable. -/
theorem hasDerivAt_sphereIntegral {h : ℝ → ℍ[ℝ] → ℝ}
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => h p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1}) (t : ℝ) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        deriv (fun s => h s (toQuaternion p)) t)
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere ∧
      HasDerivAt (fun s => sphereIntegral (h s))
        (sphereIntegral fun x => deriv (fun s => h s x) t) t := by
  set S := {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1}
  set H : ℝ × ℍ[ℝ] → ℝ := fun p => h p.1 (‖p.2‖⁻¹ • p.2) with hH
  set D : ℝ × ℍ[ℝ] → ℝ := fun p => fderiv ℝ H p ((1 : ℝ), (0 : ℍ[ℝ])) with hD
  have hmem : ∀ (s : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 → (s, x) ∈ S := fun s x hx => by
    simp [S, hx]
  have hDc : ContinuousOn D S :=
    (hh.continuousOn_fderiv_of_isOpen isOpen_cylinder_cone (by simp)).clm_apply continuousOn_const
  have hder : ∀ (s : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 → HasDerivAt (fun r => h r x) (D (s, x)) s := by
    intro s x hx
    have h1 : DifferentiableAt ℝ H (s, x) :=
      (hh.contDiffAt (isOpen_cylinder_cone.mem_nhds (hmem s x hx))).differentiableAt (by simp)
    have h3 := h1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    have h4 : (H ∘ fun r : ℝ => (r, x)) = fun r => h r x := by
      funext r
      simp [hH, hx]
    exact h4 ▸ h3
  have hn : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖toQuaternion p.1‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
  have hcs : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion p :=
    continuous_toQuaternion.comp continuous_subtype_val
  have hcont : ∀ s, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      h s (toQuaternion p) := fun s => by
    refine (hh.continuousOn.comp_continuous (continuous_const.prodMk hcs)
      fun p => hmem s _ (hn p)).congr fun p => ?_
    simp [hH, hn p]
  have hcD : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => D (t, toQuaternion p) :=
    hDc.comp_continuous (continuous_const.prodMk hcs) fun p => hmem t _ (hn p)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).prod
      (isCompact_sphere (0 : ℍ[ℝ]) 1) |>.exists_bound_of_continuousOn
    (hDc.mono fun p hp => hmem p.1 p.2 (mem_sphere_zero_iff_norm.1 hp.2))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (F := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => h s (toQuaternion p))
    (F' := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => D (s, toQuaternion p))
    (x₀ := t) (bound := fun _ => C) (s := Set.Icc (t - 1) (t + 1))
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    ((hcont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcD.aestronglyMeasurable
    (Eventually.of_forall fun p s hs => hC _ ⟨hs, mem_sphere_zero_iff_norm.2 (hn p)⟩)
    (integrable_const _)
    (Eventually.of_forall fun p s _ => hder s _ (hn p))
  have he : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => D (t, toQuaternion p)) =
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        deriv (fun s => h s (toQuaternion p)) t :=
    funext fun p => (hder t _ (hn p)).deriv.symm
  refine ⟨he ▸ key.1, ?_⟩
  have hv := key.2
  simp only [sphereIntegral]
  rw [← he]
  exact hv

namespace SphereCylinder

/-- The whole slices. -/
abbrev slices (_ : ℝ) : Set ℍ[ℝ] := sphere 0 1

/-- The function part of the operator over the whole slices for the round metric. -/
theorem cobordismOperator_fst (P : ℝ → Form → Form) (A u : PairPath) (t : ℝ) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) :
    (cobordismOperator slices (fun _ _ => 1) P A u t).1 x =
      deriv (fun s => (u s).1 x) t + ⁅(A t).1 x, (u t).1 x⁆ +
        ∑ k, (frameDeriv k ((u t).2 k) x + ⁅(A t).2 k x, (u t).2 k x⁆) := by
  have h0 : ∀ s y, raise (fun _ _ => 1) u 0 s y = (u s).1 y := fun s y => by
    simp [raise, (Fin.succ_ne_zero _).symm]
  have hk : ∀ k : Fin 3, raise (fun _ _ => 1) u k.succ t = (u t).2 k := fun k => funext fun y => by
    simp [raise, Matrix.one_apply]
  have hxs : x ∈ slices t := mem_sphere_zero_iff_norm.2 hx
  simp only [cobordismOperator, restrict, Set.indicator_of_mem hxs]
  simp [divergence, h0, hk]

/-- A bracket with a multiple of a quaternion is orthogonal to it. -/
theorem inner_lie_smul_left (r : ℝ) (v y : ℍ[ℝ]) : ⟪⁅r • v, y⁆, v⟫ = 0 := by
  simp only [Ring.lie_def, inner_eq_components, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  ring

/-- The zero connection solves the equations over the whole slices. -/
theorem isCobordismInstanton_zero :
    IsCobordismInstanton slices (fun _ _ => 1) 0 0 0 0 0 0 0 := by
  refine ⟨?_, fun t k x _ => ?_⟩
  · have he : (fun t => restrict (slices t) ((0 : PairPath) t - reference 0 0 0 0 0 t)) = 0 := by
      funext t
      refine Prod.ext ?_ (funext fun a => ?_) <;> simp [restrict, reference]
    rw [he]
    refine ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩,
      ⟨1, one_pos, 0, fun t x _ => by simp [formNorm]⟩, ?_⟩
    rw [PointCylinder.cobordismOperator_zero_round]
    exact ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩,
      1, one_pos, 0, fun t x _ => by simp [selfDualNorm]⟩
  · simp [PointCylinder.selfDualPart_round, curvatureElectric, curvatureForm, covDeriv, frameDeriv]

/-- Over the whole slices the operator is not onto at a connection without `dt` part whose values
are multiples of `i`: the section `m(t) i` with `m > 0`, parallel at every time, is no value. -/
theorem exists_target_forall_ne {P : ℝ → Form → Form} {A₀ A : PairPath}
    (h1 : ∀ t x, ‖x‖ = 1 → (A t).1 x = 0)
    (h2 : ∀ t k x, ‖x‖ = 1 → ∃ r : ℝ, (A t).2 k x = r • imUnit 0) :
    ∃ w ∈ cobordismTargets slices fun _ _ => 1,
      ∀ u ∈ cobordismSections slices (fun _ _ => 1) P A₀,
        cobordismOperator slices (fun _ _ => 1) P A u ≠ w := by
  set m : ℝ → ℝ := fun t => (sigmoidStep X).eval (Real.sigmoid (2 * t)) with hm
  have hws : (fun t => restrict (sphere 0 1) (constPair (m t))) ∈ sections (sphere 0 1) 1 0 :=
    restrict_constPair_mem_sections (Dvd.intro_left _ rfl |>.mul_right _ |>.mul_right _)
      ((Dvd.intro_left _ rfl).mul_right _)
  obtain ⟨δ, hδ, hexp⟩ := hws.2.2.2
  obtain ⟨C, hC⟩ := hexp 0 0
  refine ⟨fun t => restrict (sphere 0 1) (constPair (m t)),
    ⟨⟨hws.1, hws.2.1, hws.2.2.1⟩, δ, hδ, C, fun t x hx => ?_⟩, fun u hu he => ?_⟩
  · have h1 := hC t trivial x hx
    simp only [Function.iterate_zero, id_eq] at h1
    refine le_trans ?_ ((norm_fst_le_pairNorm_one _ x).trans h1)
    simp [selfDualNorm, restrict, constPair]
  obtain ⟨⟨hu1, hu2, -⟩, ⟨ε, hε, K, hK⟩, -⟩ := hu
  set c : ℝ → ℝ := fun t => sphereIntegral fun x => ⟪(u t).1 x, imUnit 0⟫ with hc
  have hmpos : ∀ t, 0 < m t := fun t => by
    have h0 : m t = 2 * Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) := by
      simp [hm, sigmoidStep]
    rw [h0]
    have h1 := Real.sigmoid_pos (2 * t)
    have h2 : 0 < 1 - Real.sigmoid (2 * t) := by linarith [Real.sigmoid_lt_one (2 * t)]
    positivity
  have hcderiv : ∀ t, HasDerivAt c (m t * sphereIntegral fun _ => (1 : ℝ)) t := by
    intro t
    obtain ⟨hi1, hd⟩ := hasDerivAt_sphereIntegral (h := fun s x => ⟪(u s).1 x, imUnit 0⟫)
      (ContDiffOn.inner ℝ hu1 contDiffOn_const) t
    have hb : ∀ a, SmoothOn ((u t).2 a) (sphere 0 1) := fun a =>
      (hu2 a).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx
    have hsm : ∀ a, SmoothOn (fun y => ⟪(u t).2 a y, imUnit 0⟫) (sphere 0 1) := fun a =>
      (hb a).inner_const _
    have hi2 : ∀ a : Fin 3, Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p))
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := fun a =>
      integrable_comp_toQuaternion (continuousOn_frameDeriv (hsm a) a)
    have hz := fun a : Fin 3 => sphereIntegral_frameDeriv (hsm a) a
    simp only [sphereIntegral] at hz
    have h5 : (sphereIntegral fun x => deriv (fun s => ⟪(u s).1 x, imUnit 0⟫) t) +
        ∑ a : Fin 3, ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
        m t * sphereIntegral fun _ => (1 : ℝ) := by
      rw [← sphereIntegral_const, ← integral_finsetSum _ fun a _ => hi2 a]
      simp only [sphereIntegral]
      rw [← integral_add hi1 (integrable_finsetSum _ fun a _ => hi2 a)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hx := mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
      have hγ : HasDerivAt (fun s => (u s).1 (toQuaternion p))
          (deriv (fun s => (u s).1 (toQuaternion p)) t) t := by
        refine DifferentiableAt.hasDerivAt ?_
        have hline : ContDiff ℝ ∞ fun s : ℝ => (s, toQuaternion p.1) :=
          contDiff_id.prodMk contDiff_const
        have h1 := hu1.comp hline.contDiffOn (s := Set.univ) fun s _ => by
          simp [hx]
        simp only [Function.comp_def, hx, inv_one, one_smul, contDiffOn_univ] at h1
        exact (h1.differentiable (by norm_num)).differentiableAt
      have hd' : deriv (fun s => ⟪(u s).1 (toQuaternion p), imUnit 0⟫) t =
          ⟪deriv (fun s => (u s).1 (toQuaternion p)) t, imUnit 0⟫ := by
        simpa using (hγ.inner ℝ (hasDerivAt_const t (imUnit 0))).deriv
      have h3 := cobordismOperator_fst P A u t hx
      rw [he, (restrict_sphere_apply (constPair (m t)) _ hx).1, h1 t _ hx] at h3
      have hl : ∀ a, ⟪⁅(A t).2 a (toQuaternion p), (u t).2 a (toQuaternion p)⁆, imUnit 0⟫ = 0 :=
        fun a => by
        obtain ⟨r, hr⟩ := h2 t a _ hx
        rw [hr, inner_lie_smul_left]
      have h4 := congrArg (fun q => ⟪q, imUnit 0⟫) h3
      show deriv (fun s => ⟪(u s).1 (toQuaternion p), imUnit 0⟫) t +
        ∑ a, frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p) = m t
      simp only [hd', frameDeriv_inner_const (hb _) _ _ hx]
      have hzero : ∀ y : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), y⁆ = 0 := fun y => by simp [Ring.lie_def]
      simpa [constPair, real_inner_smul_left, norm_imUnit, inner_add_left, sum_inner, hl,
        hzero] using h4.symm
    rw [Finset.sum_eq_zero fun a _ => hz a, add_zero] at h5
    exact h5 ▸ hd
  have hmono : StrictMono c := strictMono_of_deriv_pos fun t => by
    rw [(hcderiv t).deriv]
    exact mul_pos (hmpos t) sphereIntegral_one_pos
  have hbd : ∀ t, ‖c t‖ ≤ K * Real.exp (-ε * |t|) * sphereIntegral fun _ => (1 : ℝ) := fun t => by
    rw [Real.norm_eq_abs]
    refine abs_sphereIntegral_le fun x hx => ?_
    refine ((abs_real_inner_le_norm _ _).trans ?_).trans (hK t x (mem_sphere_zero_iff_norm.2 hx))
    rw [norm_imUnit, mul_one]
    refine Real.le_sqrt_of_sq_le ?_
    simp [(Fin.succ_ne_zero _).symm, Matrix.one_apply, Finset.sum_nonneg fun k _ => sq_nonneg _]
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop → Tendsto c l (𝓝 0) := by
    intro l hl
    refine squeeze_zero_norm hbd ?_
    have h2 : Tendsto (fun t : ℝ => -ε * |t|) l atBot :=
      hl.const_mul_atTop_of_neg (neg_neg_of_pos hε)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul K).mul_const
      (sphereIntegral fun _ => (1 : ℝ))
  have h2 : c 1 ≤ 0 := hmono.monotone.ge_of_tendsto (hlim _ tendsto_abs_atTop_atTop) 1
  have h3 : 0 ≤ c 0 := hmono.monotone.le_of_tendsto (hlim _ tendsto_abs_atBot_atTop) 0
  linarith [hmono zero_lt_one]

end SphereCylinder

end SingularInstanton
