/-
The turns of the velocity and of the normal along a circle of a Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePinned
import Canon.Lemmas.Topology.SquareWinding

/-!
# Turns along a circle

Along a circle of a framed diagram the rotation and the twist have limits at the base point, and the
twist changes by as much as the rotation, up to the sign of the side. For the other framings which
are loosely presented by the diagram only the sum of the two angles, or their difference, has limits
there. This is enough to compare the phases of a change of the framing at both ends of the circle.

## Main definitions

* `HasTurns F h c σ n Ω ψ`: the two angles along the circle `c`.

## Main results

* `hasTurns_of_isCircleRotation`: the angles of a framed diagram.
* `HasTurns.exists_angle`: the angle of the phase of a change of the framing.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {c : Circle → M} {σ : ℝ}
  {n n' : ℤ} {Ω ψ Ω' ψ' : ℝ → ℝ} {f : M → ℍ[ℝ]} {D : M → ℝ}

/-- Along the circle `c` the tangent vector, seen from the combing of the framing `F`, has the angle
`Ω`, and the normal of the surface `h = 0`, in the plane of the last two vectors of the frame, has
the angle `ψ`, both in units of a full turn. The first angle starts near `0` and ends near
`n + 1 / 2`; the angle `ψ + σ Ω` has limits at the base point, which differ by `σ (2 n + 1)`. -/
structure HasTurns (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ) (c : Circle → M)
    (σ : ℝ) (n : ℤ) (Ω ψ : ℝ → ℝ) : Prop where
  continuousOn_turn : ContinuousOn Ω (Ioo 0 (2 * π))
  continuousOn_normal : ContinuousOn ψ (Ioo 0 (2 * π))
  isAngle_turn : ∀ τ ∈ Ioo 0 (2 * π), IsAngle
    (frameVelocity F c τ 0 * Real.sqrt (∑ i, frameGradient F h (c (Circle.exp τ)) i ^ 2))
    (frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
      frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1) (Ω τ)
  isAngle_normal : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (frameGradient F h (c (Circle.exp τ)) 1)
    (frameGradient F h (c (Circle.exp τ)) 2) (ψ τ)
  start : ∀ᶠ τ in 𝓝[>] 0, |Ω τ| < 1 / 4
  stop : ∀ᶠ τ in 𝓝[<] (2 * π), |Ω τ - (n + 1 / 2)| < 1 / 4
  balanced : ∃ A, Tendsto (fun τ => ψ τ + σ * Ω τ) (𝓝[>] 0) (𝓝 A) ∧
    Tendsto (fun τ => ψ τ + σ * Ω τ) (𝓝[<] (2 * π)) (𝓝 (A + σ * (2 * n + 1)))

/-- **The rotation and the twist of a framed diagram** are such angles. -/
theorem hasTurns_of_isCircleRotation {θ ψ₀ : ℝ} (hc : IsCircleRotation F h c σ Ω ψ θ ψ₀)
    (hθ : θ = n + 1 / 2) : HasTurns F h c σ n Ω ψ := by
  obtain ⟨-, hΩc, hψc, hang, hΩ0, hΩ2, hψ0, hψ2, -⟩ := hc
  refine ⟨hΩc, hψc, fun τ hτ => (hang τ hτ).1, fun τ hτ => (hang τ hτ).2, ?_, ?_,
    ψ₀ + σ * 0, hψ0.add (hΩ0.const_mul σ), ?_⟩
  · have h1 := (continuous_abs.tendsto 0).comp hΩ0
    rw [abs_zero] at h1
    exact h1.eventually_lt_const (by norm_num)
  · have h1 := (continuous_abs.tendsto (θ - θ)).comp (hΩ2.sub_const θ)
    rw [sub_self, abs_zero] at h1
    rw [← hθ]
    exact h1.eventually_lt_const (by norm_num)
  · convert hψ2.add (hΩ2.const_mul σ) using 2
    rw [hθ]
    ring

/-- **The angles of the phases at a point** of the surface, up to integers. -/
theorem exists_int_phase (hσ : σ = 1 ∨ σ = -1) {p : M} {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) (hN : gradVec F h p ≠ 0) {v : TangentSpace (𝓡 3) p}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0) {x x' y y' : ℝ}
    (hx : IsAngle (turnVector F h p v).re (turnVector F h p v).im x)
    (hx' : IsAngle (turnVector G h p v).re (turnVector G h p v).im x')
    (hy : IsAngle (frameGradient F h p 1) (frameGradient F h p 2) y)
    (hy' : IsAngle (frameGradient G h p 1) (frameGradient G h p 2) y') :
    phase q (-σ • unitNormal F h p) ≠ 0 ∧
      (∀ w, IsAngle (phase q (-σ • unitNormal F h p)).re (phase q (-σ • unitNormal F h p)).im w →
        ∃ m : ℤ, 2 * w = y - σ * x - (y' - σ * x') + m) ∧
      ∀ d, IsAngle (phase q (unitNormal F h p) * conj (phase q (-unitNormal F h p))).re
        (phase q (unitNormal F h p) * conj (phase q (-unitNormal F h p))).im d →
        ∃ m : ℤ, d = x - x' + m := by
  set N := unitNormal F h p with hNdef
  have hn := norm_unitNormal hN
  have hn2 : N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 = 1 := by rw [← norm_sq_three, hn, one_pow]
  have hpos : 0 < ‖gradVec F h p‖ := norm_pos_iff.2 hN
  have hF (i) : frameGradient F h p i = ‖gradVec F h p‖ * N i :=
    (congrArg (· i) (norm_smul_unitNormal hN)).symm
  have hG' (i) : frameGradient G h p i = ‖gradVec F h p‖ * rotor (star q) N i := by
    rw [← gradVec_apply, gradVec_of_rotor hq hG]
    conv_lhs => rw [← norm_smul_unitNormal hN, map_smul]
    rfl
  have hgF : (⟨frameGradient F h p 1, frameGradient F h p 2⟩ : ℂ) =
      (‖gradVec F h p‖ : ℝ) * ⟨N 1, N 2⟩ := by
    apply Complex.ext <;> simp [hF]
  have hgG : (⟨frameGradient G h p 1, frameGradient G h p 2⟩ : ℂ) =
      (‖gradVec F h p‖ : ℝ) * ⟨rotor (star q) N 1, rotor (star q) N 2⟩ := by
    apply Complex.ext <;> simp [hG']
  -- the product of the phases
  have h1 : IsAngle (phase q N * phase q (-N)).re (phase q N * phase q (-N)).im (y - y') := by
    have h2 := isAngle_sub (z := ⟨frameGradient G h p 1, frameGradient G h p 2⟩)
      (w := ⟨frameGradient F h p 1, frameGradient F h p 2⟩) hy' hy
    have h3 : phase q N * phase q (-N) = ((‖gradVec F h p‖ ^ 2)⁻¹ : ℝ) *
        (⟨frameGradient F h p 1, frameGradient F h p 2⟩ *
          conj (⟨frameGradient G h p 1, frameGradient G h p 2⟩ : ℂ)) := by
      have h4 : (‖gradVec F h p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
      rw [phase_mul hn2, hgF, hgG, map_mul, Complex.conj_ofReal]
      push_cast
      field_simp
    rw [h3, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact isAngle_pos_mul h2 (by positivity)
  have h0 := mul_ne_zero_iff.1 (ne_zero_of_isAngle h1)
  have ha := isAngle_arg_div h0.1
  have hb := isAngle_arg_div h0.2
  set a := (phase q N).arg / (2 * π)
  set b := (phase q (-N)).arg / (2 * π)
  obtain ⟨k, hk⟩ := exists_int_of_isAngle (isAngle_complex_mul ha hb) h1
  -- their quotient
  have hlt : 0 < 1 - N 0 ^ 2 := by
    have h2 : N 1 ^ 2 + N 2 ^ 2 ≠ 0 := fun h2 => by
      have h3 : N 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (N 2)])
      have h4 : N 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (N 1)])
      refine hy.ne_zero ?_
      rw [hF, hF, h3, h4, mul_zero]
      rfl
    have h3 : 0 < N 1 ^ 2 + N 2 ^ 2 := lt_of_le_of_ne (by positivity) h2.symm
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℤ, x' = b - a + x + l := by
    refine exists_int_of_isAngle (w := (1 - N 0 ^ 2 : ℝ) * turnVector G h p v) ?_ ?_
    · rw [← turnVector_of_rotor hq hG hN hv, mul_comm (conj _)]
      exact isAngle_complex_mul (isAngle_sub ha hb) hx
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact isAngle_pos_mul hx' hlt
  refine ⟨?_, fun w hw => ?_, fun d hd => ?_⟩
  · rcases hσ with rfl | rfl
    · simpa using h0.2
    · simpa using h0.1
  · rcases hσ with rfl | rfl
    · rw [neg_smul, one_smul] at hw
      obtain ⟨m, hm⟩ := exists_int_of_isAngle hb hw
      exact ⟨2 * m - k - l, by push_cast; linarith⟩
    · rw [neg_neg, one_smul] at hw
      obtain ⟨m, hm⟩ := exists_int_of_isAngle ha hw
      exact ⟨2 * m - k + l, by push_cast; linarith⟩
  · have h2 := isAngle_sub hb ha
    obtain ⟨m, hm⟩ := exists_int_of_isAngle h2 hd
    exact ⟨m + l, by push_cast; linarith⟩

/-- The phase depends continuously on the quaternion and the direction. -/
theorem continuous_phase : Continuous fun z : ℍ[ℝ] × VecThree => phase z.1 z.2 := by
  have hm (i : Fin 3) : Continuous fun z : ℍ[ℝ] × VecThree => z.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have hq : Continuous fun z : ℍ[ℝ] × VecThree => z.1 := continuous_fst
  exact ((continuous_const.add (Complex.continuous_ofReal.comp (hm 0))).mul (continuous_complex_mk
    (Quaternion.continuous_re.comp hq) (Quaternion.continuous_imI.comp hq))).add
      ((continuous_complex_mk (hm 1) (hm 2)).mul (continuous_complex_mk
        (Quaternion.continuous_imK.comp hq) (Quaternion.continuous_imJ.comp hq)))

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The unit normal is continuous along the surface. -/
theorem continuousOn_unitNormal (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hN : ∀ p, h p = 0 → gradVec F h p ≠ 0) : ContinuousOn (unitNormal F h) {p | h p = 0} :=
  ((continuous_gradVec hF hh).norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 (hN p hp)).smul
    (continuous_gradVec hF hh).continuousOn

/-- **The angle of the phase along a circle.** Together with the angle `D` between the two phases
near the base point it has the same limits at both ends. -/
theorem HasTurns.exists_angle (hF : HasTurns F h c σ n Ω ψ) (hG : HasTurns G h c σ n' Ω' ψ')
    (hσ : σ = 1 ∨ σ = -1) (hFo : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hN : ∀ p, h p = 0 → gradVec F h p ≠ 0) (hf : Continuous f)
    (hf1 : ∀ p, Quaternion.normSq (f p) = 1) (hGF : ∀ p v, G p v = F p (rotor (f p) v))
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s)) (hc0 : ∀ z, h (c z) = 0)
    (hD : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), |D (c (Circle.exp τ))| < 1 / 2 ∧ IsAngle
      (phase (f (c (Circle.exp τ))) (unitNormal F h (c (Circle.exp τ))) *
        conj (phase (f (c (Circle.exp τ))) (-unitNormal F h (c (Circle.exp τ))))).re
      (phase (f (c (Circle.exp τ))) (unitNormal F h (c (Circle.exp τ))) *
        conj (phase (f (c (Circle.exp τ))) (-unitNormal F h (c (Circle.exp τ))))).im
      (D (c (Circle.exp τ)))) :
    ∃ (η : ℝ → ℝ) (A : ℝ), ContinuousOn η (Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle
        (phase (f (c (Circle.exp τ))) (-σ • unitNormal F h (c (Circle.exp τ)))).re
        (phase (f (c (Circle.exp τ))) (-σ • unitNormal F h (c (Circle.exp τ)))).im (η τ)) ∧
      Tendsto (fun τ => η τ + σ * D (c (Circle.exp τ))) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun τ => η τ + σ * D (c (Circle.exp τ))) (𝓝[<] (2 * π)) (𝓝 A) := by
  have hcc : Continuous fun s : ℝ => c (Circle.exp s) := hc.continuous
  have hNc : Continuous fun s : ℝ => unitNormal F h (c (Circle.exp s)) :=
    (continuousOn_unitNormal hFo hh hN).comp_continuous hcc fun s => hc0 _
  have hw : Continuous fun s : ℝ =>
      phase (f (c (Circle.exp s))) (-σ • unitNormal F h (c (Circle.exp s))) :=
    continuous_phase.comp ((hf.comp hcc).prodMk (hNc.const_smul (-σ)))
  have key (τ : ℝ) (hτ : τ ∈ Ioo 0 (2 * π)) := exists_int_phase hσ (hf1 (c (Circle.exp τ)))
    (hGF _) (hN _ (hc0 _)) (v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ))
    ((mfderiv_eq_sum_frameGradient F h _ _).trans
      (sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hh.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp)) hc0)) (hF.isAngle_turn τ hτ) (hG.isAngle_turn τ hτ)
    (hF.isAngle_normal τ hτ) (hG.isAngle_normal τ hτ)
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨η, hηc, hη, -⟩ := exists_continuousOn_isAngle (convex_Ioo 0 (2 * π)) isOpen_Ioo
    hw.continuousOn (fun τ hτ => (key τ hτ).1) hπ (isAngle_arg_div (key π hπ).1)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ τ ∈ Ioo 0 (2 * π),
      2 * η τ = ψ τ - σ * Ω τ - (ψ' τ - σ * Ω' τ) + m := by
    obtain ⟨m, hm⟩ := (key π hπ).2.1 _ (hη π hπ)
    refine ⟨m, fun τ hτ => ?_⟩
    have h1 := isPreconnected_Ioo.eq_of_continuousOn_of_forall_exists_int
      (k := fun τ => 2 * η τ - (ψ τ - σ * Ω τ - (ψ' τ - σ * Ω' τ)))
      ((hηc.const_mul 2).sub ((hF.continuousOn_normal.sub (hF.continuousOn_turn.const_mul σ)).sub
        (hG.continuousOn_normal.sub (hG.continuousOn_turn.const_mul σ)))) (fun τ hτ => by
        obtain ⟨m, hm⟩ := (key τ hτ).2.1 _ (hη τ hτ)
        exact ⟨m, by linarith⟩) hτ hπ
    linarith
  obtain ⟨A, hA, hA'⟩ := hF.balanced
  obtain ⟨B, hB, hB'⟩ := hG.balanced
  refine ⟨η, (A - B + m) / 2, hηc, hη, ?_, ?_⟩
  · refine ((((hA.sub hB).add_const (m : ℝ)).div_const 2)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos, hF.start, hG.start,
      nhdsWithin_mono 0 (fun τ hτ => ne_of_gt hτ) hD] with τ hτ h1 h2 h3
    obtain ⟨k, hk⟩ := (key τ hτ).2.2 _ h3.2
    have hk0 : k = 0 := by
      rw [abs_lt] at h1 h2
      have h4 := abs_lt.1 h3.1
      have h5 : (k : ℝ) < 1 := by linarith
      have h6 : (-1 : ℝ) < k := by linarith
      have h7 : k < 1 := by exact_mod_cast h5
      have h8 : -1 < k := by exact_mod_cast h6
      omega
    rw [hk, hk0]
    have := hm τ hτ
    push_cast
    linarith
  · have hD' : ∀ᶠ τ in 𝓝[<] (2 * π), |D (c (Circle.exp τ))| < 1 / 2 ∧ IsAngle
      (phase (f (c (Circle.exp τ))) (unitNormal F h (c (Circle.exp τ))) *
        conj (phase (f (c (Circle.exp τ))) (-unitNormal F h (c (Circle.exp τ))))).re
      (phase (f (c (Circle.exp τ))) (unitNormal F h (c (Circle.exp τ))) *
        conj (phase (f (c (Circle.exp τ))) (-unitNormal F h (c (Circle.exp τ))))).im
      (D (c (Circle.exp τ))) := by
      have h1 : Tendsto (fun τ : ℝ => τ - 2 * π) (𝓝[<] (2 * π)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 : Continuous fun τ : ℝ => τ - 2 * π := by fun_prop
          have h3 := (h2.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
          rwa [sub_self] at h3
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact (sub_neg.2 hτ).ne
      filter_upwards [h1.eventually hD] with τ hτ
      rwa [Circle.exp_sub, Circle.exp_two_pi, div_one] at hτ
    have e1 : (A - B + m) / 2 = (A + σ * (2 * n + 1) - (B + σ * (2 * n' + 1)) + m) / 2 +
        σ * (n' - n) := by ring
    rw [e1]
    refine ((((hA'.sub hB').add_const (m : ℝ)).div_const 2).add_const _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.two_pi_pos, hF.stop, hG.stop, hD'] with τ hτ h1 h2 h3
    obtain ⟨k, hk⟩ := (key τ hτ).2.2 _ h3.2
    have hk0 : k = n' - n := by
      rw [abs_lt] at h1 h2
      have h4 := abs_lt.1 h3.1
      have h5 : (k - n' + n : ℝ) < 1 := by linarith
      have h6 : (-1 : ℝ) < k - n' + n := by linarith
      have h7 : k - n' + n < 1 := by exact_mod_cast h5
      have h8 : -1 < k - n' + n := by exact_mod_cast h6
      omega
    rw [hk, hk0]
    have := hm τ hτ
    push_cast
    linear_combination (-1 / 2) * this

end FurtherProofs.KuperbergFramed
