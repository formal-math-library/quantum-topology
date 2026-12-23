/-
The rotation and the twist along a circle which is slid over another one.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.CurveTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.ReplacedAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlideLift

/-!
# Rotation and twist of a slid circle

A strand of an upper circle runs down a line next to another upper circle. When it is pushed over
the disc of this circle, the rotation and the twist behind the strand grow by an integer, which the
second circle determines.

## Main results

* `isAngleOn_slideLift`: the rotation and the twist along a strand.
* `exists_slidRotation`: the rotation and the twist of the slid circle.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {G : ℂ → M}
  {b γ : Circle → M} {D : Set ℂ} {Λ : ℂ → ℝ → ℝ} {Ψ : ℂ → ℝ} {c : ℝ} {p y : ℝ → ℝ} {S : Set ℝ}

/-- **The rotation and the twist along a strand** which runs down the graph of the function `p`. -/
theorem isAngleOn_slideLift
    (hΛ : IsTurnLift (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ)))
      (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z Complex.I)) Λ D)
    (hΨ : IsAngleOn (fun z => (⟨frameGradient F h (G z) 1, frameGradient F h (G z) 2⟩ : ℂ)) Ψ D)
    (hG : ∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, ℂ) I G z)
    (hD : ∀ z : ℂ, z.im ∈ Ioo (-Real.log 5) 0 → z ∈ D) (hp : ContDiff ℝ 1 p)
    (hslit : ∀ y : ℝ, Complex.exp (-(c * Complex.I)) * ⟨p y, -y⟩ ∈ Complex.slitPlane)
    (hp2 : ∀ y : ℝ, 2 ≤ ‖(⟨p y, -y⟩ : ℂ)‖ ∧ |p y| ≤ 2)
    (hb : MDifferentiable 𝓘(ℝ, ℝ) I fun s : ℝ => b (Circle.exp s))
    (hy : ∀ τ ∈ S, |y τ| ≤ 4 ∧ DifferentiableAt ℝ y τ ∧ 0 < deriv y τ)
    (hby : ∀ τ ∈ S, ∀ᶠ τ' in 𝓝 τ, G (slideLift c p (y τ')) = b (Circle.exp τ')) :
    IsAngleOn (fun τ => turnVector F h (b (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => b (Circle.exp s)) τ (1 : ℝ)))
      (fun τ => Λ (slideLift c p (y τ)) (slideTurn c p (y τ))) S ∧
    IsAngleOn (fun τ => (⟨frameGradient F h (b (Circle.exp τ)) 1,
        frameGradient F h (b (Circle.exp τ)) 2⟩ : ℂ)) (fun τ => Ψ (slideLift c p (y τ))) S := by
  have hyc : ContinuousOn y S := fun τ hτ => (hy τ hτ).2.1.continuousAt.continuousWithinAt
  have hpd : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hzc : Continuous (slideLift c p) := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨ρ, -, h1⟩ := hasDerivAt_slideLift (hpd y) (hslit y)
    exact h1.continuousAt
  have hmaps : MapsTo (fun τ => slideLift c p (y τ)) S D := fun τ hτ =>
    hD _ (slideLift_im_mem (hp2 _).1 (hp2 _).2 (hy τ hτ).1)
  have hturn : Continuous (slideTurn c p) := by
    have h1 := Real.continuous_arctan.comp (hp.continuous_deriv le_rfl)
    exact (continuous_const.add (h1.div_const _)).sub
      ((Complex.continuous_re.comp hzc).div_const _)
  refine ⟨hΛ.isAngleOn_velocity (s := id) hmaps (hturn.comp_continuousOn hyc) hG hb
    fun τ hτ => ⟨hby τ hτ, ?_⟩, ?_⟩
  · obtain ⟨ρ, hρ, h1⟩ := hasDerivAt_slideLift (hpd (y τ)) (hslit (y τ))
    refine ⟨1, deriv y τ * ρ, one_ne_zero, mul_pos (hy τ hτ).2.2 hρ, hasDerivAt_id τ, ?_⟩
    refine (h1.scomp τ (hy τ hτ).2.1.hasDerivAt).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    ring
  · refine (hΨ.comp (hzc.comp_continuousOn hyc) hmaps).congr fun τ hτ => ?_
    rw [← (hby τ hτ).self_of_nhds]
    rfl

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **The rotation and the twist of an upper circle `b` which is slid over another one.** The slid
circle is `γ`, and a turn around the second circle changes the angles by `k + 1` and `k`. -/
theorem exists_slidRotation
    (hΛ : IsTurnLift (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ)))
      (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z Complex.I)) Λ D)
    (hΨ : IsAngleOn (fun z => (⟨frameGradient F h (G z) 1, frameGradient F h (G z) 2⟩ : ℂ)) Ψ D)
    (hG : ∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, ℂ) I G z)
    (hD : ∀ z : ℂ, z.im ∈ Ioo (-Real.log 5) 0 → z ∈ D) {k : ℤ}
    (hper : ∀ z : ℂ, z.im ∈ Ioo (-Real.log 5) 0 →
      (∀ φ, Λ (z + (2 * π : ℝ)) φ = Λ z φ + (k + 1)) ∧ Ψ (z + (2 * π : ℝ)) = Ψ z + k)
    {θ ψ₀ τ₀ τ₁ : ℝ} {ϑ ψ : ℝ → ℝ} (hb : IsUpperCircle o F h b θ ϑ ψ ψ₀)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => γ (Circle.exp s)) (h₀ : 0 < τ₀) (h₀₁ : τ₀ < τ₁)
    (h₁ : τ₁ < 2 * π) (hy₀ : y τ₀ = -4) (hy₁ : y τ₁ = 4)
    (hy : ∀ τ ∈ Icc τ₀ τ₁, DifferentiableAt ℝ y τ ∧ 0 < deriv y τ)
    (hyb : ∀ᶠ τ in 𝓝ˢ (Icc τ₀ τ₁), G (slideLift 0 (fun _ => 2) (y τ)) = b (Circle.exp τ) ∧
      G (slideLift π slideProfile (y τ)) = γ (Circle.exp τ))
    (hout : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo τ₀ τ₁ →
      (fun s : ℝ => γ (Circle.exp s)) =ᶠ[𝓝 τ] fun s => b (Circle.exp s)) :
    ∃ (ϑ' ψ' : ℝ → ℝ) (K K' : ℤ), IsUpperCircle o F h γ (θ + k) ϑ' ψ' ψ₀ ∧
      (∀ τ ≤ τ₀, ϑ' τ = ϑ τ ∧ ψ' τ = ψ τ) ∧ (∀ τ, τ₁ ≤ τ → ϑ' τ = ϑ τ + k ∧ ψ' τ = ψ τ + k) ∧
      ∀ τ ∈ Icc τ₀ τ₁,
        ϑ' τ = Λ (slideLift π slideProfile (y τ)) (slideTurn π slideProfile (y τ)) + K ∧
          ψ' τ = Ψ (slideLift π slideProfile (y τ)) + K' := by
  obtain ⟨⟨hbs, hϑc, hψc, hang, hϑ0, hϑ1, hψ0, hψ1, hψ₀, hN1, hN2, hN0⟩, ⟨n, hn⟩, χ, hχ, hχ0⟩ := hb
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hbase : γ 1 = b 1 := by
    have h1 := (hout 0 ⟨le_rfl, hπ.le⟩ fun h => h.1.not_gt h₀).eq_of_nhds
    simpa using h1
  -- the height of the strand
  have hymono : StrictMonoOn y (Icc τ₀ τ₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun τ hτ => (hy τ hτ).1.continuousAt.continuousWithinAt) fun τ hτ =>
      (hy τ (interior_subset hτ)).2
  have hy4 : ∀ τ ∈ Icc τ₀ τ₁, |y τ| ≤ 4 := fun τ hτ => abs_le.2
    ⟨hy₀ ▸ hymono.monotoneOn (left_mem_Icc.2 h₀₁.le) hτ hτ.1,
      hy₁ ▸ hymono.monotoneOn hτ (right_mem_Icc.2 h₀₁.le) hτ.2⟩
  have hyb' := eventually_nhdsSet_iff_forall.1 hyb
  have hup : ∀ τ ∈ Icc τ₀ τ₁, |y τ| ≤ 4 ∧ DifferentiableAt ℝ y τ ∧ 0 < deriv y τ := fun τ hτ =>
    ⟨hy4 τ hτ, hy τ hτ⟩
  -- the angles along the two strands
  obtain ⟨hA, hB⟩ := isAngleOn_slideLift hΛ hΨ hG hD contDiff_const line_mem_slitPlane
    (fun y => ⟨by simpa using Complex.abs_re_le_norm ⟨2, -y⟩, by norm_num⟩)
    (hbs.mdifferentiable (by simp)) hup fun τ hτ => (hyb' τ hτ).mono fun _ h => h.1
  obtain ⟨hA', hB'⟩ := isAngleOn_slideLift hΛ hΨ hG hD (contDiff_slideProfile.of_le (by simp))
    slidLine_mem_slitPlane (fun y => ⟨by
      rw [← slideProfile_neg]
      exact two_le_norm_slideProfile (-y), abs_le.2 (slideProfile_mem y)⟩)
    (hγ.mdifferentiable (by simp)) hup fun τ hτ => (hyb' τ hτ).mono fun _ h => h.2
  -- the functions outside the strand
  have hww : ∀ τ ∈ Ioo 0 (2 * π), τ ∉ Ioo τ₀ τ₁ →
      turnVector F h (γ (Circle.exp τ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (Circle.exp s)) τ (1 : ℝ)) =
        turnVector F h (b (Circle.exp τ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => b (Circle.exp s)) τ (1 : ℝ)) ∧
      (⟨frameGradient F h (γ (Circle.exp τ)) 1, frameGradient F h (γ (Circle.exp τ)) 2⟩ : ℂ) =
        ⟨frameGradient F h (b (Circle.exp τ)) 1, frameGradient F h (b (Circle.exp τ)) 2⟩ := by
    intro τ hτ hτ'
    have h1 := hout τ (Ioo_subset_Icc_self hτ) hτ'
    have h2 : frameVelocity F γ τ = frameVelocity F b τ := frameVelocity_congr h1 rfl
    have h3 : γ (Circle.exp τ) = b (Circle.exp τ) := h1.eq_of_nhds
    refine ⟨Complex.ext ?_ ?_, by rw [h3]⟩
    · show frameVelocity F γ τ 0 * _ = frameVelocity F b τ 0 * _
      rw [h2, h3]
    · show frameVelocity F γ τ 1 * _ - frameVelocity F γ τ 2 * _ =
        frameVelocity F b τ 1 * _ - frameVelocity F b τ 2 * _
      rw [h2, h3]
  -- the ends of the strand
  have h3 : (-4 : ℝ) ≤ -3 ∧ (3 : ℝ) ≤ 4 := by norm_num
  have hend : (slideLift 0 (fun _ => 2) 4).im ∈ Ioo (-Real.log 5) 0 := slideLift_im_mem
    (by simpa using Complex.abs_re_le_norm ⟨2, -4⟩) (by norm_num) (by norm_num)
  obtain ⟨hper1, hper2⟩ := hper _ hend
  obtain ⟨ϑ', K, hϑ', hϑ1', hϑ2', hϑ3'⟩ := IsAngleOn.exists_replaced (k := k)
    ⟨hϑc, fun τ hτ => isAngle_turnVector_velocity.2 (hang τ hτ).1⟩ h₀ h₀₁ h₁
    (fun τ hτ h => (hww τ hτ h).1) hA hA'
    (by rw [hy₀, (slideLift_before h3.1).1, (slideLift_before h3.1).2]) (by
      have h4 := hΛ.add_half _ (hD _ hend) (slideTurn 0 (fun _ => 2) 4 - 1)
      have h5 := hΛ.add_half _ (hD _ hend) (slideTurn 0 (fun _ => 2) 4 - 1 + 1 / 2)
      rw [show slideTurn 0 (fun _ => 2) 4 - 1 + 1 / 2 + 1 / 2 = slideTurn 0 (fun _ => 2) 4 by ring]
        at h5
      rw [hy₁, (slideLift_behind h3.2).1, (slideLift_behind h3.2).2, hper1]
      linarith)
  obtain ⟨ψ', K', hψ', hψ1', hψ2', hψ3'⟩ := IsAngleOn.exists_replaced (k := k)
    ⟨hψc, fun τ hτ => (hang τ hτ).2⟩ h₀ h₀₁ h₁ (fun τ hτ h => (hww τ hτ h).2) hB hB'
    (by rw [hy₀, (slideLift_before h3.1).1]) (by rw [hy₁, (slideLift_behind h3.2).1, hper2])
  -- the ends of the circle
  have hlow : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ τ₀ := by
    filter_upwards [Ioo_mem_nhdsGT h₀] with τ hτ
    exact hτ.2.le
  have hupp : ∀ᶠ τ : ℝ in 𝓝[<] (2 * π), τ₁ ≤ τ := by
    filter_upwards [Ioo_mem_nhdsLT h₁] with τ hτ
    exact hτ.1.le
  refine ⟨ϑ', ψ', K, K', ⟨⟨hγ, hϑ'.continuousOn, hψ'.continuousOn, fun τ hτ =>
      ⟨isAngle_turnVector_velocity.1 (hϑ'.isAngle τ hτ), hψ'.isAngle τ hτ⟩,
      hϑ0.congr' (hlow.mono fun τ hτ => (hϑ1' τ hτ).symm),
      (hϑ1.add_const (k : ℝ)).congr' (hupp.mono fun τ hτ => (hϑ2' τ hτ).symm),
      hψ0.congr' (hlow.mono fun τ hτ => (hψ1' τ hτ).symm), ?_, hψ₀, hbase.symm ▸ hN1,
      hbase.symm ▸ hN2, hbase.symm ▸ hN0⟩, ⟨n + k, ?_⟩, χ, hχ, hχ0.trans hbase.symm⟩,
    fun τ hτ => ⟨hϑ1' τ hτ, hψ1' τ hτ⟩, fun τ hτ => ⟨hϑ2' τ hτ, hψ2' τ hτ⟩,
    fun τ hτ => ⟨hϑ3' τ hτ, hψ3' τ hτ⟩⟩
  · rw [show ψ₀ + 1 * (θ + k) = ψ₀ + 1 * θ + k by ring]
    exact (hψ1.add_const (k : ℝ)).congr' (hupp.mono fun τ hτ => (hψ2' τ hτ).symm)
  · rw [hn]
    push_cast
    ring

end FurtherProofs.KuperbergFramed
