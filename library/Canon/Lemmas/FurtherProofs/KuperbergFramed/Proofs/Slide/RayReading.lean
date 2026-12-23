/-
The rotation and the twist along a ray.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ArcParameter
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.CurveTurn

/-!
# Rotation and twist along a ray

A lower circle runs along a ray of a ring in the surface. In logarithmic coordinates the ray is a
vertical line, and its rotation is an angle of the vertical direction.

## Main results

* `exists_rayReading`: the parameter, the rotation and the twist along the ray.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {G : ℂ → M}
  {a : Circle → M} {D : Set ℂ} {Λ : ℂ → ℝ → ℝ} {Ψ : ℂ → ℝ}

/-- The velocity of a ray in logarithmic coordinates. -/
theorem hasDerivAt_sub_I_mul_log (u : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => (u - Complex.I * Real.log r : ℂ)) (-Complex.I * (r⁻¹ : ℝ)) r := by
  simpa using ((Real.hasDerivAt_log hr.ne').ofReal_comp.const_mul Complex.I).const_sub (u : ℂ)

/-- **The rotation and the twist along a ray** of a lower circle, outwards if `ε = 1`. -/
theorem exists_rayReading
    (hΛ : IsTurnLift (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ)))
      (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) I G z Complex.I)) Λ D)
    (hΨ : IsAngleOn (fun z => (⟨frameGradient F h (G z) 1, frameGradient F h (G z) 2⟩ : ℂ)) Ψ D)
    (hG : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ G z ∧ Function.Injective (mfderiv 𝓘(ℝ, ℂ) I G z))
    (hab : IsBasedCircle I a) {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ} (ha : IsLowerCircle o F h a θ ϑ ψ ψ₀)
    {u r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hray : ∀ r ∈ Ioo r₀ r₁, (u - Complex.I * Real.log r : ℂ) ∈ D ∧
      G (u - Complex.I * Real.log r) ∈ range a ∧ G (u - Complex.I * Real.log r) ≠ a 1)
    (hinj : InjOn (fun r : ℝ => G (u - Complex.I * Real.log r)) (Ioo r₀ r₁)) :
    ∃ (s : ℝ → ℝ) (ε : ℝ) (L L' : ℤ), (ε = 1 ∨ ε = -1) ∧ ContinuousOn s (Ioo r₀ r₁) ∧
      StrictMonoOn (fun r => ε * s r) (Ioo r₀ r₁) ∧ ∀ r ∈ Ioo r₀ r₁, s r ∈ Ioo 0 (2 * π) ∧
        a (Circle.exp (s r)) = G (u - Complex.I * Real.log r) ∧
        ϑ (s r) = Λ (u - Complex.I * Real.log r) (-ε / 4) + L ∧
        ψ (s r) = Ψ (u - Complex.I * Real.log r) + L' := by
  have hpos : ∀ r ∈ Ioo r₀ r₁, 0 < r := fun r h => hr₀.trans h.1
  have hd := fun r h => hasDerivAt_sub_I_mul_log u (hpos r h)
  have hδ : ∀ r ∈ Ioo r₀ r₁,
      ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => G (u - Complex.I * Real.log r)) r ∧
      mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => G (u - Complex.I * Real.log r)) r (1 : ℝ) ≠ 0 := fun r h => by
    obtain ⟨h1, h2⟩ := hG _ (hray r h).1
    have h3 : ContDiffAt ℝ ∞ (fun r : ℝ => (u - Complex.I * Real.log r : ℂ)) r :=
      contDiffAt_const.sub (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp r (Real.contDiffAt_log.2 (hpos r h).ne')))
    refine ⟨h1.comp r h3.contMDiffAt, fun h0 => ?_⟩
    have h4 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp r
      (hasMFDerivAt_iff_hasFDerivAt.2 (hd r h).hasFDerivAt)
    have h5 : (-Complex.I * (r⁻¹ : ℝ) : ℂ) = 0 := by
      refine h2 (Eq.trans ?_ (map_zero _).symm)
      refine Eq.trans ?_ ((congrArg (fun L => L (1 : ℝ)) h4.mfderiv).symm.trans h0)
      exact congrArg (mfderiv 𝓘(ℝ, ℂ) I G (u - Complex.I * Real.log r)) (one_smul ℝ _).symm
    simp [(hpos r h).ne'] at h5
  obtain ⟨s, ε, hε, hs⟩ := hab.exists_arcParameter hr
    (fun r h => ⟨(hδ r h).1, (hδ r h).2, (hray r h).2⟩) hinj
  have hsd : ∀ r ∈ Ioo r₀ r₁, DifferentiableAt ℝ s r := fun r h =>
    (hs r h).2.2.1.differentiableAt (by simp)
  have hsc : ContinuousOn s (Ioo r₀ r₁) := fun r h => (hsd r h).continuousAt.continuousWithinAt
  have hmaps : MapsTo s (Ioo r₀ r₁) (Ioo 0 (2 * π)) := fun r h => (hs r h).1
  obtain ⟨has, hϑc, hψc, hang, -⟩ := ha.1
  have hϑ : IsAngleOn (fun τ => turnVector F h (a (Circle.exp τ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => a (Circle.exp s)) τ (1 : ℝ))) ϑ (Ioo 0 (2 * π)) :=
    ⟨hϑc, fun τ hτ => isAngle_turnVector_velocity.2 (hang τ hτ).1⟩
  have hψ : IsAngleOn (fun τ => (⟨frameGradient F h (a (Circle.exp τ)) 1,
      frameGradient F h (a (Circle.exp τ)) 2⟩ : ℂ)) ψ (Ioo 0 (2 * π)) :=
    ⟨hψc, fun τ hτ => (hang τ hτ).2⟩
  have hζ : ContinuousOn (fun r : ℝ => (u - Complex.I * Real.log r : ℂ)) (Ioo r₀ r₁) :=
    fun r h => (hd r h).continuousAt.continuousWithinAt
  have hI : -Complex.I = ε * Complex.exp ((2 * π * (-ε / 4) : ℝ) * Complex.I) := by
    have h1 : 2 * π * (-ε / 4) = -(ε * (π / 2)) := by ring
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h1]
      rcases hε with rfl | rfl <;> simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h1]
      rcases hε with rfl | rfl <;> simp
  have h1 := hΛ.isAngleOn_velocity (c := a) (s := s) (φ := fun _ => -ε / 4)
    (fun r h => (hray r h).1) continuousOn_const
    (fun z hz => (hG z hz).1.mdifferentiableAt (by simp)) (has.mdifferentiable (by simp))
    fun r h => ⟨by
      filter_upwards [isOpen_Ioo.mem_nhds h] with r' h'
      exact (hs r' h').2.1.symm, by
      have h2 := (hs r h).2.2.2
      have h3 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      refine ⟨deriv s r, (ε * deriv s r * r)⁻¹, right_ne_zero_of_mul h2.ne',
        inv_pos.2 (mul_pos h2 (hpos r h)), (hsd r h).hasDerivAt, (hd r h).congr_deriv ?_⟩
      have h4 : ε * r⁻¹ = deriv s r * (ε * deriv s r * r)⁻¹ := by
        have h5 := (hpos r h).ne'
        have h6 := right_ne_zero_of_mul h2.ne'
        have h7 := left_ne_zero_of_mul h2.ne'
        field_simp
        linarith
      have h5 := congrArg (fun x : ℝ => (x : ℂ)) h4
      simp only [Complex.ofReal_mul] at h5
      rw [hI]
      linear_combination Complex.exp ((2 * π * (-ε / 4) : ℝ) * Complex.I) * h5⟩
  obtain ⟨L, hL⟩ := h1.exists_int (hϑ.comp hsc hmaps) isPreconnected_Ioo
  obtain ⟨L', hL'⟩ := ((hΨ.comp hζ fun r h => (hray r h).1).congr fun r h => by
    rw [(hs r h).2.1]).exists_int (hψ.comp hsc hmaps) isPreconnected_Ioo
  refine ⟨s, ε, L, L', hε, hsc, ?_, fun r h => ⟨(hs r h).1, (hs r h).2.1, hL r h, hL' r h⟩⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_const.mul hsc) fun r h => ?_
  rw [interior_Ioo] at h
  rw [deriv_const_mul_field]
  exact (hs r h).2.2.2

end FurtherProofs.KuperbergFramed
