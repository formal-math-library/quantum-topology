/-
Rotations and twists of a framing along the members of a family of circles.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CombingTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan

/-!
# Rotations along a moving circle

A circle moves on the Heegaard surface while a framing stays. As long as it does not move near its
base point and meets no other zeros of the combing, its rotation and its twist move continuously and
keep their limits at the base point.

## Main results

* `exists_moving_rotation`: the rotations and twists of the members of a family of circles.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P → Circle → M}
  {G : P × ℝ → M} {U : Set P}

omit [IsManifold I ∞ M] in
/-- The velocity of a member of a family of circles. -/
theorem frameVelocity_eq_frameImage (hG : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ G)
    (hc : ∀ p τ, c p (Circle.exp τ) = G (p, τ)) (p : P) (τ : ℝ) :
    frameVelocity F (c p) τ = frameImage F G (0, 1) (p, τ) :=
  frameVelocity_eq_frameImage_of_eventuallyEq (q := fun s => (p, s)) hG
    ((hasDerivAt_const τ p).prodMk (hasDerivAt_id τ)) (.of_forall fun s => hc p s)

/-- A continuous angle of a field on `U × J`, which near one end of the interval `J` does not depend
on the member of the family, does not depend on it there. -/
theorem angle_eq_of_field_eq {f : P × ℝ → ℂ} {a : P × ℝ → ℝ} {J J' : Set ℝ} (hU : Convex ℝ U)
    (hJ' : J' ⊆ J) (hJc : IsPreconnected J') (ha : ContinuousOn a (U ×ˢ J))
    (haf : ∀ x ∈ U ×ˢ J, IsAngle (f x).re (f x).im (a x)) {p₀ : P} (hp₀ : p₀ ∈ U)
    (hf : ∀ p ∈ U, ∀ τ ∈ J', f (p, τ) = f (p₀, τ)) {p : P} (hp : p ∈ U) {τ : ℝ} (hτ : τ ∈ J') :
    a (p, τ) = a (p₀, τ) := by
  have hsub : U ×ˢ J' ⊆ U ×ˢ J := prod_mono_right hJ'
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add (Q := U ×ˢ J') (hU.isPreconnected.prod hJc)
    (f := fun x => (f x).re) (g := fun x => (f x).im) (b := fun x => a (p₀, x.2)) (ha.mono hsub)
    (ha.comp (continuousOn_const.prodMk continuousOn_snd) fun x hx => ⟨hp₀, hJ' hx.2⟩)
    (fun x hx => haf x (hsub hx)) fun x hx => by
      rw [show f x = f (p₀, x.2) from hf x.1 hx.1 x.2 hx.2]
      exact haf (p₀, x.2) ⟨hp₀, hJ' hx.2⟩
  have h1 := hm (p₀, τ) ⟨hp₀, hτ⟩
  have h2 := hm (p, τ) ⟨hp, hτ⟩
  dsimp only at h1 h2
  linarith

/-- **Rotations and twists along a moving circle.** The circles `c p` on the surface `h = 0`, for
`p` in an open convex set `U`, are the same near their base point and meet no other zeros of the
combing. Then the rotation and the twist of one of them extend to continuous families with the same
limits at the base point. -/
theorem exists_moving_rotation (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hG : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ G) (hc : ∀ p τ, c p (Circle.exp τ) = G (p, τ))
    (h0 : ∀ x, h (G x) = 0) (hU : Convex ℝ U) (hUo : IsOpen U)
    (hv : ∀ p ∈ U, ∀ τ ∈ Ioo 0 (2 * π), frameVelocity F (c p) τ ≠ 0)
    (hz : ∀ p ∈ U, ∀ τ ∈ Ioo 0 (2 * π), ¬IsCombingZero F h (G (p, τ))) {ε : ℝ} (hε : 0 < ε)
    {p₀ : P} (hp₀ : p₀ ∈ U) (hfix : ∀ p ∈ U, ∀ τ, |τ| < ε → G (p, τ) = G (p₀, τ)) {σ θ ψ₀ : ℝ}
    {ϑ ψ : ℝ → ℝ} (hrot : IsCircleRotation F h (c p₀) σ ϑ ψ θ ψ₀) :
    ∃ Ω Ψ : P × ℝ → ℝ, ContinuousOn Ω (U ×ˢ Ioo 0 (2 * π)) ∧
      ContinuousOn Ψ (U ×ˢ Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π), Ω (p₀, τ) = ϑ τ ∧ Ψ (p₀, τ) = ψ τ) ∧
      ∀ p ∈ U, IsCircleRotation F h (c p) σ (fun τ => Ω (p, τ)) (fun τ => Ψ (p, τ)) θ ψ₀ := by
  obtain ⟨-, hϑ, hψ, hang, hϑ0, hϑ1, hψ0, hψ1, hψz, hb1, hb2, hb3⟩ := hrot
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hD : Convex ℝ (U ×ˢ Ioo 0 (2 * π)) := hU.prod (convex_Ioo _ _)
  have hDo : IsOpen (U ×ˢ Ioo 0 (2 * π)) := hUo.prod isOpen_Ioo
  -- the two fields
  set f : P × ℝ → ℂ := fun x => combingTurn F h (G x) (frameImage F G (0, 1) x) with hf
  set g : P × ℝ → ℂ := fun x => ⟨frameGradient F h (G x) 1, frameGradient F h (G x) 2⟩ with hg
  have hfc : Continuous f := continuous_combingTurn_frameImage hF hh hG _
  have hgc : Continuous g := continuous_complex_mk ((continuous_frameGradient hF hh 1).comp
    hG.continuous) ((continuous_frameGradient hF hh 2).comp hG.continuous)
  have hf0 : ∀ x ∈ U ×ˢ Ioo 0 (2 * π), f x ≠ 0 := fun x hx => combingTurn_ne_zero
    (by rw [← frameVelocity_eq_frameImage hG hc x.1 x.2]; exact hv x.1 hx.1 x.2 hx.2)
    (sum_frameImage_mul_frameGradient hh hG h0 _ x) (hz x.1 hx.1 x.2 hx.2)
  have hg0 : ∀ x ∈ U ×ˢ Ioo 0 (2 * π), g x ≠ 0 := fun x hx h1 =>
    hz x.1 hx.1 x.2 hx.2 ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
  have hangf : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (f (p₀, τ)).re (f (p₀, τ)).im (ϑ τ) := fun τ hτ => by
    have h1 := (hang τ hτ).1
    rw [frameVelocity_eq_frameImage hG hc, hc] at h1
    exact h1
  have hangg : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (g (p₀, τ)).re (g (p₀, τ)).im (ψ τ) := fun τ hτ => by
    have h1 := (hang τ hτ).2
    rw [hc] at h1
    exact h1
  obtain ⟨Ω, hΩ, hΩf, hΩ0⟩ := exists_continuousOn_isAngle hD hDo hfc.continuousOn hf0
    (x₀ := (p₀, π)) ⟨hp₀, hπ⟩ (hangf π hπ)
  obtain ⟨Ψ, hΨ, hΨg, hΨ0⟩ := exists_continuousOn_isAngle hD hDo hgc.continuousOn hg0
    (x₀ := (p₀, π)) ⟨hp₀, hπ⟩ (hangg π hπ)
  have hline : ∀ {φ : P × ℝ → ℝ}, ContinuousOn φ (U ×ˢ Ioo 0 (2 * π)) → ∀ p ∈ U,
      ContinuousOn (fun τ => φ (p, τ)) (Ioo 0 (2 * π)) := fun hφ p hp =>
    hφ.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hp, hτ⟩
  have hstart : ∀ {f : P × ℝ → ℂ} {φ : P × ℝ → ℝ} {φ₀ : ℝ → ℝ},
      ContinuousOn φ (U ×ˢ Ioo 0 (2 * π)) → ContinuousOn φ₀ (Ioo 0 (2 * π)) →
      (∀ x ∈ U ×ˢ Ioo 0 (2 * π), IsAngle (f x).re (f x).im (φ x)) →
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle (f (p₀, τ)).re (f (p₀, τ)).im (φ₀ τ)) → φ (p₀, π) = φ₀ π →
      ∀ τ ∈ Ioo 0 (2 * π), φ (p₀, τ) = φ₀ τ := fun {f φ φ₀} hφ hφ₀ hφf hφ₀f h1 τ hτ => by
    obtain ⟨m, hm⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline hφ p₀ hp₀) hφ₀
      (fun τ hτ => hφf (p₀, τ) ⟨hp₀, hτ⟩) hφ₀f
    have h2 := hm π hπ
    have h3 := hm τ hτ
    linarith
  have hΩ₀ := hstart hΩ hϑ hΩf hangf hΩ0
  have hΨ₀ := hstart hΨ hψ hΨg hangg hΨ0
  -- near the base point
  set δ := min ε (2 * π) with hδ
  have hδ0 : 0 < δ := lt_min hε Real.two_pi_pos
  have hper : ∀ p τ, G (p, τ) = G (p, τ - 2 * π) := fun p τ => by
    rw [← hc, ← hc, Circle.exp_sub, Circle.exp_two_pi, div_one]
  have hnear : ∀ {J : Set ℝ}, IsOpen J → (∀ τ ∈ J, |τ| < ε ∨ |τ - 2 * π| < ε) → ∀ p ∈ U, ∀ τ ∈ J,
      f (p, τ) = f (p₀, τ) ∧ g (p, τ) = g (p₀, τ) := fun {J} hJ hJε p hp τ hτ => by
    have h1 : ∀ s ∈ J, G (p, s) = G (p₀, s) := fun s hs => by
      rcases hJε s hs with h1 | h1
      · exact hfix p hp s h1
      · rw [hper, hper p₀, hfix p hp _ h1]
    have h2 : frameVelocity F (c p) τ = frameVelocity F (c p₀) τ :=
      frameVelocity_congr ((hJ.eventually_mem hτ).mono fun s hs => by
        beta_reduce
        rw [hc, hc, h1 s hs]) rfl
    simp only [hf, hg, ← frameVelocity_eq_frameImage hG hc, h1 τ hτ, h2, and_self]
  have h1 : Ioo 0 δ ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo_right (min_le_right _ _)
  have h2 : Ioo (2 * π - δ) (2 * π) ⊆ Ioo 0 (2 * π) :=
    Ioo_subset_Ioo_left (by linarith [min_le_right ε (2 * π)])
  have hn1 := hnear (J := Ioo 0 δ) isOpen_Ioo fun τ hτ =>
    .inl ((abs_of_pos hτ.1).trans_lt (hτ.2.trans_le (min_le_left _ _)))
  have hn2 := hnear (J := Ioo (2 * π - δ) (2 * π)) isOpen_Ioo fun τ hτ =>
    .inr (by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.1, min_le_left ε (2 * π)])
  have hm1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ0
  have hm2 : ∀ᶠ τ in 𝓝[<] (2 * π), τ ∈ Ioo (2 * π - δ) (2 * π) := Ioo_mem_nhdsLT (by linarith)
  refine ⟨Ω, Ψ, hΩ, hΨ, fun τ hτ => ⟨hΩ₀ τ hτ, hΨ₀ τ hτ⟩, fun p hp => ⟨?_, hline hΩ p hp,
    hline hΨ p hp, fun τ hτ => ?_, ?_, ?_, ?_, ?_, hψz, ?_⟩⟩
  · rw [show (fun s : ℝ => c p (Circle.exp s)) = G ∘ fun s => (p, s) from funext fun s => hc p s]
    exact hG.comp (contDiff_const.prodMk contDiff_id).contMDiff
  · have h3 := hΩf (p, τ) ⟨hp, hτ⟩
    have h4 := hΨg (p, τ) ⟨hp, hτ⟩
    rw [hc, frameVelocity_eq_frameImage hG hc]
    exact ⟨h3, h4⟩
  · exact hϑ0.congr' (hm1.mono fun τ hτ => (hΩ₀ τ (h1 hτ)).symm.trans (angle_eq_of_field_eq hU h1
      isPreconnected_Ioo hΩ hΩf hp₀ (fun p hp τ hτ => (hn1 p hp τ hτ).1) hp hτ).symm)
  · exact hϑ1.congr' (hm2.mono fun τ hτ => (hΩ₀ τ (h2 hτ)).symm.trans (angle_eq_of_field_eq hU h2
      isPreconnected_Ioo hΩ hΩf hp₀ (fun p hp τ hτ => (hn2 p hp τ hτ).1) hp hτ).symm)
  · exact hψ0.congr' (hm1.mono fun τ hτ => (hΨ₀ τ (h1 hτ)).symm.trans (angle_eq_of_field_eq hU h1
      isPreconnected_Ioo hΨ hΨg hp₀ (fun p hp τ hτ => (hn1 p hp τ hτ).2) hp hτ).symm)
  · exact hψ1.congr' (hm2.mono fun τ hτ => (hΨ₀ τ (h2 hτ)).symm.trans (angle_eq_of_field_eq hU h2
      isPreconnected_Ioo hΨ hΨg hp₀ (fun p hp τ hτ => (hn2 p hp τ hτ).2) hp hτ).symm)
  · have h3 : c p 1 = c p₀ 1 := by
      rw [← Circle.exp_zero, hc, hc]
      exact hfix p hp 0 (by simpa using hε)
    rw [h3]
    exact ⟨hb1, hb2, hb3⟩

end FurtherProofs.KuperbergFramed
