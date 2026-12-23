/-
Rotations and twists of a framing in a band around a circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CombingTurn

/-!
# Rotations in a band

A circle on the Heegaard surface is the core of a band, and the combing has no zeros in the band off
the segment through the base point. Then the rotation and the twist of the framing along the circle
extend to the band, and the angle of another curve in the band against the combing tells at which
angle the curve crosses the circles of the band.

## Main results

* `exists_strip_rotation`: the rotation and the twist in the band.
* `isAngle_sub_of_band`: the angle from the circles of the band to another curve.
* `exists_pos_mul_im_bandSlope`: the band lies on one side of its circles.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {Q : ℝ × ℝ → M} {a : Circle → M} {c : ℝ}

omit [IsManifold I ∞ M] in
/-- The velocity of the core of a band. -/
theorem frameVelocity_core (hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Q)
    (ha : ∀ τ : ℝ, a (Circle.exp τ) = Q (c + τ / (2 * π), 0)) (τ : ℝ) :
    frameVelocity F a τ = (2 * π)⁻¹ • frameImage F Q (1, 0) (c + τ / (2 * π), 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (c + s / (2 * π), (0 : ℝ))) ((2 * π)⁻¹ • (1, 0)) τ := by
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const τ 0)
    simpa using ((hasDerivAt_id τ).div_const (2 * π)).const_add c
  rw [frameVelocity_eq_frameImage_of_eventuallyEq hQ h1 (.of_forall fun s => ha s), frameImage_smul]

/-- **Rotation and twist in a band.** The circle `a` is the core of the band `Q`, read from the
angle `c` on, and the combing has no zeros in the band off the segment over `c`. Then the rotation
and the twist along `a` extend to the rest of the band. -/
theorem exists_strip_rotation (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Q) (h0 : ∀ x, h (Q x) = 0)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x))
    (ha : ∀ τ : ℝ, a (Circle.exp τ) = Q (c + τ / (2 * π), 0))
    (hz : ∀ x ∈ Ioo c (c + 1) ×ˢ (univ : Set ℝ), ¬IsCombingZero F h (Q x)) {σ θ ψ₀ : ℝ}
    {ϑ ψ : ℝ → ℝ} (hrot : IsCircleRotation F h a σ ϑ ψ θ ψ₀) :
    ∃ Λ Ψ : ℝ × ℝ → ℝ, ContinuousOn Λ (Ioo c (c + 1) ×ˢ univ) ∧
      ContinuousOn Ψ (Ioo c (c + 1) ×ˢ univ) ∧
      (∀ τ ∈ Ioo 0 (2 * π), Λ (c + τ / (2 * π), 0) = ϑ τ ∧ Ψ (c + τ / (2 * π), 0) = ψ τ) ∧
      ∀ x ∈ Ioo c (c + 1) ×ˢ univ,
        IsAngle (combingTurn F h (Q x) (frameImage F Q (1, 0) x)).re
          (combingTurn F h (Q x) (frameImage F Q (1, 0) x)).im (Λ x) ∧
        IsAngle (frameGradient F h (Q x) 1) (frameGradient F h (Q x) 2) (Ψ x) := by
  obtain ⟨-, hϑ, hψ, hang, -⟩ := hrot
  have h2π := Real.two_pi_pos
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  set D : Set (ℝ × ℝ) := Ioo c (c + 1) ×ˢ univ with hDdef
  have hD : Convex ℝ D := (convex_Ioo _ _).prod convex_univ
  have hDo : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hmem : ∀ τ ∈ Ioo 0 (2 * π), ((c + τ / (2 * π), 0) : ℝ × ℝ) ∈ D := fun τ hτ =>
    ⟨⟨by linarith [div_pos hτ.1 h2π], by linarith [(div_lt_one h2π).2 hτ.2]⟩, mem_univ _⟩
  -- the two fields
  set f : ℝ × ℝ → ℂ := fun x => combingTurn F h (Q x) (frameImage F Q (1, 0) x) with hf
  set g : ℝ × ℝ → ℂ := fun x => ⟨frameGradient F h (Q x) 1, frameGradient F h (Q x) 2⟩ with hg
  have hfc : Continuous f := continuous_combingTurn_frameImage hF hh hQ _
  have hgc : Continuous g := continuous_complex_mk ((continuous_frameGradient hF hh 1).comp
    hQ.continuous) ((continuous_frameGradient hF hh 2).comp hQ.continuous)
  have hne : ∀ x, frameImage F Q (1, 0) x ≠ 0 := fun x h1 => by
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x ((1, 0) : ℝ × ℝ) = 0 :=
      (F (Q x)).symm.map_eq_zero_iff.1 h1
    have h3 := hinj x (h2.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x)).symm)
    exact one_ne_zero (congrArg Prod.fst h3 : (1 : ℝ) = 0)
  have hf0 : ∀ x ∈ D, f x ≠ 0 := fun x hx => combingTurn_ne_zero (hne x)
    (sum_frameImage_mul_frameGradient hh hQ h0 _ x) (hz x hx)
  have hg0 : ∀ x ∈ D, g x ≠ 0 := fun x hx h1 =>
    hz x hx ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
  have hangf : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (f (c + τ / (2 * π), 0)).re
      (f (c + τ / (2 * π), 0)).im (ϑ τ) := fun τ hτ => by
    have h1 := (hang τ hτ).1
    rw [frameVelocity_core hQ ha, ha] at h1
    obtain ⟨r, hr, h2⟩ := isAngle_iff_exists.1 h1
    refine isAngle_iff_exists.2 ⟨2 * π * r, mul_pos h2π hr, ?_⟩
    have h3 : f (c + τ / (2 * π), 0) = (2 * π : ℝ) * combingTurn F h (Q (c + τ / (2 * π), 0))
        ((2 * π)⁻¹ • frameImage F Q (1, 0) (c + τ / (2 * π), 0)) := by
      have h4 := combingTurn_smul_add_smul (F := F) (h := h) (p := Q (c + τ / (2 * π), 0))
        (V := frameImage F Q (1, 0) (c + τ / (2 * π), 0)) (W := 0) (2 * π)⁻¹ 0
      rw [smul_zero, add_zero, Complex.ofReal_zero, zero_mul, add_zero] at h4
      rw [h4, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h2π.ne', Complex.ofReal_one,
        one_mul]
    rw [Complex.eta, h3, Complex.ofReal_mul (2 * π) r, mul_assoc]
    exact congrArg _ h2
  have hangg : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (g (c + τ / (2 * π), 0)).re
      (g (c + τ / (2 * π), 0)).im (ψ τ) := fun τ hτ => by
    have h1 := (hang τ hτ).2
    rw [ha] at h1
    exact h1
  obtain ⟨Λ, hΛ, hΛf, hΛ0⟩ := exists_continuousOn_isAngle hD hDo hfc.continuousOn hf0
    (hmem π hπ) (hangf π hπ)
  obtain ⟨Ψ, hΨ, hΨg, hΨ0⟩ := exists_continuousOn_isAngle hD hDo hgc.continuousOn hg0
    (hmem π hπ) (hangg π hπ)
  have hpath : ContinuousOn (fun τ : ℝ => ((c + τ / (2 * π), 0) : ℝ × ℝ)) (Ioo 0 (2 * π)) := by
    fun_prop
  have hstart : ∀ {f : ℝ × ℝ → ℂ} {φ : ℝ × ℝ → ℝ} {φ₀ : ℝ → ℝ}, ContinuousOn φ D →
      ContinuousOn φ₀ (Ioo 0 (2 * π)) → (∀ x ∈ D, IsAngle (f x).re (f x).im (φ x)) →
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle (f (c + τ / (2 * π), 0)).re (f (c + τ / (2 * π), 0)).im
        (φ₀ τ)) → φ (c + π / (2 * π), 0) = φ₀ π →
      ∀ τ ∈ Ioo 0 (2 * π), φ (c + τ / (2 * π), 0) = φ₀ τ :=
    fun {f φ φ₀} hφ hφ₀ hφf hφ₀f h1 τ hτ => by
      obtain ⟨m, hm⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hφ.comp hpath hmem) hφ₀
        (fun τ hτ => hφf _ (hmem τ hτ)) hφ₀f
      have h2 := hm π hπ
      have h3 := hm τ hτ
      simp only [Function.comp_apply] at h2 h3
      linarith
  exact ⟨Λ, Ψ, hΛ, hΨ, fun τ hτ => ⟨hstart hΛ hϑ hΛf hangf hΛ0 τ hτ,
    hstart hΨ hψ hΨg hangg hΨ0 τ hτ⟩, fun x hx => ⟨hΛf x hx, hΨg x hx⟩⟩

/-- The direction of growing height in the band against the direction of growing angle. -/
noncomputable def bandSlope (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (Q : ℝ × ℝ → M) (x : ℝ × ℝ) : ℂ :=
  combingTurn F h (Q x) (frameImage F Q (0, 1) x) *
    conj (combingTurn F h (Q x) (frameImage F Q (1, 0) x)) /
      Complex.normSq (combingTurn F h (Q x) (frameImage F Q (1, 0) x))

omit [IsManifold I ∞ M] in
/-- **The angle from the circles of a band to another curve**, which has the velocity `(v, w)` up to
a positive factor in the coordinates of the band. -/
theorem isAngle_sub_of_band {x : ℝ × ℝ} {v w r a b : ℝ} (hr : 0 < r) {W : EuclideanSpace ℝ (Fin 3)}
    (hW : W = r • frameImage F Q (v, w) x)
    (ha : IsAngle (combingTurn F h (Q x) (frameImage F Q (1, 0) x)).re
      (combingTurn F h (Q x) (frameImage F Q (1, 0) x)).im a)
    (hb : IsAngle (combingTurn F h (Q x) W).re (combingTurn F h (Q x) W).im b) :
    IsAngle (v + w * (bandSlope F h Q x).re) (w * (bandSlope F h Q x).im) (b - a) := by
  set z := combingTurn F h (Q x) (frameImage F Q (1, 0) x) with hz
  set z' := combingTurn F h (Q x) (frameImage F Q (0, 1) x) with hz'
  have hz0 : z ≠ 0 := by
    obtain ⟨r, hr, h1⟩ := isAngle_iff_exists.1 ha
    rw [Complex.eta] at h1
    rw [h1]
    exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  have hN : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have h1 : combingTurn F h (Q x) W = r * (v * z + w * z') := by
    have h2 : frameImage F Q (v, w) x =
        v • frameImage F Q (1, 0) x + w • frameImage F Q (0, 1) x := by
      have h3 : ((v, w) : ℝ × ℝ) = v • (1, 0) + w • (0, 1) := by simp
      refine (congrArg (fun u : ℝ × ℝ => frameImage F Q u x) h3).trans ?_
      refine (congrArg (F (Q x)).symm ((mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x).map_add _ _)).trans ?_
      exact ((F (Q x)).symm.map_add _ _).trans (congrArg₂ (· + ·) (frameImage_smul v _ x)
        (frameImage_smul w _ x))
    have h3 := combingTurn_smul_add_smul (F := F) (h := h) (p := Q x)
      (V := frameImage F Q (v, w) x) (W := 0) r 0
    rw [smul_zero, add_zero, Complex.ofReal_zero, zero_mul, add_zero] at h3
    rw [hW, h3, h2, combingTurn_smul_add_smul]
  obtain ⟨s, hs, h2⟩ := isAngle_iff_exists.1 (isAngle_sub ha hb)
  refine isAngle_iff_exists.2 ⟨s / (r * Complex.normSq z), by positivity, ?_⟩
  rw [Complex.eta, h1] at h2
  have h3 : (⟨v + w * (bandSlope F h Q x).re, w * (bandSlope F h Q x).im⟩ : ℂ) =
      v + w * bandSlope F h Q x := Complex.ext (by simp) (by simp)
  have h4 : (Complex.normSq z : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h6 := Complex.mul_conj z
  rw [h3, bandSlope, ← hz, ← hz', Complex.ofReal_div, Complex.ofReal_mul, div_mul_eq_mul_div, ← h2]
  field_simp
  linear_combination v * h6.symm

/-- **The band lies on one side of its circles**: in a connected part of the band without zeros of
the combing the direction of growing height is always on the left of the direction of growing angle,
or always on its right. -/
theorem exists_pos_mul_im_bandSlope (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Q) (h0 : ∀ x, h (Q x) = 0)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x)) {D : Set (ℝ × ℝ)}
    (hD : IsPreconnected D) (hz : ∀ x ∈ D, ¬IsCombingZero F h (Q x)) :
    ∃ κ : ℝ, ∀ x ∈ D, 0 < κ * (bandSlope F h Q x).im := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  set f : ℝ × ℝ → ℝ := fun x => (combingTurn F h (Q x) (frameImage F Q (0, 1) x) *
    conj (combingTurn F h (Q x) (frameImage F Q (1, 0) x))).im with hf
  have hfc : Continuous f := Complex.continuous_im.comp
    ((continuous_combingTurn_frameImage hF hh hQ _).mul
      (Complex.continuous_conj.comp (continuous_combingTurn_frameImage hF hh hQ _)))
  have hlin : ∀ x, LinearIndependent ℝ ![frameImage F Q (1, 0) x, frameImage F Q (0, 1) x] :=
    fun x => by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      let L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (F (Q x)).symm.toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x).toLinearMap
      have h1 : L (s • (1, 0) + t • (0, 1)) = 0 := by
        rw [map_add, map_smul, map_smul]
        exact hst
      have h2 := hinj x (((F (Q x)).symm.map_eq_zero_iff.1 h1).trans
        (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q x)).symm)
      have h3 : (s • ((1, 0) : ℝ × ℝ) + t • (0, 1)) = 0 := h2
      simpa using h3
  have hne : ∀ x ∈ D, f x ≠ 0 := fun x hx => im_combingTurn_mul_conj_ne_zero (hlin x)
    (sum_frameImage_mul_frameGradient hh hQ h0 _ x) (sum_frameImage_mul_frameGradient hh hQ h0 _ x)
    (hz x hx)
  have hN : ∀ x ∈ D, 0 < Complex.normSq (combingTurn F h (Q x) (frameImage F Q (1, 0) x)) :=
    fun x hx => Complex.normSq_pos.2 (combingTurn_ne_zero ((hlin x).ne_zero 0)
      (sum_frameImage_mul_frameGradient hh hQ h0 _ x) (hz x hx))
  have hb : ∀ x, (bandSlope F h Q x).im =
      f x / Complex.normSq (combingTurn F h (Q x) (frameImage F Q (1, 0) x)) := fun x => by
    rw [bandSlope, Complex.div_ofReal_im]
  refine ⟨f x₀, fun x hx => ?_⟩
  rw [hb, ← mul_div_assoc]
  refine div_pos ?_ (hN x hx)
  by_contra hle
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ D, f y = 0 := by
    have h1 := (hD.image f hfc.continuousOn).ordConnected
    rcases (hne x₀ hx₀).lt_or_gt with h2 | h2
    · have h3 : 0 ≤ f x := by nlinarith
      exact h1.out (mem_image_of_mem f hx₀) (mem_image_of_mem f hx) ⟨h2.le, h3⟩
    · have h3 : f x ≤ 0 := by nlinarith
      exact h1.out (mem_image_of_mem f hx) (mem_image_of_mem f hx₀) ⟨h3, h2.le⟩
  exact hne y hy hy0

end FurtherProofs.KuperbergFramed
