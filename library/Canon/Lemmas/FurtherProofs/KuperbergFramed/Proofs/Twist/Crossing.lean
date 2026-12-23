/-
Circles which cross the circle of a twist.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Amount

/-!
# The sides of the circle of a twist

Where another circle of the surface crosses the circle of a twist, it comes from the left or from
the right. The rotations of the two circles say which.

## Main results

* `FurtherProofs.KuperbergFramed.IsTwistChart.exists_rimCurve`: a curve on the surface.
* `FurtherProofs.KuperbergFramed.IsTwistChart.side`: the two sides.
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The sine of the difference of two angles. -/
theorem exists_im_conj_mul {v w : ℂ} {a b : ℝ} (hv : IsAngle v.re v.im a)
    (hw : IsAngle w.re w.im b) :
    ∃ r : ℝ, 0 < r ∧ (conj v * w).im = r * Real.sin (2 * π * (b - a)) := by
  obtain ⟨r, hr, rfl⟩ := isAngle_iff.1 hv
  obtain ⟨s, hs, rfl⟩ := isAngle_iff.1 hw
  refine ⟨r * s, mul_pos hr hs, ?_⟩
  rw [mul_sub, Real.sin_sub]
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- The values on both sides of a point at which a function decreases, from its sign. -/
theorem eventually_sides {f A : ℝ → ℝ} {f' u a b : ℝ} (hf : HasDerivAt f f' u) (hf' : f' < 0)
    (hu : f u = 0) (h : ∀ᶠ s in 𝓝 u, (0 < f s → A s = a) ∧ (f s < 0 → A s = b)) :
    (∀ᶠ s in 𝓝[<] u, A s = a) ∧ ∀ᶠ s in 𝓝[>] u, A s = b := by
  have h1 := h.and (eventually_nhdsWithin_sign_eq_of_deriv_neg (hf.deriv.trans_lt hf') hu)
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, h1.filter_mono inf_le_left] with s hs hs'
    exact hs'.1.1 (sign_eq_one_iff.1 (hs'.2.trans (sign_pos (sub_pos.2 hs))))
  · filter_upwards [self_mem_nhdsWithin, h1.filter_mono inf_le_left] with s hs hs'
    exact hs'.1.2 (sign_eq_neg_one_iff.1 (hs'.2.trans (sign_neg (sub_neg.2 hs))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {c : Circle → M}
  {E : VecThree → M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace IsTwistChart

variable (hE : IsTwistChart o h c E)

include hE

/-- The amount of the twist on the surface around the disc. -/
theorem rimAmount_rimMap (z : ℂ) : rimAmount E (rimMap E z) = heightAmount (z.im - 2) := by
  rw [rimMap_apply, hE.rimAmount_apply]
  rfl

/-- **A curve on the surface** around the disc is a curve of the plane. -/
theorem exists_rimCurve {γ : ℝ → M} {u : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ u)
    (h0 : ∀ s, h (γ s) = 0) {z : ℂ} (hz : γ u = rimMap E z) :
    ∃ (q : ℝ → ℂ) (v : ℂ), q u = z ∧ HasDerivAt q v u ∧ γ =ᶠ[𝓝 u] rimMap E ∘ q := by
  have hX := hE.isSurfaceChart z.re
  have hx := hX.2.2.1.isLocalDiffeomorph hX.1 !₂[0, z.im - 2, 0]
  have hxz : E (cylinderCoord z.re !₂[0, z.im - 2, 0]) = γ u := hz.symm
  set y : ℝ → VecThree := hx.localInverse ∘ γ with hyd
  have hy : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ y u :=
    ContMDiffAt.comp u (hxz ▸ hx.localInverse_contMDiffAt) hγ
  have hy' : DifferentiableAt ℝ y u := hy.contDiffAt.differentiableAt (by simp)
  have hyi : ∀ i : Fin 3, DifferentiableAt ℝ (fun s => y s i) u := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp u hy'
  have hyu : y u = !₂[0, z.im - 2, 0] := by
    rw [hyd, Function.comp_apply, ← hxz]
    exact hx.localInverse_left_inv hx.localInverse_mem_target
  have hq : DifferentiableAt ℝ (fun s => Complex.equivRealProdCLM.symm
      (z.re + Real.arctan (y s 0), y s 1 + 2)) u :=
    Complex.equivRealProdCLM.symm.differentiableAt.comp u
      (((hyi 0).arctan.const_add _).prodMk ((hyi 1).add_const _))
  refine ⟨_, _, ?_, hq.hasDerivAt, ?_⟩
  · rw [hyu]
    apply Complex.ext <;> simp
  · filter_upwards [hγ.continuousAt.eventually (hxz ▸ hx.localInverse_eventuallyEq_right)] with s hs
    have h1 : E (cylinderCoord z.re (y s)) = γ s := hs
    have h2 : y s 2 = 0 :=
      (apply_eq_zero_iff_of_isSurfaceChart hX (y s)).1 ((congrArg h h1).trans (h0 s))
    rw [Function.comp_apply, ← h1, rimMap_apply, cylinderCoord, h2, Real.exp_zero, one_mul, one_mul]
    simp

/-- **The surface around the disc seen from the combing**: the two directions are in positive
order. -/
theorem im_conj_combingTurn_pos (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {z : ℂ}
    (hz : ¬IsCombingZero F h (rimMap E z)) :
    0 < (conj (combingTurn F h (rimMap E z) (frameImage F (rimMap E) 1 z)) *
      combingTurn F h (rimMap E z) (frameImage F (rimMap E) Complex.I z)).im := by
  have h1 := im_conj_chartTurn_pos hF hh (hE.isSurfaceChart z.re) (z := ⟨0, z.im - 2⟩) hz
  have h2 : ∀ (w : ℂ) (i : Fin 3), (!₂[w.re, w.im, 0] : VecThree) = EuclideanSpace.single i 1 →
      combingTurn F h (rimMap E z) (frameImage F (rimMap E) w z) =
        chartTurn F h (fun u => E (cylinderCoord z.re u)) i ⟨0, z.im - 2⟩ := fun w i hw =>
    congrArg (fun v : VecThree => turnVector F h (rimMap E z) v)
      ((mfderiv_rimMap hE.contMDiff z w).trans (by rw [hw]; rfl))
  rwa [h2 1 0 (by ext i; fin_cases i <;> simp), h2 Complex.I 1 (by ext i; fin_cases i <;> simp)]

/-- **The sides at a crossing.** A curve which crosses the circle from the left comes from the side
where the framing is twisted. -/
theorem side [T2Space M] (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hce : IsEmbedding c) {c' : Circle → M} (h0 : ∀ z, h (c' z) = 0) {σ θ ψ₀ σ' θ' ψ₀' : ℝ}
    {ϑ ψ ϑ' ψ' : ℝ → ℝ} (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀)
    (hc' : IsCircleRotation F h c' σ' ϑ' ψ' θ' ψ₀') {τ u : ℝ} (hτ : τ ∈ Ioo 0 (2 * π))
    (hu : u ∈ Ioo 0 (2 * π)) (hx : c (Circle.exp τ) = c' (Circle.exp u)) :
    (0 < Real.sin (2 * π * (ϑ τ - ϑ' u)) →
      (∀ᶠ s in 𝓝[<] u, rimAmount E (c' (Circle.exp s)) = 1) ∧
        ∀ᶠ s in 𝓝[>] u, rimAmount E (c' (Circle.exp s)) = 0) ∧
    (Real.sin (2 * π * (ϑ τ - ϑ' u)) < 0 →
      (∀ᶠ s in 𝓝[<] u, rimAmount E (c' (Circle.exp s)) = 0) ∧
        ∀ᶠ s in 𝓝[>] u, rimAmount E (c' (Circle.exp s)) = 1) := by
  have hκ := contMDiff_rimMap hE.contMDiff
  obtain ⟨φ, hφ, he⟩ := hE.rim
  have he' : ∀ τ ∈ Ioo 0 (2 * π), rimCircle E (Circle.exp τ) = c (Circle.exp (φ τ)) :=
    fun τ hτ => by
      rw [← he τ hτ, rimCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  have hr := hφ.isCircleRotation (isBasedCircle_of_isCircleRotation hce hc)
    hE.isBasedCircle_rimCircle hE.rimCircle_one he' hc
  obtain ⟨t, ht, rfl⟩ := hφ.image_eq.ge hτ
  have hp : c' (Circle.exp u) = rimMap E t := by rw [← hx, ← he' t ht, rimCircle_exp]
  obtain ⟨q, v, hqu, hq, hγ⟩ := hE.exists_rimCurve hc'.1.contMDiffAt (fun s => h0 _) hp
  have hA : frameVelocity F (rimCircle E) t = frameImage F (rimMap E) 1 t :=
    frameVelocity_eq_frameImage_of_eventuallyEq hκ (Complex.ofRealCLM.hasDerivAt (x := t))
      (.of_forall fun s => rimCircle_exp E s)
  have hB : frameVelocity F c' u = frameImage F (rimMap E) v t :=
    (frameVelocity_eq_frameImage_of_eventuallyEq hκ hq hγ).trans (by rw [hqu])
  have h1 := (hr.2.2.2.1 t ht).1
  obtain ⟨h2, h3⟩ := hc'.2.2.2.1 u hu
  rw [hA, rimCircle_exp] at h1
  rw [hp] at h2 h3
  have h4 := hE.im_conj_combingTurn_pos hF hh (z := t) fun hz => ne_zero_of_isAngle
    (w := ⟨frameGradient F h (rimMap E t) 1, frameGradient F h (rimMap E t) 2⟩) h3
      (Complex.ext hz.1 hz.2)
  set A := combingTurn F h (rimMap E t) (frameImage F (rimMap E) 1 t)
  set B := combingTurn F h (rimMap E t) (frameImage F (rimMap E) Complex.I t)
  have h5 : IsAngle (v.re * A + v.im * B).re (v.re * A + v.im * B).im (ϑ' u) := by
    rw [← combingTurn_smul_add_smul, ← frameImage_eq_re_smul_add, ← hB]
    exact h2
  obtain ⟨r, hr0, h6⟩ := exists_im_conj_mul h5 (w := A) h1
  have h7 : (conj (v.re * A + v.im * B) * A).im = -v.im * (conj A * B).im := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h8 : HasDerivAt (fun s => (q s).im) v.im u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hq
  have h9 : (q u).im = 0 := by rw [hqu, Complex.ofReal_im]
  have key : ∀ᶠ s in 𝓝 u, (0 < (q s).im → rimAmount E (c' (Circle.exp s)) = 1) ∧
      ((q s).im < 0 → rimAmount E (c' (Circle.exp s)) = 0) := by
    filter_upwards [hγ, h8.continuousAt.eventually_lt_const (h9.trans_lt one_pos)] with s hs hs1
    have h10 := (congrArg (rimAmount E) hs).trans (hE.rimAmount_rimMap (q s))
    exact ⟨fun h0 => h10.trans (heightAmount_of_mem ⟨by linarith, by linarith⟩),
      fun h0 => h10.trans (heightAmount_of_le (by linarith))⟩
  rw [h7, Function.comp_apply] at h6
  refine ⟨fun hs => eventually_sides h8 ?_ h9 key, fun hs => eventually_sides h8.neg ?_
    (neg_eq_zero.2 h9) (key.mono fun s hs => ⟨fun h0 => hs.2 (neg_pos.1 h0), fun h0 =>
      hs.1 (neg_lt_zero.1 h0)⟩)⟩
  · by_contra! h10
    nlinarith [mul_pos hr0 hs, mul_nonneg h10 h4.le]
  · by_contra! h10
    nlinarith [mul_pos hr0 (neg_pos.2 hs), mul_nonneg h10 h4.le]

end IsTwistChart

end FurtherProofs.KuperbergFramed

end
