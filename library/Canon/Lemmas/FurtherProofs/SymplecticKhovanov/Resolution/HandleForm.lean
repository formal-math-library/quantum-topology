/-
The derivatives of a handle.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleShape

/-!
# The derivatives of a handle

The surface of a handle is immersed by the entry of the matrices and the plane.

## Main results

* `SymplecticKhovanov.fderiv_spanEntry`, `SymplecticKhovanov.Handle.fderiv_plane`: the derivatives.
* `SymplecticKhovanov.IsSpanRadius.immersive`: the surface is immersed.
* `SymplecticKhovanov.im_conj_mul_root`: the form of a square root.
-/

open Set Real Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SymplecticKhovanov

/-- The derivative of a function of the second variable. -/
theorem hasLineDerivAt_snd {f : ℝ → ℝ} {f' : ℝ} {p : ℝ × ℝ} (hf : HasDerivAt f f' p.2)
    (w : ℝ × ℝ) : HasDerivAt (fun ε : ℝ => f (p + ε • w).2) (f' * w.2) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => p.2 + ε * w.2) (1 * w.2) 0 :=
    ((hasDerivAt_id 0).mul_const w.2).const_add p.2
  rw [one_mul] at h1
  exact HasDerivAt.comp_of_eq 0 hf h1 (by simp)

/-- The derivative of the entry in polar coordinates. -/
theorem fderiv_spanEntry {R : ℝ × ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (p w : ℝ × ℝ) :
    fderiv ℝ (spanEntry R) p w = -((fderiv ℝ R p w + R p * (deriv spanAngle p.2 * w.2 : ℝ) *
      Complex.I) * spanTurn p.2) := by
  have h1 : ContDiff ℝ ∞ (spanEntry R) :=
    ((Complex.ofRealCLM.contDiff.comp hR).mul (contDiff_spanTurn.comp contDiff_snd)).neg
  have h2 : HasDerivAt (fun ε : ℝ => R (p + ε • w)) (fderiv ℝ R p w) 0 :=
    (hR.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt w
  have h3 := hasLineDerivAt_snd (hasDerivAt_spanAngle p.2) w
  have h4 := (h2.ofReal_comp.mul (h3.ofReal_comp.mul_const Complex.I).cexp).neg
  refine ((h1.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt w).unique
    (h4.congr_deriv ?_)
  simp only [zero_smul, add_zero, spanTurn]
  ring

/-- The derivative of the coordinate in the plane. -/
theorem Handle.fderiv_plane {H : Handle} (h1 : ContDiff ℝ ∞ H.side) (h2 : ContDiff ℝ ∞ H.spread)
    (z w : ℝ × ℝ) : fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) z w = (1 + Complex.I) *
      (w.1 + (fderiv ℝ (fun z : ℝ × ℝ => H.side z.2 * H.spread z.1) z w : ℝ) * Complex.I) := by
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => H.side z.2 * H.spread z.1 := by fun_prop
  have h4 : HasFDerivAt (fun z : ℝ × ℝ => (1 + Complex.I) * ((z.1 : ℂ) +
      (H.side z.2 * H.spread z.1 : ℝ) * Complex.I)) _ z :=
    ((Complex.ofRealCLM.hasFDerivAt.comp z hasFDerivAt_fst).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z
        (h3.differentiable (by simp) z).hasFDerivAt).mul_const Complex.I)).const_mul
          (1 + Complex.I)
  have h5 : (fun z : ℝ × ℝ => H.plane z.1 z.2) = fun z : ℝ × ℝ => (1 + Complex.I) * ((z.1 : ℂ) +
      (H.side z.2 * H.spread z.1 : ℝ) * Complex.I) := by
    funext z
    rw [Handle.plane, Complex.ofReal_mul]
  rw [h5, h4.fderiv]
  simp only [smul_add, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

variable {η s t u : ℝ} {F A R M : ℝ × ℝ → ℝ} {N : ℝ → ℝ}

/-- The area vanishes at zero for every angle. -/
theorem IsSpanPotential.fderiv_zero (h : IsSpanPotential η F A) (φ : ℝ) :
    fderiv ℝ F (φ, 0) (1, 0) = 0 := by
  obtain ⟨K, -, hFK, -, -⟩ := h.exists_mean
  exact (hasDerivAt_fst_of_contDiff h.contDiff φ 0).unique
    ((hasDerivAt_const φ 0).congr_of_eventuallyEq (.of_forall fun x => by simp [hFK]))

/-- The side is smooth. -/
theorem contDiff_spanSide : ContDiff ℝ ∞ spanSide :=
  (contDiff_const.mul contDiff_spanAngle).sub contDiff_const

/-- The distance from the diagonal is smooth. -/
theorem contDiff_spanSpread : ContDiff ℝ ∞ spanSpread :=
  contDiff_id.mul (smoothTransition.contDiff.comp (by fun_prop))

/-- The derivative of the side. -/
theorem hasDerivAt_spanSide (t : ℝ) : HasDerivAt spanSide (2 / π * deriv spanAngle t) t :=
  ((hasDerivAt_spanAngle t).const_mul _).sub_const 1

/-- The derivative of the area at the height `u` and the time `t`. -/
theorem IsSpanRadius.fderiv_area (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A)
    (hη : 0 < η) (u t a c : ℝ) :
    fderiv ℝ F (spanAngle t, R (u, t)) (deriv spanAngle t * c, fderiv ℝ R (u, t) (a, c)) =
      η ^ 4 / 64 * deriv (spanCap η F) u * a := by
  have h1 : HasDerivAt (fun ε : ℝ => R ((u, t) + ε • (a, c))) (fderiv ℝ R (u, t) (a, c)) 0 :=
    (hR.contDiff.differentiable (by simp) (u, t)).hasFDerivAt.hasLineDerivAt (a, c)
  have h2 := hasLineDerivAt_snd (p := (u, t)) (hasDerivAt_spanAngle t) (a, c)
  have h3 : HasDerivAt (fun ε : ℝ => F (spanAngle ((u, t) + ε • (a, c)).2, R ((u, t) + ε • (a, c))))
      (fderiv ℝ F (spanAngle t, R (u, t)) (deriv spanAngle t * c, fderiv ℝ R (u, t) (a, c))) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (h.contDiff.differentiable (by simp) _).hasFDerivAt
      (h2.prodMk h1) (by simp)
  have h4 : HasDerivAt (fun ε : ℝ => η ^ 4 / 64 * spanCap η F (u + ε * a))
      (η ^ 4 / 64 * (deriv (spanCap η F) u * a)) 0 := by
    have h5 : HasDerivAt (fun ε : ℝ => u + ε * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u
    exact (HasDerivAt.comp_of_eq 0 (h.contDiff_spanCap.differentiable (by simp) u).hasDerivAt h5
      (by simp)).const_mul _
  rw [mul_assoc]
  refine h3.unique (h4.congr_of_eventuallyEq (.of_forall fun ε => ?_))
  dsimp only
  rw [spanCap, mul_div_cancel₀ _ (by positivity)]
  exact hR.area _ _

/-- The derivative of the distance from the diagonal, on both sides. -/
theorem fderiv_side_mul_spread (z w : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => spanSide z.2 * spanSpread z.1) z w =
      2 / π * deriv spanAngle z.2 * w.2 * spanSpread z.1 +
        spanSide z.2 * (deriv spanSpread z.1 * w.1) := by
  have h1 := (hasDerivAt_spanSide z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ))
  have h2 := (contDiff_spanSpread.differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ))
  refine (congrArg (fun L => L w) (h1.mul h2).fderiv).trans ?_
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- **The surface is immersed.** -/
theorem IsSpanRadius.immersive (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A)
    (hη : 0 < η) (hη' : η ≤ 1) (hN : IsStepIntegral N) (B : ℝ × ℝ → ℂ) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ (spanHandle η F R B N).surface) {w : ℝ × ℝ × ℝ} (hw : 2 * x.2.2 * w.2.2 =
      deriv (spanCap η F) x.1 * w.1 + deriv (spanRise η N) x.2.1 * w.2.1)
    (h1 : fderiv ℝ (spanEntry R) (x.1, x.2.2) (w.1, w.2.2) = 0)
    (h2 : fderiv ℝ (fun z : ℝ × ℝ => (spanHandle η F R B N).plane z.1 z.2) x.2 w.2 = 0) :
    w = 0 := by
  obtain ⟨u, s, t⟩ := x
  obtain ⟨a, b, c⟩ := w
  obtain ⟨hu, hs⟩ := hx
  change t ^ 2 + 1 = spanCap η F u + spanRise η N s at hs
  dsimp only at hw h1 h2 hu
  rw [Handle.fderiv_plane contDiff_spanSide contDiff_spanSpread] at h2
  have h3 : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h4 := (mul_eq_zero.1 h2).resolve_left h3
  obtain rfl : b = 0 := by simpa using congrArg Complex.re h4
  have h5 : fderiv ℝ (fun z : ℝ × ℝ => spanSide z.2 * spanSpread z.1) (s, t) (0, c) = 0 := by
    simpa [spanHandle] using congrArg Complex.im h4
  rw [fderiv_side_mul_spread] at h5
  dsimp only at h5
  rw [fderiv_spanEntry hR.contDiff, neg_eq_zero] at h1
  have h6 := (mul_eq_zero.1 h1).resolve_right (norm_ne_zero_iff.1 (by simp [norm_spanTurn]))
  have h7 : fderiv ℝ R (u, t) (a, c) = 0 := by simpa using congrArg Complex.re h6
  have h8 : R (u, t) * (deriv spanAngle t * c) = 0 := by simpa using congrArg Complex.im h6
  have h9 := hR.fderiv_area h hη u t a c
  have h10 : deriv spanAngle t * c * fderiv ℝ F (spanAngle t, R (u, t)) (1, 0) = 0 := by
    rcases mul_eq_zero.1 h8 with h10 | h10
    · rw [h10, h.fderiv_zero, mul_zero]
    · rw [h10, zero_mul]
  rw [h7, fderiv_apply_prod, zero_mul, add_zero, h10, zero_eq_mul] at h9
  obtain rfl : a = 0 := h9.resolve_left
    (mul_pos (by positivity) ((h.isCross hη hη' hN).deriv_cap_pos u hu)).ne'
  obtain rfl : c = 0 := by
    rw [mul_zero, mul_zero, add_zero] at hw
    refine (mul_eq_zero.1 hw).elim (fun ht => ?_) id
    obtain rfl : t = 0 := by linarith
    have h11 := deriv_spanAngle_zero_pos.ne'
    rcases mul_eq_zero.1 h8 with h12 | h12
    · obtain rfl := hR.eq_neg_one hη h12
      rw [h.spanCap_neg_one, zero_add] at hs
      have h13 := hN.spanSpread_ne_zero (η := η) (s := s) (by rw [← hs]; norm_num)
      have h14 : 2 / π * deriv spanAngle 0 * spanSpread s ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by positivity) h11) h13
      refine (mul_eq_zero.1 ?_).resolve_left h14
      linarith
    · exact (mul_eq_zero.1 h12).resolve_left h11
  rfl

/-- The form of a square root `b` of `g`, up to the factor `d`. -/
theorem im_conj_mul_root {b b' g g' : ℂ} {d d' : ℝ} (hd : 0 ≤ d) (hb : b ≠ 0) (hg : b ^ 2 * d = g)
    (hg' : 2 * b * b' * d + b ^ 2 * d' = g') :
    4 * d * (conj b * b').im = 2 * (conj g * g').im / ‖g‖ := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [← hg]
  have h1 : conj b * b = (‖b‖ ^ 2 : ℝ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h2 : conj g * g' = (2 * d ^ 2 * ‖b‖ ^ 2 : ℝ) * (conj b * b') +
      (d * d' * (‖b‖ ^ 2) ^ 2 : ℝ) := by
    rw [← hg, ← hg', map_mul, map_pow, Complex.conj_ofReal]
    push_cast at h1 ⊢
    rw [← h1]
    ring
  have h3 : ‖g‖ = ‖b‖ ^ 2 * d := by
    rw [← hg, norm_mul, norm_pow, Complex.norm_of_nonneg hd.le]
  have h4 : 0 < ‖b‖ := norm_pos_iff.2 hb
  rw [h2, h3, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im]
  field_simp
  ring

/-- The derivative of the equation of a square root. -/
theorem fderiv_eq_of_sq {η : ℝ} {B E : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hB : DifferentiableAt ℝ B p)
    (hE : DifferentiableAt ℝ E p)
    (h : ∀ᶠ q in 𝓝 p, B q ^ 2 * (1 - q.1 ^ 2) = E q * (E q ^ 2 - η ^ 2)) (w : ℝ × ℝ) :
    2 * B p * fderiv ℝ B p w * (1 - p.1 ^ 2 : ℝ) + B p ^ 2 * (-(2 * p.1 * w.1) : ℝ) =
      (3 * E p ^ 2 - η ^ 2) * fderiv ℝ E p w := by
  have h1 : HasDerivAt (fun ε : ℝ => B (p + ε • w)) (fderiv ℝ B p w) 0 :=
    hB.hasFDerivAt.hasLineDerivAt w
  have h2 : HasDerivAt (fun ε : ℝ => E (p + ε • w)) (fderiv ℝ E p w) 0 :=
    hE.hasFDerivAt.hasLineDerivAt w
  have h3 : HasDerivAt (fun ε : ℝ => (p + ε • w).1) w.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add p.1
  have h4 : Tendsto (fun ε : ℝ => p + ε • w) (𝓝 0) (𝓝 p) := by
    have h5 : Continuous fun ε : ℝ => p + ε • w := by fun_prop
    simpa using h5.tendsto 0
  have h5 := ((h1.pow 2).mul ((h3.ofReal_comp.pow 2).const_sub 1)).unique
    ((h2.mul ((h2.pow 2).sub_const ((η : ℂ) ^ 2))).congr_of_eventuallyEq (h4.eventually h))
  simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h5
  push_cast
  linear_combination h5

end SymplecticKhovanov
