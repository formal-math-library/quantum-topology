/-
The framing of the closed 3-manifold of a disc with a cluster of holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GradTurn
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunFrame
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunSlab

/-!
# The framing of the open book with trivial monodromy

The disc with a cluster of `n` holes spins to a closed 3-manifold in `ℝ² × ℝ²`, which carries the
quaternion frame.  Near the holes this frame is turned about the gradient of the last coordinate, by
a right angle at the top of a hole and by the opposite angle at the bottom.

## Main definitions

* `FurtherProofs.KuperbergHennings.turnFun n`: the function which tells how far it is turned.
* `FurtherProofs.KuperbergHennings.bookFrame n`: the turned frame.

## Main results

* `FurtherProofs.KuperbergHennings.isFraming_bookFrame`: it is a framing.
* `FurtherProofs.KuperbergHennings.bookFrame_spunSlab`: over the slab about the page `0` it is
  constant.
* `FurtherProofs.KuperbergHennings.val_of_isCombingZero_bookFrame`: the zeros of the combing of
  the middle surface.
-/

open scoped Manifold ContDiff Topology Real
open Module Set Filter Kuperberg Manifold.SpunDomain
open FarFloer.Contact (spaceCoord)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-! ### The gradient of the function of the page -/

/-- The partial derivatives of a function which is near `p` a multiple of a squared distance, up to
a constant. -/
theorem halfGrad_of_eventuallyEq {f : Plane → ℝ} {p : Plane} {a b c d : ℝ}
    (hf : f =ᶠ[𝓝 p] fun q => c * ((q 0 - a) ^ 2 + (q 1 - b) ^ 2) + d) :
    halfGrad f p 0 = c * (p 0 - a) ∧ halfGrad f p 1 = c * (p 1 - b) := by
  have h : ∀ i : Fin 2, HasFDerivAt (fun q : Plane => q i)
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  have h1 := (((((h 0).sub_const a).pow 2).add (((h 1).sub_const b).pow 2)).const_mul c).add_const d
  have h2 : HasFDerivAt f _ p := h1.congr_of_eventuallyEq hf
  rw [halfGrad, halfGrad, h2.fderiv]
  constructor <;> simp <;> ring

theorem re_toPlane_symm (p : Plane) : (toPlane.symm p).re = p 0 := by
  rw [← toPlane_apply_zero, toPlane.apply_symm_apply]

theorem im_toPlane_symm (p : Plane) : (toPlane.symm p).im = p 1 := by
  rw [← toPlane_apply_one, toPlane.apply_symm_apply]

/-- The function near a hole. -/
theorem discFun_of_sq_le {p : ℂ} {k : Fin n} (hp : ‖expand n p - k.val‖ ^ 2 ≤ 3 / 800) :
    discFun n p = 9 / 25 * (1 - 400 * ‖expand n p - k.val‖ ^ 2) := by
  rw [discFun_of_near (k := k) (by nlinarith [norm_nonneg (expand n p - k.val)]),
    holeBump_of_le (by linarith)]
  ring

/-- The gradient near a hole. -/
theorem halfGrad_discFun_of_sq_lt {p : Plane} {k : Fin n}
    (hp : ‖expand n (toPlane.symm p) - k.val‖ ^ 2 < 3 / 800) :
    halfGrad (fun p => discFun n (toPlane.symm p)) p 0 =
        -(9 / 25 * (400 * (n + 1)) ^ 2) * (p 0 - (shrink n k.val).re) ∧
      halfGrad (fun p => discFun n (toPlane.symm p)) p 1 =
        -(9 / 25 * (400 * (n + 1)) ^ 2) * p 1 := by
  have hc : Continuous fun p => ‖expand n (toPlane.symm p) - k.val‖ ^ 2 :=
    (((contDiff_expand n).continuous.comp toPlane.symm.continuous).sub continuous_const).norm.pow 2
  have h := halfGrad_of_eventuallyEq (f := fun p => discFun n (toPlane.symm p)) (p := p)
    (a := (shrink n k.val).re) (b := 0) (c := -(9 / 25 * (400 * (n + 1)) ^ 2)) (d := 9 / 25) (by
      filter_upwards [hc.continuousAt.eventually_lt_const hp] with q hq
      rw [discFun_of_sq_le hq.le, norm_expand_sub_slot, mul_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      have h0 : (shrink n (k.val : ℂ)).im = 0 := by simp [im_shrink]
      rw [Complex.sub_re, Complex.sub_im, h0, re_toPlane_symm, im_toPlane_symm]
      ring)
  simpa using h

/-- The gradient near a hole, under a condition on the distance. -/
theorem halfGrad_discFun_of_hole {p : Plane} {k : Fin n}
    (hp : ‖expand n (toPlane.symm p) - k.val‖ < 3 / 50) :
    halfGrad (fun p => discFun n (toPlane.symm p)) p 0 =
        -(9 / 25 * (400 * (n + 1)) ^ 2) * (p 0 - (shrink n k.val).re) ∧
      halfGrad (fun p => discFun n (toPlane.symm p)) p 1 =
        -(9 / 25 * (400 * (n + 1)) ^ 2) * p 1 :=
  halfGrad_discFun_of_sq_lt (by nlinarith [norm_nonneg (expand n (toPlane.symm p) - k.val)])

/-- The gradient away from the cluster. -/
theorem halfGrad_discFun_of_far {p : Plane} (hp : 3 / 20 < ‖toPlane.symm p - 4 / 5‖) (i : Fin 2) :
    halfGrad (fun p => discFun n (toPlane.symm p)) p i = p i := by
  have hc : Continuous fun p => ‖toPlane.symm p - 4 / 5‖ :=
    (toPlane.symm.continuous.sub continuous_const).norm
  have h := halfGrad_of_eventuallyEq (f := fun p => discFun n (toPlane.symm p)) (p := p)
    (a := 0) (b := 0) (c := 1) (d := -1) (by
      filter_upwards [hc.continuousAt.eventually_const_lt hp] with q hq
      rw [discFun_of_far hq.le, toPlane.symm.norm_map, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      ring)
  fin_cases i
  · simpa using h.1
  · simpa using h.2

/-- The gradient over the slab vanishes. -/
theorem halfGrad_discFun_of_mem_slabRegion {q : ℂ} (hq : q ∈ slabRegion n) (i : Fin 2) :
    halfGrad (fun p => discFun n (toPlane.symm p)) (toPlane (shrink n q)) i = 0 := by
  have hc : Continuous fun p => expand n (toPlane.symm p) :=
    (contDiff_expand n).continuous.comp toPlane.symm.continuous
  have h := halfGrad_of_eventuallyEq (f := fun p => discFun n (toPlane.symm p))
    (p := toPlane (shrink n q)) (a := 0) (b := 0) (c := 0) (d := -(9 / 25)) (by
      filter_upwards [((isOpen_slabRegion n).preimage hc).eventually_mem
        (by simpa using hq)] with p hp
      have := discFun_of_mem_slabRegion hp
      rw [shrink_expand] at this
      rw [this]
      ring)
  fin_cases i
  · simpa using h.1
  · simpa using h.2

/-! ### The turned frame -/

/-- The function of the page by which the framing is turned: it vanishes away from the holes. -/
def turnFun (n : ℕ) (p : ℂ) : ℝ :=
  -(25 / 9) * p.im * ∑ k : Fin n, max 0 (3 - 800 * ‖expand n p - k.val‖ ^ 2)

theorem continuous_turnFun (n : ℕ) : Continuous (turnFun n) := by
  have h := (contDiff_expand n).continuous
  unfold turnFun
  fun_prop

/-- Away from the holes the framing is not turned. -/
theorem turnFun_eq_zero {p : ℂ} (hp : ∀ k : Fin n, 3 / 800 ≤ ‖expand n p - k.val‖ ^ 2) :
    turnFun n p = 0 := by
  rw [turnFun, Finset.sum_eq_zero fun k _ => max_eq_left (by linarith [hp k]), mul_zero]

/-- **The framing of the open book with trivial monodromy.** -/
def bookFrame (n : ℕ) (x : (isDefining_discFun n).Carrier) : Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  gradTurn (spunFrame (isDefining_discFun n)) (height (isDefining_discFun n))
    (fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)) x

/-- Away from the holes the framing is the quaternion frame. -/
theorem bookFrame_eq_spunFrame {x : (isDefining_discFun n).Carrier}
    (hx : ∀ k : Fin n, 3 / 800 ≤
      ‖expand n (toPlane.symm ((isDefining_discFun n).val x).1) - k.val‖ ^ 2) :
    bookFrame n x = spunFrame (isDefining_discFun n) x :=
  gradTurn_of_eq_zero _ _ (turnFun_eq_zero hx)

theorem continuous_turnFun_val (n : ℕ) : Continuous fun x : (isDefining_discFun n).Carrier =>
    turnFun n (toPlane.symm ((isDefining_discFun n).val x).1) :=
  (continuous_turnFun n).comp
    (toPlane.symm.continuous.comp (isDefining_discFun n).isEmbedding_val.continuous.fst)

/-- **The turned frame is a framing.** -/
theorem isFraming_bookFrame (n : ℕ) :
    Manifold.IsFraming (isDefining_discFun n).orientation (bookFrame n) :=
  isFraming_gradTurn (isFraming_spunFrame _) (continuous_turnFun_val n)
    (continuous_frameGradient_spunFrame _)

/-- The middle surface is regular. -/
theorem exists_frameGradient_bookFrame_ne_zero {x : (isDefining_discFun n).Carrier}
    (hx : height (isDefining_discFun n) x = 0) :
    ∃ i, frameGradient (bookFrame n) (height (isDefining_discFun n)) x i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, frameGradient (spunFrame (isDefining_discFun n)) (height (isDefining_discFun n)) x
      i = 0 := fun i => by
    have h2 := hcon i
    unfold bookFrame at h2
    rw [frameGradient_gradTurn] at h2
    exact (mul_eq_zero.1 h2).resolve_left (turnFactor_pos _ _ _ _).ne'
  have h2 := spunNormSq_pos (isDefining_discFun n) x
  rw [frameGradient_spunFrame] at h1
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  simp at h3 h4 h5
  rw [height] at hx
  simp [spunNormSq, h3, h4, h5, hx] at h2

/-- The image in `ℝ² × ℝ²` of the differential of a map into a spun domain. -/
theorem valDeriv_mfderiv_of_hasFDerivAt {f : Plane → ℝ} (h : IsDefining f) {g : Space → h.Carrier}
    {v : Space} (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g v) {D : Space →L[ℝ] Ambient}
    (hD : HasFDerivAt (fun w => h.val (g w)) D v) (w : Space) :
    valDeriv h (g v) (mfderiv (𝓡 3) (𝓡 3) g v w) = D w := by
  have h1 := mfderiv_comp v ((h.contMDiff_val (g v)).mdifferentiableAt (by simp)) hg
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (h.val ∘ g) v = D := hD.hasMFDerivAt.mfderiv
  rw [h2] at h1
  exact (congrArg (fun T : Space →L[ℝ] Ambient => T w) h1).symm

/-- The direction of the first vector of the framing in the slab. -/
def slabDirection (n : ℕ) (t : ℝ) : ℂ :=
  -(20 * (n + 1) * ⟨√(9 / 25 - t ^ 2), t⟩)

/-- **Over the slab about the page `0` the framing is constant** in the page. -/
theorem bookFrame_spunSlab {x : Space} (hx : x ∈ slabBox (slabRegion n) (1 / 2)) (v : Space) :
    bookFrame n (spunSlab n x) v = mfderiv (𝓡 3) (𝓡 3) (spunSlab n) x
      (spaceCoord.symm (slabDirection n (x 2) * (spaceCoord v).1,
        √(9 / 25 - x 2 ^ 2) * v 2)) := by
  have h := abs_lt.1 hx.2
  have h1 : 0 < √(9 / 25 - x 2 ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hval := val_spunSlab hx
  rw [bookFrame_eq_spunFrame fun k => by
    rw [hval, slabVal, toPlane.symm_apply_apply, expand_shrink]
    linarith [hx.1.2 k]]
  refine injective_valDeriv _ _ ?_
  rw [valDeriv_spunFrame, valDeriv_mfderiv_of_hasFDerivAt (isDefining_discFun n)
    ((contMDiffAt_spunSlab hx).mdifferentiableAt (by simp))
    ((hasFDerivAt_slabVal hx.2).congr_of_eventuallyEq (eventually_val_spunSlab hx)), hval]
  have h2 : ∀ i, halfGrad (fun p => discFun n (toPlane.symm p)) (slabVal n x).1 i = 0 :=
    halfGrad_discFun_of_mem_slabRegion hx.1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  have h3 : ((1 / (20 * (n + 1)) : ℝ) : ℂ) * (slabDirection n (x 2) * (spaceCoord v).1) =
      -(⟨√(9 / 25 - x 2 ^ 2), x 2⟩ * ⟨v 0, v 1⟩) := by
    have h4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h5 : (spaceCoord v).1 = ⟨v 0, v 1⟩ := rfl
    rw [slabDirection, h5]
    push_cast
    field_simp
  have h6 : (slabVal n x).2 0 = √(9 / 25 - x 2 ^ 2) := rfl
  have h7 : (slabVal n x).2 1 = x 2 := rfl
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (congrArg toPlane h3).symm
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [spunVec, h2, h6, h7] <;> ring
  · refine PiLp.ext fun i => ?_
    fin_cases i
    · simp only [spunVec, h2, h7]
      simp
      generalize √(9 / 25 - x 2 ^ 2) = r at h1 ⊢
      field_simp
    · simp [spunVec, h2, h6]

/-- **The zeros of the combing** lie at the tops and the bottoms of the holes and on the axis. -/
theorem val_of_isCombingZero_bookFrame {x : (isDefining_discFun n).Carrier}
    (hx : height (isDefining_discFun n) x = 0)
    (hz : IsCombingZero (bookFrame n) (height (isDefining_discFun n)) x) :
    ((isDefining_discFun n).val x).2 = 0 ∧ (((isDefining_discFun n).val x).1 0 = 0 ∨
      ∃ k : Fin n, ((isDefining_discFun n).val x).1 0 = (shrink n k.val).re ∧
        |((isDefining_discFun n).val x).1 1| = 1 / (400 * (n + 1))) := by
  have hz' := (isCombingZero_gradTurn_iff _ _ _ x).1 hz
  rw [IsCombingZero, frameGradient_spunFrame] at hz'
  have hA : halfGrad (fun p => discFun n (toPlane.symm p)) ((isDefining_discFun n).val x).1 0 = 0 :=
    neg_eq_zero.1 hz'.1
  have hu : ((isDefining_discFun n).val x).2 = 0 := PiLp.ext fun i => by
    fin_cases i
    · exact hz'.2
    · exact hx
  have hf := (isDefining_discFun n).spinFun_val x
  rw [spinFun, hu, norm_zero, zero_pow two_ne_zero, add_zero] at hf
  set p := ((isDefining_discFun n).val x).1 with hp
  refine ⟨hu, ?_⟩
  by_cases hfar : 3 / 20 < ‖toPlane.symm p - 4 / 5‖
  · left
    rwa [halfGrad_discFun_of_far hfar] at hA
  · right
    have h1 : ∃ k : Fin n, ‖expand n (toPlane.symm p) - k.val‖ ≤ 1 / 20 := by
      by_contra hcon
      push Not at hcon
      have h2 : ‖toPlane.symm p‖ < 1 := by
        have := norm_le_norm_add_norm_sub' (toPlane.symm p) (4 / 5)
        rw [show ‖(4 / 5 : ℂ)‖ = 4 / 5 by norm_num] at this
        linarith
      exact (discFun_neg_iff.2 ⟨h2, hcon⟩).ne hf
    obtain ⟨k, hk⟩ := h1
    have hk' : ‖expand n (toPlane.symm p) - k.val‖ = 1 / 20 :=
      le_antisymm hk ((discFun_nonpos_iff.1 hf.le).2 k)
    have h0 : (0 : ℝ) < n + 1 := by positivity
    rw [(halfGrad_discFun_of_hole (hk.trans_lt (by norm_num))).1, mul_eq_zero, neg_eq_zero] at hA
    have h2 : p 0 - (shrink n k.val).re = 0 := hA.resolve_left (by positivity)
    refine ⟨k, sub_eq_zero.1 h2, ?_⟩
    have h3 : toPlane.symm p - shrink n k.val = (p 1 : ℝ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · simp [re_toPlane_symm, h2]
      · simp [im_toPlane_symm, im_shrink]
    rw [norm_expand_sub_slot, h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at hk'
    rw [eq_div_iff (by positivity)]
    linarith

end FurtherProofs.KuperbergHennings

end
