/-
The twist along a sphere turns the tube of a circle that crosses the sphere once.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.DiscTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.StereoHomotopy
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The twist along a sphere and the tube of a dual circle

A circle crosses a sphere in a 3-manifold once.  The twist along the sphere turns the tube of the
circle once about its core, after the discs have been turned evenly.

## Main definitions

* `InstantonKnot.poleAngle`: the angle by which the twist turns a disc of the tube.
* `InstantonKnot.restAngle`: the angle by which it is turned afterwards.

## Main results

* `InstantonKnot.IsDualTube.exists_turn`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ρ κ ε t s : ℝ}

/-- An angle that goes from `0` to `2π` when `s` goes from `1 - κ` to `1 + κ`. -/
def stepAngle (κ s : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition ((s - 1) / (2 * κ) + 1 / 2)

/-- The angle is smooth. -/
theorem contDiff_stepAngle (κ : ℝ) : ContDiff ℝ ∞ (stepAngle κ) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The angle at the beginning. -/
theorem stepAngle_of_le (hκ : 0 < κ) (h : s ≤ 1 - κ) : stepAngle κ s = 0 := by
  have h1 : (s - 1) / (2 * κ) ≤ -1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [stepAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle at the end. -/
theorem stepAngle_of_ge (hκ : 0 < κ) (h : 1 + κ ≤ s) : stepAngle κ s = 2 * Real.pi := by
  have h1 : 1 / 2 ≤ (s - 1) / (2 * κ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [stepAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Outside of the step the turn is the identity. -/
theorem exp_stepAngle (hκ : 0 < κ) (h : κ < |s - 1|) :
    Complex.exp (stepAngle κ s * Complex.I) = 1 := by
  rcases lt_abs.1 h with h | h
  · rw [stepAngle_of_ge hκ (by linarith)]
    push_cast
    exact Complex.exp_two_pi_mul_I
  · rw [stepAngle_of_le hκ (by linarith), Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The angle by which the twist along the sphere turns the circle of radius `√s` in the disc of the
tube at `t`. -/
def poleAngle (ρ κ t s : ℝ) : ℝ :=
  Real.smoothTransition (2 * t + 2) * stepAngle κ (ρ ^ 2 * s + (1 + t) ^ 2)

/-- The angle near the pole. -/
theorem poleAngle_of_abs_le (hε : ε < 1 / 2) (h : |t| ≤ ε) :
    poleAngle ρ κ t s = stepAngle κ (ρ ^ 2 * s + (1 + t) ^ 2) := by
  rw [poleAngle, Real.smoothTransition.one_of_one_le (by linarith [(abs_le.1 h).1]), one_mul]

/-- The angle behind the sphere. -/
theorem poleAngle_of_ge (hκ : 0 < κ) (hε : κ ≤ ε) (hs : 0 ≤ s) (h : ε ≤ t) :
    poleAngle ρ κ t s = 2 * Real.pi := by
  have h1 : 0 ≤ ρ ^ 2 * s := by positivity
  rw [poleAngle, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    stepAngle_of_ge hκ (by nlinarith)]

/-- The angle before the sphere. -/
theorem poleAngle_of_le (hρ : 0 < ρ) (hρε : 2 * ρ < ε) (hκ : 0 < κ) (hε : κ ≤ ε) (hε1 : ε < 1 / 2)
    (hs : s ≤ 4) (h : t ≤ -ε) : poleAngle ρ κ t s = 0 := by
  rcases le_or_gt t (-1) with ht | ht
  · rw [poleAngle, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h1 : ρ ^ 2 * s ≤ ε ^ 2 := by nlinarith
    have h2 : (1 + t) ^ 2 ≤ (1 - ε) ^ 2 := by nlinarith
    rw [poleAngle, stepAngle_of_le hκ (by nlinarith), mul_zero]

/-- The angle by which the discs of the tube still have to be turned after the twist along the
sphere. -/
def restAngle (ρ κ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 / 5 * (q.2 - 1))) *
    (Complex.arg (Complex.exp (q.1 * Complex.I)) -
      poleAngle ρ κ (Complex.arg (Complex.exp (q.1 * Complex.I))) q.2)

/-- The rest is periodic. -/
theorem restAngle_add (t s : ℝ) : restAngle ρ κ (t + 2 * Real.pi, s) = restAngle ρ κ (t, s) := by
  have h : Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [restAngle, h]

/-- The rest vanishes far from the core. -/
theorem restAngle_of_ge (t : ℝ) (h : (3 / 2) ^ 2 ≤ s) : restAngle ρ κ (t, s) = 0 := by
  rw [restAngle, Real.smoothTransition.one_of_one_le (by norm_num at h ⊢; linarith), sub_self,
    zero_mul]

/-- The rest is smooth. -/
theorem contDiff_restAngle (hρ : 0 < ρ) (hρε : 2 * ρ < ε) (hκ : 0 < κ) (hε : κ ≤ ε)
    (hε1 : ε < 1 / 2) : ContDiff ℝ ∞ fun p : ℝ × ℂ => restAngle ρ κ (p.1, ‖p.2‖ ^ 2) := by
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (p.1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have harg : ∀ z ∈ Complex.slitPlane, ContDiffAt ℝ ∞ Complex.arg z := fun z hz =>
    (Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).congr_of_eventuallyEq
      (.of_forall fun z => (Complex.log_im z).symm)
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have hcut : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      1 - Real.smoothTransition (4 / 5 * (‖p.2‖ ^ 2 - 1)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (hn.sub contDiff_const)))
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases h : Complex.exp (p.1 * Complex.I) ∈ Complex.slitPlane
  · have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => Complex.arg (Complex.exp (p.1 * Complex.I))) p :=
      ContDiffAt.comp p (harg _ h) hexp.contDiffAt
    refine hcut.contDiffAt.mul (ht.sub ?_)
    refine (Real.smoothTransition.contDiff.contDiffAt.comp p
      ((contDiffAt_const.mul ht).add contDiffAt_const)).mul
      ((contDiff_stepAngle κ).contDiffAt.comp p ?_)
    exact (contDiffAt_const.mul hn.contDiffAt).add ((contDiffAt_const.add ht).pow 2)
  · have hre : (Complex.exp (p.1 * Complex.I)).re < 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
      refine lt_of_le_of_ne h.1 fun h0 => Complex.exp_ne_zero (p.1 * Complex.I) (Complex.ext h0 h.2)
    have hs : -Complex.exp (p.1 * Complex.I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.neg_re]; linarith))
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => Complex.arg (-Complex.exp (p.1 * Complex.I))) p :=
      ContDiffAt.comp p (harg _ hs) hexp.neg.contDiffAt
    refine (hcut.contDiffAt.mul (hc.sub (contDiffAt_const (c := Real.pi)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (Complex.continuous_re.comp hexp.continuous)
      continuous_const).mem_nhds hre] with q hq
    replace hq : (Complex.exp (q.1 * Complex.I)).re < 0 := hq
    show _ * _ = _ * _
    rcases le_or_gt (‖q.2‖ ^ 2) 4 with h4 | h4
    · congr 1
      have hpi : Real.pi / 2 < |Complex.arg (Complex.exp (q.1 * Complex.I))| :=
        not_le.1 fun h => hq.not_ge (Complex.abs_arg_le_pi_div_two_iff.1 h)
      have h3 := Real.two_le_pi
      rcases le_or_gt 0 (Complex.exp (q.1 * Complex.I)).im with hi | hi
      · rw [abs_of_nonneg (Complex.arg_nonneg_iff.2 hi)] at hpi
        rw [poleAngle_of_ge hκ hε (sq_nonneg _) (by linarith), Complex.arg_neg_eq_arg_sub_pi_iff.2
          (hi.lt_or_eq.imp_right fun h => ⟨h.symm, hq⟩)]
        ring
      · rw [abs_of_neg (Complex.arg_neg_iff.2 hi)] at hpi
        rw [poleAngle_of_le hρ hρε hκ hε hε1 h4 (by linarith),
          Complex.arg_neg_eq_arg_add_pi_iff.2 (Or.inl hi)]
        ring
    · rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul, zero_mul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {β : EuclideanSpace ℝ (Fin 3) → Y}
  {δ : ℝ} {K : Link (𝓡 3) Y 1} {T : Tube K}

/-- The tube meets a thin shell about the sphere near the pole only. -/
theorem IsDualTube.exists_thin (hT : IsDualTube β T δ ε ρ) (hβ : IsSphereShell o β δ) :
    ∃ κ, 0 < κ ∧ κ ≤ ε ∧ ∀ t w, ε ≤ |t| → |t| ≤ Real.pi → ‖w‖ ≤ 2 →
      T 0 (t, w) ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ} := by
  have hε : 0 < ε := by linarith [hT.pos, hT.lt]
  have hε1 : ε < 1 / 2 := by linarith [hT.le, hβ.lt_one]
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {x | |‖x‖ - 1| < δ}
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let Q : Set (ℝ × ℂ) := {t | ε ≤ |t| ∧ |t| ≤ Real.pi} ×ˢ closedBall 0 2
  have hQ : IsCompact Q := by
    refine IsCompact.prod ?_ (isCompact_closedBall _ _)
    refine (isCompact_Icc (a := -Real.pi) (b := Real.pi)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs
        continuous_const)) fun t ht => abs_le.1 ht.2
  have hU : IsOpen (W ∩ β ⁻¹' (T 0 '' Q)ᶜ) :=
    ContinuousOn.isOpen_inter_preimage (fun x hx =>
      (hβ.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt) hWo
      (hQ.image (T.contMDiff 0).continuous).isClosed.isOpen_compl
  have hS : sphere 0 1 ⊆ W ∩ β ⁻¹' (T 0 '' Q)ᶜ := fun x hx => ⟨by
    show |‖x‖ - 1| < δ
    rw [mem_sphere_zero_iff_norm.1 hx, sub_self, abs_zero]
    exact hβ.pos, fun ⟨⟨t, w⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩ =>
      hT.notMem t w h1 h2 (mem_closedBall_zero_iff.1 h3) ⟨x, hx, h4.symm⟩⟩
  obtain ⟨r, hr, hrU⟩ := (isCompact_sphere _ _).exists_thickening_subset_open hU hS
  refine ⟨min ε (r / 2), lt_min hε (by linarith), min_le_left _ _, ?_⟩
  rintro t w h1 h2 h3 ⟨x, hx, h4⟩
  have h5 : |‖x‖ - 1| ≤ min ε (r / 2) := (abs_norm_sub_one_le x).trans hx
  have h6 : ‖x‖ ≠ 0 := by linarith [(abs_le.1 (h5.trans (min_le_left _ _))).1]
  have h7 : x ∈ thickening r (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine mem_thickening_iff.2 ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6]
    · have h8 : ‖x - ‖x‖⁻¹ • x‖ = |‖x‖ - 1| := by
        rw [show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, ← abs_norm x, ← abs_mul, abs_norm, sub_mul, one_mul,
          inv_mul_cancel₀ h6]
      rw [dist_eq_norm, h8]
      linarith [h5.trans (min_le_right _ _)]
  exact (hrU h7).2 ⟨(t, w), ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.2 h3⟩, h4.symm⟩

/-- The tube near the pole, in the coordinates. -/
theorem norm_sq_tubePoint (ρ t : ℝ) (w : ℂ) :
    ‖(!₂[ρ * w.re, ρ * w.im, 1 + t] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      ρ ^ 2 * ‖w‖ ^ 2 + (1 + t) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Fin.sum_univ_three]
  ring

omit [T2Space Y] in
/-- The twist along the sphere turns the discs of the tube. -/
theorem IsDualTube.twist_apply (hT : IsDualTube β T δ ε ρ) (hβ : IsSphereShell o β δ)
    (hκ : 0 < κ) (hκε : κ ≤ ε) (hthin : ∀ t w, ε ≤ |t| → |t| ≤ Real.pi → ‖w‖ ≤ 2 →
      T 0 (t, w) ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}) {Θ : Y → Y}
    (hΘ : ∀ x, |‖x‖ - 1| < δ → Θ (β x) = β (shellTurn (stepAngle κ) x))
    (hΘ1 : ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, Θ y = y) {w : ℂ} (ht : |t| ≤ Real.pi)
    (hw : ‖w‖ ≤ 2) : Θ (T 0 (t, w)) =
      T 0 (t, w * Complex.exp (poleAngle ρ κ t (‖w‖ ^ 2) * Complex.I)) := by
  have hε1 : ε < 1 / 2 := by linarith [hT.le, hβ.lt_one]
  have hw2 : ‖w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
  rcases le_total |t| ε with h | h
  · have hx := norm_sq_tubePoint ρ t w
    set x : EuclideanSpace ℝ (Fin 3) := !₂[ρ * w.re, ρ * w.im, 1 + t] with hxd
    have hε : 0 < ε := by linarith [hT.pos, hT.lt]
    have h1 : 0 ≤ ρ ^ 2 * ‖w‖ ^ 2 := by positivity
    have h2 : ρ ^ 2 * ‖w‖ ^ 2 ≤ ε ^ 2 := by nlinarith [hT.pos, hT.lt]
    have h3 := abs_le.1 h
    have hxδ : |‖x‖ - 1| < δ := by
      refine abs_lt.2 ⟨?_, ?_⟩
      · by_contra! h4
        nlinarith [norm_nonneg x, hT.le]
      · by_contra! h4
        nlinarith [norm_nonneg x, hT.le]
    rw [hT.apply_eq t w h hw, ← hxd, hΘ x hxδ, hT.apply_eq t _ h (by
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]), shellTurn, hx,
      poleAngle_of_abs_le hε1 h]
    congr 1
    ext i
    fin_cases i <;> simp [mulAxis, hxd] <;> ring
  · rw [hΘ1 _ (hthin t w h ht hw)]
    rcases le_abs.1 h with h | h
    · rw [poleAngle_of_ge hκ hκε (sq_nonneg _) h]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
    · rw [poleAngle_of_le hT.pos hT.lt hκ hκε hε1 hw2 (by linarith), Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one]

/-- **The twist along a sphere turns the tube of a dual circle.**  The diffeomorphism keeps the
classes of maps to the circle, and off the tube it is homotopic to the identity in the complement of
the circle. -/
theorem IsDualTube.exists_turn [CompactSpace Y] [ConnectedSpace Y] (hT : IsDualTube β T δ ε ρ)
    (hβ : IsSphereShell o β δ) :
    ∃ Θ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, o.Preserves o Θ ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → Θ (T 0 p) = turnedTube (T 0) 1 p) ∧
      (∀ η : Y → ℂ, Continuous η → (∀ y, ‖η y‖ = 1) → (∃ g : ℝ → ℝ, Continuous g ∧
        g.Periodic (2 * Real.pi) ∧ ∀ t, η (K 0 t) = Complex.exp (g t * Complex.I)) →
          SameClassOn univ η (η ∘ Θ)) ∧
      ∃ H : ℝ × Y → Y, ContinuousOn H (Icc 0 1 ×ˢ (T 0 '' {p | ‖p.2‖ < 2})ᶜ) ∧
        ∀ y ∉ T 0 '' {p | ‖p.2‖ < 2}, H (0, y) = y ∧ H (1, y) = Θ y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, H (s, y) ∉ range (K 0) := by
  have hε1 : ε < 1 / 2 := by linarith [hT.le, hβ.lt_one]
  obtain ⟨κ, hκ, hκε, hthin⟩ := hT.exists_thin hβ
  have hκδ : κ < δ := by linarith [hT.le, hT.pos, hT.lt]
  obtain ⟨Θ₁, hΘ, hΘ1⟩ := hβ.exists_shellTwist (contDiff_stepAngle κ) hκδ fun s => exp_stepAngle hκ
  obtain ⟨Θ₂, hΨ, hΨ1, hΨc⟩ := exists_discTurn T
    (contDiff_restAngle hT.pos hT.lt hκ hκε hε1) restAngle_add (R := 3 / 2) (by norm_num)
    fun t s => restAngle_of_ge t
  -- the tube, with the first coordinate between `-π` and `π`
  have harg : ∀ t w, T 0 (t, w) = T 0 (Complex.arg (Complex.exp (t * Complex.I)), w) := fun t w =>
    (T.apply_arg_exp 0 t w).symm
  have htube : ∀ t w, ‖w‖ ≤ 2 → Θ₁ (T 0 (t, w)) = T 0 (t, w * Complex.exp
      (poleAngle ρ κ (Complex.arg (Complex.exp (t * Complex.I))) (‖w‖ ^ 2) * Complex.I)) :=
    fun t w hw => by
      rw [harg t w, harg t]
      exact hT.twist_apply hβ hκ hκε hthin hΘ hΘ1 (Complex.abs_arg_le_pi _) hw
  refine ⟨Θ₁.trans Θ₂, fun y => ?_, fun p hp => ?_, fun η hη h1 _ => ?_, ?_⟩
  · -- at a point of the disc over `ε` it is the identity
    have hε : 0 < ε := hκ.trans_le hκε
    have hC : IsClosed (β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}) :=
      Manifold.isClosed_image_of_isLocalDiffeomorphAt hβ.isLocalDiffeomorphAt (isCompact_shell κ)
        fun x hx => ((abs_norm_sub_one_le x).trans hx).trans_lt hκδ
    have hy₀ : T 0 (ε, 2) ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ} :=
      hthin ε 2 (le_abs_self _) (by rw [abs_of_pos hε]; linarith [Real.two_le_pi]) (by simp)
    have hid : ⇑(Θ₁.trans Θ₂) =ᶠ[𝓝 (T 0 (ε, 2))] id := by
      filter_upwards [hC.isOpen_compl.mem_nhds hy₀, (T.isOpenMap 0 _ (isOpen_lt continuous_const
        (continuous_snd.norm))).mem_nhds ⟨(ε, 2), show (3 / 2 : ℝ) < ‖(2 : ℂ)‖ by norm_num, rfl⟩]
        with y hy hy'
      obtain ⟨p, hp, rfl⟩ := hy'
      show Θ₂ (Θ₁ _) = _
      rw [hΘ1 _ hy]
      refine hΨ1 _ fun ⟨q, hq, e⟩ => ?_
      have hpq : q.2 = p.2 := T.disc_eq_of_apply_eq (i := 0) (s := q.1) (t := p.1) e
      rw [mem_ofPred_eq, hpq] at hq
      exact hq.not_gt hp
    exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun y _ => (Θ₁.trans Θ₂).isLocalDiffeomorph y) (mem_univ _)
      ((o.preservesAt_id _).congr_of_eventuallyEq hid.symm) (mem_univ y)
  · have h1 : ‖p.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hp
    have h2 : Complex.exp (Complex.arg (Complex.exp (p.1 * Complex.I)) * Complex.I) =
        Complex.exp (p.1 * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (p.1 * Complex.I))
      rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at this
    show Θ₂ (Θ₁ (T 0 (p.1, p.2))) = _
    rw [htube _ _ (by linarith), hΨ, discTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      restAngle, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul, mul_assoc,
      ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel, h2, turnedTube,
      Int.cast_one, one_mul]
  · exact (hΨc η hη h1).trans (hβ.sameClassOn_comp (contDiff_stepAngle κ).continuous hκ hκδ
      (fun s => exp_stepAngle hκ) hΘ hΘ1 (hη.comp Θ₂.continuous) fun y => h1 _)
  · obtain ⟨H, hH, hH01, hHid, hHβ⟩ := hβ.exists_homotopy (contDiff_stepAngle κ).continuous hκδ
      (fun s => exp_stepAngle hκ) hΘ hΘ1
    have hpole : ∀ y ∉ T 0 '' {p | ‖p.2‖ < 2}, ∀ x, |‖x‖ ^ 2 - 1| ≤ κ → β x = y → x 2 ≠ ‖x‖ := by
      rintro y hy x hx rfl hx2
      have h2 : |‖x‖ - 1| ≤ ε := ((abs_norm_sub_one_le x).trans hx).trans hκε
      have h3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]
      rw [hx2] at h3
      have h4 : x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (x 1)])
      have h5 : x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (x 0)])
      refine hy ⟨(‖x‖ - 1, 0), by simp, ?_⟩
      rw [hT.apply_eq _ _ h2 (by simp)]
      congr 1
      ext i
      fin_cases i <;> simp [h4, h5, hx2]
    refine ⟨H, fun q hq => ?_, fun y hy =>
      ⟨(hH01 y).1, (hH01 y).2.trans (hΨ1 _ ?_).symm, fun s _ => ?_⟩⟩
    · exact (hH q.1 q.2 fun ⟨x, ⟨hx, hx2⟩, e⟩ => hpole q.2 hq.2 x hx e hx2).continuousWithinAt
    · rintro ⟨q, hq, e⟩
      set G := poleAngle ρ κ (Complex.arg (Complex.exp (q.1 * Complex.I))) (‖q.2‖ ^ 2) with hG
      have h2 : ‖q.2 * Complex.exp (-(G * Complex.I))‖ = ‖q.2‖ := by
        rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hq2 : ‖q.2‖ ≤ 3 / 2 := hq
      refine hy ⟨(q.1, q.2 * Complex.exp (-(G * Complex.I))), ?_, Θ₁.injective ?_⟩
      · show ‖_‖ < 2
        rw [h2]
        linarith
      · show Θ₁ (T 0 _) = Θ₁ y
        rw [htube _ _ (by rw [h2]; linarith), h2, ← hG, mul_assoc, ← Complex.exp_add,
          neg_add_cancel, Complex.exp_zero, mul_one]
        exact e
    · by_cases hyC : y ∈ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}
      · obtain ⟨x, hx, rfl⟩ := hyC
        obtain ⟨z, hz, hzx, hz2⟩ := hHβ s x hx
          (lt_of_le_of_ne (abs_le.1 (abs_apply_two_le x)).2 (hpole _ hy x hx rfl))
        rw [hz]
        rintro ⟨t, ht⟩
        rw [← T.core 0 t, harg] at ht
        set τ := Complex.arg (Complex.exp (t * Complex.I))
        have hzC : |‖z‖ ^ 2 - 1| ≤ κ := by rwa [hzx]
        have hτ : |τ| ≤ ε := by
          by_contra! h
          exact hthin τ 0 h.le (Complex.abs_arg_le_pi _) (by simp) ⟨z, hzC, ht.symm⟩
        rw [hT.apply_eq τ 0 hτ (by simp)] at ht
        have h2 := norm_sq_tubePoint ρ τ 0
        have h3 := abs_le.1 hτ
        set v : EuclideanSpace ℝ (Fin 3) := !₂[ρ * (0 : ℂ).re, ρ * (0 : ℂ).im, 1 + τ] with hv
        have h4 : ‖v‖ = 1 + τ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 ?_
          rw [h2, norm_zero]
          ring
        have h5 : v = z := hβ.injOn
          (show |‖v‖ - 1| < δ by rw [h4, add_sub_cancel_left]; linarith [hT.le, hT.pos, hT.lt])
          (((abs_norm_sub_one_le z).trans hzC).trans_lt hκδ) ht
        rw [← h5, h4] at hz2
        exact hz2.ne rfl
      · rw [hHid s y hyC]
        rintro ⟨t, rfl⟩
        exact hy ⟨(t, 0), by simp, T.core 0 t⟩

end FurtherProofs.InstantonKnot

end
