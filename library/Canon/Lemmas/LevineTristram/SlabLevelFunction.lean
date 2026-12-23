/-
The complex function whose negative values cut out the level of a slab surface.
-/
import Canon.Lemmas.Analysis.CircleValuedArg
import Canon.Lemmas.Analysis.CircleValuedSard
import Canon.Lemmas.Knot.RayLevelShift
import Canon.Lemmas.LevineTristram.SlabFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The level function of a slab surface

The defining function of a slab surface is changed in phase so that outside the slab its values
in `ℝ_{≤0}` are taken exactly on a Seifert surface of each knot, and inside the slab `-1` is a
regular direction: next to the ends this is kept by small changes of phase, and in the middle
Sard's theorem gives a regular one among them.

## Main results

* `Knot.exists_pos_regular_slices`: regular slices stay regular under small changes.
* `Knot.exists_levelFunction_of_phases`: the regular level, given the changes at the ends.
* `Knot.SlabSurface.exists_levelFunction`: the level function of a surface between two knots.
* `Knot.SlabSurface.exists_levelFunction_bottom_empty`: that of a surface bounded by one knot.
-/

open Set Filter
open scoped ContDiff Manifold Topology ComplexConjugate

noncomputable section

namespace Knot

/-- The phase of a complex number shifted by the angle `c`. -/
def phaseShift (c : ℝ) (z : ℂ) : ℂ := Complex.exp (c * Complex.I) * z

/-- A phase shift is zero only at zero. -/
theorem phaseShift_eq_zero_iff {c : ℝ} {z : ℂ} : phaseShift c z = 0 ↔ z = 0 := by
  simp [phaseShift, Complex.exp_ne_zero]

/-- The phase shift by zero. -/
theorem phaseShift_zero (z : ℂ) : phaseShift 0 z = z := by simp [phaseShift]

/-- A complex number is a positive multiple of `-1` exactly when it is negative. -/
theorem exists_pos_eq_smul_neg_one_iff {z : ℂ} :
    (∃ r : ℝ, 0 < r ∧ z = r • (-1 : ℂ)) ↔ z.im = 0 ∧ z.re < 0 := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp [hr]
  · rintro ⟨h1, h2⟩
    exact ⟨-z.re, neg_pos.2 h2, Complex.ext (by simp) (by simp [h1])⟩

/-- The values in `ℝ_{≤0}` of a function with zero set `C` are taken on the union of `C` with its
ray level at `-1`. -/
theorem union_rayLevel_neg_one {Φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hzero : ∀ x, Φ x = 0 ↔ x ∈ C) :
    C ∪ rayLevel Φ (-1) = {x | (Φ x).im = 0 ∧ (Φ x).re ≤ 0} := by
  ext x
  rw [mem_union, ← hzero, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · simp [h]
    · obtain ⟨h1, h2⟩ := exists_pos_eq_smul_neg_one_iff.1 h
      exact ⟨h1, h2.le⟩
  · rintro ⟨h1, h2⟩
    rcases h2.eq_or_lt with h | h
    · exact Or.inl (Complex.ext h h1)
    · exact Or.inr (exists_pos_eq_smul_neg_one_iff.2 ⟨h1, h⟩)

/-- If the imaginary part of a function has non-zero differential on a slice, it has on the
whole. -/
theorem fderiv_ne_zero_of_slice {W : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hW : DifferentiableAt ℝ W (x, t)) (h : fderiv ℝ (fun y => W (y, t)) x ≠ 0) :
    fderiv ℝ W (x, t) ≠ 0 := fun h0 => by
  refine h ?_
  have := (hW.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
  rw [show (fun y => W (y, t)) = W ∘ fun y => (y, t) from rfl, this, h0,
    ContinuousLinearMap.zero_comp]

/-- **Regular slices stay regular.**  If the values in `ℝ_{≤0}` of a smooth function on the
slice at the height `t₀` are regular for its imaginary part, they are regular in a ball on the
slices near it after small phase shifts. -/
theorem exists_pos_regular_slices {v : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (t₀ R : ℝ)
    (h : ∀ x, (v (x, t₀)).im = 0 → (v (x, t₀)).re ≤ 0 →
      fderiv ℝ (fun y => (v (y, t₀)).im) x ≠ 0) :
    ∃ ε > 0, ∀ x t c, ‖x‖ ≤ R → |t - t₀| ≤ ε → |c| ≤ ε → (phaseShift c (v (x, t))).im = 0 →
      (phaseShift c (v (x, t))).re ≤ 0 →
        fderiv ℝ (fun y => (phaseShift c (v (y, t))).im) x ≠ 0 := by
  let W : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℂ := fun q => phaseShift q.2.2 (v (q.1, q.2.1))
  have hW : ContDiff ℝ ∞ W := by
    simp only [W, phaseShift]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul
      contDiff_const).cexp.mul (hv.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hWi : ContDiff ℝ ∞ fun q => (W q).im := Complex.imCLM.contDiff.comp hW
  let D : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun q =>
    (fderiv ℝ (fun q => (W q).im) q).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))
  have hDc : Continuous D := (hWi.continuous_fderiv (by simp)).clm_comp continuous_const
  have hD : ∀ x t c, D (x, t, c) = fderiv ℝ (fun y => (phaseShift c (v (y, t))).im) x :=
    fun x t c =>
    (((hWi.differentiable (by simp) (x, t, c)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (t, c))).fderiv).symm
  obtain ⟨bad, hbad⟩ : ∃ bad : Set (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ), bad =
      (Metric.closedBall 0 R ×ˢ Metric.closedBall (t₀, (0 : ℝ)) 1) ∩
        {q | (W q).im = 0 ∧ (W q).re ≤ 0 ∧ D q = 0} := ⟨_, rfl⟩
  have hbc : IsCompact (Prod.snd '' bad) := by
    refine IsCompact.image ?_ continuous_snd
    rw [hbad]
    exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_eq (Complex.continuous_im.comp hW.continuous) continuous_const).inter
        ((isClosed_le (Complex.continuous_re.comp hW.continuous) continuous_const).inter
          (isClosed_eq hDc continuous_const)))
  have h0 : (t₀, (0 : ℝ)) ∉ Prod.snd '' bad := by
    rintro ⟨⟨x, q⟩, hq, rfl : q = _⟩
    rw [hbad] at hq
    obtain ⟨h1, h2, h3⟩ := hq.2
    simp only [W, phaseShift_zero] at h1 h2
    refine h x h1 h2 ?_
    rw [hD] at h3
    simpa only [phaseShift_zero] using h3
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbc.isClosed.isOpen_compl _ h0
  refine ⟨min (ε / 2) 1, by positivity, fun x t c hx ht hc h1 h2 h3 => ?_⟩
  have hd : dist (t, c) (t₀, (0 : ℝ)) ≤ min (ε / 2) 1 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_le ht hc
  refine hball (show (t, c) ∈ Metric.ball (t₀, (0 : ℝ)) ε by
    rw [Metric.mem_ball]; linarith [min_le_left (ε / 2) 1]) ⟨(x, t, c), ?_, rfl⟩
  rw [hbad]
  exact ⟨⟨mem_closedBall_zero_iff.2 hx, hd.trans (min_le_right _ _)⟩, h1, h2,
    by rw [hD]; exact h3⟩

/-- At a negative value, a regular value of the argument is a regular zero of the imaginary
part. -/
theorem fderiv_im_ne_zero_of_isRegularValueOn {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {δ : ℝ}
    (hw : ContDiff ℝ ∞ w) {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ Ω)
    (hc : AddCircle.IsRegularValueOn
      (fun q => (w q).arg : EuclideanSpace ℝ (Fin 3) × ℝ → AddCircle (2 * Real.pi)) Ω
      ((Real.pi - δ : ℝ) : AddCircle (2 * Real.pi)))
    (him : (phaseShift δ (w p)).im = 0) (hre : (phaseShift δ (w p)).re < 0) :
    fderiv ℝ (fun q => (phaseShift δ (w q)).im) p ≠ 0 := by
  intro h0
  let r : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ := fun q => -phaseShift δ (w q)
  have hr : ContDiff ℝ ∞ r := (contDiff_const.mul hw).neg
  have hU : IsOpen {q | r q ∈ Complex.slitPlane} := Complex.isOpen_slitPlane.preimage hr.continuous
  have hpU : r p ∈ Complex.slitPlane := Or.inl (by simp [r, hre])
  have hlog : ∀ q, r q ∈ Complex.slitPlane → ContDiffAt ℝ ∞ (fun q => (Complex.log (r q)).im) q :=
    fun q hq => Complex.imCLM.contDiff.contDiffAt.comp q
      (ContDiffAt.comp q ((Complex.contDiffAt_log hq).restrict_scalars ℝ) hr.contDiffAt)
  -- a lift of the argument near the point
  have hlift : ∀ q, r q ∈ Complex.slitPlane →
      ((Real.pi - δ + (Complex.log (r q)).im : ℝ) : AddCircle (2 * Real.pi)) =
        ((w q).arg : AddCircle (2 * Real.pi)) := fun q hq => by
    have hw0 : w q ≠ 0 := fun h => Complex.slitPlane_ne_zero hq (by simp [r, phaseShift, h])
    have h1 : w q = -Complex.exp ((-δ : ℝ) * Complex.I) * r q := by
      simp only [r, phaseShift, mul_neg, neg_mul, neg_neg]
      rw [← mul_assoc, ← Complex.exp_add]
      simp
    have h2 : ((w q).arg : Real.Angle) = Real.pi - δ + (r q).arg := by
      rw [h1, Complex.arg_mul_coe_angle (neg_ne_zero.2 (Complex.exp_ne_zero _))
        (Complex.slitPlane_ne_zero hq), Complex.arg_neg_coe_angle (Complex.exp_ne_zero _),
        Complex.arg_exp, Real.Angle.coe_toIocMod]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero, Real.Angle.coe_neg]
      abel
    rw [Complex.log_im]
    exact (by rw [h2, Real.Angle.coe_add, Real.Angle.coe_sub] :
      ((Real.pi - δ + (r q).arg : ℝ) : Real.Angle) = (w q).arg)
  have harg : (r p).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp [r]; linarith, by simp [r, him]⟩
  refine hc p hp ?_ {q | r q ∈ Complex.slitPlane}
    (fun q => Real.pi - δ + (Complex.log (r q)).im) hU hpU
    (fun q hq => (contDiffAt_const.add (hlog q hq)).contDiffWithinAt) hlift ?_
  · exact (hlift p hpU).symm.trans (by rw [Complex.log_im, harg, add_zero])
  · have hd : HasFDerivAt r (fderiv ℝ r p) p := (hr.differentiable (by simp) p).hasFDerivAt
    have hl : HasFDerivAt Complex.log
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (r p)⁻¹)).restrictScalars ℝ) (r p) :=
      ((Complex.hasStrictDerivAt_log hpU).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have h3 := ((Complex.imCLM.hasFDerivAt.comp p (hl.comp p hd)).const_add (Real.pi - δ)).fderiv
    refine (Eq.trans ?_ h3).trans ?_
    · rfl
    · refine ContinuousLinearMap.ext fun q => ?_
      have h4 : (fderiv ℝ r p q).im = 0 := by
        have h5 : fderiv ℝ (fun q => (r q).im) p q = (fderiv ℝ r p q).im := by
          rw [show fderiv ℝ (fun q => (r q).im) p = _ from
            (Complex.imCLM.hasFDerivAt.comp p hd).fderiv]
          rfl
        rw [← h5, show (fun q => (r q).im) = fun q => -(phaseShift δ (w q)).im from rfl,
          fderiv_fun_neg, h0]
        simp
      have h6 : (r p).im = 0 := by simp [r, him]
      simp [Complex.mul_im, h4, Complex.inv_im, h6]

variable {n₀ n₁ g : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- **The level function, given the changes at the ends.**  Let `u` be smooth with simple zeros,
`1` far away and independent of the height outside the slab, and let the phases `g₀`, `g₁` with
compact support make the values in `ℝ_{≤0}` on the slices `0`, `1` regular for the imaginary
part.  Then a change of phase of `u` keeps all this, agrees with those changes outside the slab
and makes these values regular everywhere. -/
theorem exists_levelFunction_of_phases {u : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hu₀ : ∀ x t, t ≤ 0 → u (x, t) = u (x, 0)) (hu₁ : ∀ x t, 1 ≤ t → u (x, t) = u (x, 1))
    {R : ℝ} (huR : ∀ x t, R ≤ ‖x‖ → u (x, t) = 1)
    (hureg : ∀ p, u p = 0 → Function.Surjective (fderiv ℝ u p))
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hg₀ : ContDiff ℝ ∞ g₀) (hg₀s : HasCompactSupport g₀)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₁s : HasCompactSupport g₁)
    (hreg₀ : ∀ x, (phaseShift (g₀ x) (u (x, 0))).im = 0 → (phaseShift (g₀ x) (u (x, 0))).re ≤ 0 →
      fderiv ℝ (fun y => (phaseShift (g₀ y) (u (y, 0))).im) x ≠ 0)
    (hreg₁ : ∀ x, (phaseShift (g₁ x) (u (x, 1))).im = 0 → (phaseShift (g₁ x) (u (x, 1))).re ≤ 0 →
      fderiv ℝ (fun y => (phaseShift (g₁ y) (u (y, 1))).im) x ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ, ContDiff ℝ ∞ w ∧ (∀ p, w p = 0 ↔ u p = 0) ∧
      (∀ x t, t ≤ 0 → w (x, t) = phaseShift (g₀ x) (u (x, 0))) ∧
      (∀ x t, 1 ≤ t → w (x, t) = phaseShift (g₁ x) (u (x, 1))) ∧
      (∃ R, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1) ∧
      (∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p)) ∧
      ∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0 := by
  -- a radius beyond which the function is `1` and the phases vanish
  obtain ⟨R₁, hR₁⟩ := (hg₀s.isBounded.union hg₁s.isBounded).subset_closedBall 0
  obtain ⟨Q, hQ0, hQR, hQR₁⟩ : ∃ Q : ℝ, 0 < Q ∧ R ≤ Q ∧ R₁ < Q :=
    ⟨max (max R R₁) 0 + 1, by positivity, by linarith [le_max_left R R₁, le_max_left (max R R₁) 0],
      by linarith [le_max_right R R₁, le_max_left (max R R₁) 0]⟩
  have hg0 : ∀ x, Q ≤ ‖x‖ → g₀ x = 0 ∧ g₁ x = 0 := fun x hx => by
    have hn : x ∉ tsupport g₀ ∪ tsupport g₁ := fun h => by
      have := mem_closedBall_zero_iff.1 (hR₁ h)
      linarith
    rw [mem_union, not_or] at hn
    exact ⟨image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2⟩
  -- the changes at the ends
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ, φ = fun p =>
      Real.smoothTransition (1 - 2 * p.2) * g₀ p.1 +
      Real.smoothTransition (2 * p.2 - 1) * g₁ p.1 := ⟨_, rfl⟩
  have hφs : ContDiff ℝ ∞ φ := by rw [hφ]; fun_prop
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ, v = fun p => phaseShift (φ p) (u p) :=
      ⟨_, rfl⟩
  have hvs : ContDiff ℝ ∞ v := by
    rw [hv]
    exact ((Complex.ofRealCLM.contDiff.comp hφs).mul contDiff_const).cexp.mul hu
  have hv₀ : ∀ x t, t ≤ 0 → v (x, t) = phaseShift (g₀ x) (u (x, 0)) := fun x t ht => by
    simp only [hv, hφ, hu₀ x t ht,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 1 - 2 * t by linarith),
      Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith), one_mul, zero_mul,
      add_zero]
  have hv₁ : ∀ x t, 1 ≤ t → v (x, t) = phaseShift (g₁ x) (u (x, 1)) := fun x t ht => by
    simp only [hv, hφ, hu₁ x t ht,
      Real.smoothTransition.zero_of_nonpos (show 1 - 2 * t ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith), one_mul, zero_mul,
      zero_add]
  have hvQ : ∀ x t, Q ≤ ‖x‖ → v (x, t) = 1 := fun x t hx => by
    simp [hv, hφ, hg0 x hx, huR x t (hQR.trans hx), phaseShift]
  obtain ⟨ε₀, hε₀, hnear₀⟩ := exists_pos_regular_slices hvs 0 Q (fun x => by
    simp only [hv₀ _ 0 le_rfl]; exact hreg₀ x)
  obtain ⟨ε₁, hε₁, hnear₁⟩ := exists_pos_regular_slices hvs 1 Q (fun x => by
    simp only [hv₁ _ 1 le_rfl]; exact hreg₁ x)
  obtain ⟨ε, hε, hεa, hεb, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ 1 / 4 :=
    ⟨min ε₀ (min ε₁ (1 / 4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- a small regular direction
  obtain ⟨c, ⟨θ, hθ, rfl⟩, hcreg⟩ := AddCircle.exists_mem_isRegularValueOn
    (AddCircle.hasSmoothLiftsOn_arg isOpen_univ hvs.contDiffOn)
    (I := ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Ioo (Real.pi - ε) (Real.pi + ε))
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo) ((nonempty_Ioo.2 (by linarith)).image _)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.pi - θ := ⟨_, rfl⟩
  have hδε : |δ| ≤ ε := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  replace hcreg : AddCircle.IsRegularValueOn (fun q => (v q).arg : EuclideanSpace ℝ (Fin 3) × ℝ →
      AddCircle (2 * Real.pi))
      (univ ∩ {q | v q ≠ 0}) ((Real.pi - δ : ℝ) : AddCircle (2 * Real.pi)) := by
    rwa [hδ, sub_sub_cancel]
  -- the change in the middle
  let τ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨Q, Q + 1, hQ0, by linarith⟩
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun t =>
      Real.smoothTransition (t / ε) * Real.smoothTransition ((1 - t) / ε) := ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by rw [hχdef]; fun_prop
  have hχ01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t => by
    rw [hχdef]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ0 : ∀ t, t ≤ 0 ∨ 1 ≤ t → χ t = 0 := fun t ht => by
    rw [hχdef]
    rcases ht with ht | ht
    · simp [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le)]
    · simp [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show 1 - t ≤ 0 by linarith) hε.le)]
  have hχ1 : ∀ t, ε ≤ t → t ≤ 1 - ε → χ t = 1 := fun t h1 h2 => by
    rw [hχdef]
    simp [Real.smoothTransition.one_of_one_le ((one_le_div hε).2 h1),
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith : ε ≤ 1 - t))]
  let ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p => δ * χ p.2 * τ p.1
  have hψs : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (hχs.comp contDiff_snd)).mul (τ.contDiff.comp contDiff_fst)
  have hψb : ∀ p, |ψ p| ≤ ε := fun p => by
    have h1 : |χ p.2 * τ p.1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hχ01 _).1, abs_of_nonneg τ.nonneg]
      exact mul_le_one₀ (hχ01 _).2 τ.nonneg τ.le_one
    calc |ψ p| = |δ| * |χ p.2 * τ p.1| := by simp only [ψ, ← abs_mul, mul_assoc]
      _ ≤ ε * 1 := mul_le_mul hδε h1 (abs_nonneg _) hε.le
      _ = ε := mul_one ε
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ, w = fun p => phaseShift (ψ p) (v p) :=
      ⟨_, rfl⟩
  have hws : ContDiff ℝ ∞ w := by
    rw [hw]
    exact ((Complex.ofRealCLM.contDiff.comp hψs).mul contDiff_const).cexp.mul hvs
  have hwe : ∀ x t, (t ≤ 0 ∨ 1 ≤ t) → w (x, t) = v (x, t) := fun x t ht => by
    simp [hw, ψ, hχ0 t ht, phaseShift_zero]
  have hw0 : ∀ p, w p = 0 ↔ u p = 0 := fun p => by
    simp [hw, hv, phaseShift_eq_zero_iff]
  have hwreg : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p) := fun p hp => by
    have hwu : w = fun q =>
        Complex.exp (ψ q * Complex.I) * Complex.exp (φ q * Complex.I) * u q := by
      funext q; simp [hw, hv, phaseShift, mul_assoc]
    have hk : DifferentiableAt ℝ
        (fun q => Complex.exp (ψ q * Complex.I) * Complex.exp (φ q * Complex.I)) p :=
      ((((Complex.ofRealCLM.contDiff.comp hψs).mul contDiff_const).cexp).mul
        (((Complex.ofRealCLM.contDiff.comp hφs).mul contDiff_const).cexp)).differentiable
          (by simp) p
    intro z
    rw [hwu, fderiv_fun_mul hk (hu.differentiable (by simp) p)]
    obtain ⟨q, hq⟩ := hureg p ((hw0 p).1 hp)
      (z / (Complex.exp (ψ p * Complex.I) * Complex.exp (φ p * Complex.I)))
    refine ⟨q, ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, (hw0 p).1 hp, zero_mul, add_zero, hq]
    field_simp
  refine ⟨w, hws, hw0,
    fun x t ht => by rw [hwe x t (Or.inl ht), hv₀ x t ht],
    fun x t ht => by rw [hwe x t (Or.inr ht), hv₁ x t ht],
    ⟨Q + 1, fun x t hx => by
      have : τ x = 0 := τ.zero_of_le_dist (by simpa using hx)
      simp [hw, ψ, this, phaseShift_zero, hvQ x t (by linarith)]⟩,
    hwreg, fun p him hre => ?_⟩
  obtain ⟨x, t⟩ := p
  have hx : ‖x‖ < Q := by
    by_contra hx
    rw [not_lt] at hx
    have h1 : (w (x, t)).re = Real.cos (ψ (x, t)) := by
      simp [hw, hvQ x t hx, phaseShift, Complex.exp_ofReal_mul_I_re]
    rw [h1] at hre
    have h2 := hψb (x, t)
    rw [abs_le] at h2
    linarith [Real.cos_pos_of_mem_Ioo (x := ψ (x, t))
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
  have hτ : ∀ᶠ y in 𝓝 x, τ y = 1 := τ.eventuallyEq_one_of_mem_ball (by simpa using hx)
  have hslice : ((fun y => (w (y, t)).im) =ᶠ[𝓝 x]
      fun y => (phaseShift (δ * χ t) (v (y, t))).im) := by
    filter_upwards [hτ] with y hy
    simp [hw, ψ, hy]
  have hval : w (x, t) = phaseShift (δ * χ t) (v (x, t)) := by
    simp [hw, ψ, hτ.self_of_nhds]
  have hδχ : |δ * χ t| ≤ ε := by
    rw [abs_mul, abs_of_nonneg (hχ01 t).1]
    nlinarith [abs_nonneg δ, hχ01 t]
  have hWd : DifferentiableAt ℝ (fun q => (w q).im) (x, t) :=
    (Complex.imCLM.contDiff.comp hws).differentiable (by simp) _
  rw [hval] at him hre
  by_cases hlow : t ≤ ε
  · refine fderiv_ne_zero_of_slice hWd ?_
    rw [hslice.fderiv_eq]
    by_cases hneg : t ≤ 0
    · simp only [hχ0 t (Or.inl hneg), mul_zero, phaseShift_zero] at him hre ⊢
      simp only [hv₀ _ t hneg] at him hre ⊢
      exact hreg₀ x him hre
    · exact hnear₀ x t _ hx.le (by rw [sub_zero, abs_of_pos (not_le.1 hneg)]; linarith)
        (hδχ.trans hεa) him hre
  by_cases hhigh : 1 - ε ≤ t
  · refine fderiv_ne_zero_of_slice hWd ?_
    rw [hslice.fderiv_eq]
    by_cases htop : 1 ≤ t
    · simp only [hχ0 t (Or.inr htop), mul_zero, phaseShift_zero] at him hre ⊢
      simp only [hv₁ _ t htop] at him hre ⊢
      exact hreg₁ x him hre
    · exact hnear₁ x t _ hx.le (by rw [abs_of_neg (by linarith)]; linarith)
        (hδχ.trans hεb) him hre
  rw [not_le] at hlow hhigh
  by_cases hv0 : v (x, t) = 0
  · intro h0
    obtain ⟨z, hz⟩ := hwreg (x, t) ((hw0 _).2 (by simpa [hv, phaseShift_eq_zero_iff] using hv0))
      Complex.I
    have h1 : fderiv ℝ (fun q => (w q).im) (x, t) z = 1 := by
      rw [show fderiv ℝ (fun q => (w q).im) (x, t) = _ from
        (Complex.imCLM.hasFDerivAt.comp _ (hws.differentiable (by simp) _).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, hz]
      exact Complex.I_im
    rw [h0] at h1
    simp at h1
  simp only [hχ1 t hlow.le hhigh.le, mul_one] at him hre hslice
  have hre' : (phaseShift δ (v (x, t))).re < 0 :=
    lt_of_le_of_ne hre fun h => hv0 (phaseShift_eq_zero_iff.1 (Complex.ext h him))
  have hev : (fun q => (w q).im) =ᶠ[𝓝 (x, t)] fun q => (phaseShift δ (v q)).im := by
    filter_upwards [continuous_fst.continuousAt.eventually hτ,
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds hlow hhigh)] with q hq hqt
    simp [hw, ψ, hq, hχ1 q.2 hqt.1.le hqt.2.le]
  rw [hev.fderiv_eq]
  exact fderiv_im_ne_zero_of_isRegularValueOn hvs
    (mem_inter (mem_univ _) (show v (x, t) ≠ 0 from hv0)) hcreg him hre'

/-- The end of a knot: a phase and an oriented surface. -/
theorem exists_end_phase {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {u : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (t₀ : ℝ) (hzero : ∀ x, u (x, t₀) = 0 ↔ x ∈ K.carrier)
    (hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → u (x, t₀) = 1)
    (hsub : ∀ x, u (x, t₀) = 0 → Function.Surjective
      (fderiv ℝ (fun y => u (y, t₀)) x)) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ) (σ : ℝ), IsSeifertMatrix.IsOrientedSurface K F ν ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      {x | (phaseShift (g x) (u (x, t₀))).im = 0 ∧ (phaseShift (g x) (u (x, t₀))).re ≤ 0} = F ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ F, 0 < σ * fderiv ℝ (fun y => -(phaseShift (g y) (u (y, t₀))).im) x (ν x) := by
  obtain ⟨F, ν, g, σ, hF, hg, hgs, hlev, hσ, hν⟩ := exists_shift_rayLevel (K := K)
    (Φ := fun y => u (y, t₀)) (hu.comp (contDiff_id.prodMk contDiff_const)) hzero hfar
    fun p hp => hsub p ((hzero p).2 hp)
  refine ⟨F, ν, g, σ, hF, hg, hgs, ?_, hσ, fun x hx => ?_⟩
  · rw [← hlev]
    exact (union_rayLevel_neg_one fun x => phaseShift_eq_zero_iff.trans (hzero x)).symm
  · simpa [phaseShift] using hν x hx

/-- A function independent of the height on a side of `t₀` has surjective slice differential
where its differential is surjective. -/
theorem surjective_fderiv_slice {u : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {t₀ : ℝ} {I : Set ℝ}
    (hI : UniqueDiffWithinAt ℝ I t₀) (hprod : ∀ x, ∀ t ∈ I, u (x, t) = u (x, t₀))
    {x : EuclideanSpace ℝ (Fin 3)} (h : Function.Surjective (fderiv ℝ u (x, t₀))) :
    Function.Surjective (fderiv ℝ (fun y => u (y, t₀)) x) := by
  have hd := (hu.differentiable (by simp) (x, t₀)).hasFDerivAt
  have h2 : fderiv ℝ u (x, t₀) (0, 1) = 0 := by
    refine hI.eq_deriv _ (hd.comp_hasDerivWithinAt t₀
      ((hasDerivWithinAt_const t₀ I x).prodMk (hasDerivWithinAt_id t₀ I))) ?_
    exact (hasDerivWithinAt_const t₀ I (u (x, t₀))).congr (fun t ht => hprod x t ht) rfl
  intro z
  obtain ⟨⟨a, s⟩, hq⟩ := h z
  refine ⟨a, ?_⟩
  rw [show fderiv ℝ (fun y => u (y, t₀)) x = _ from
    (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t₀)).fderiv]
  rw [show (a, s) = (a, (0 : ℝ)) + s • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) by simp,
    map_add, map_smul, h2, smul_zero, add_zero] at hq
  simpa using hq

/-- **The level function of a surface between two knots.**  A smooth function vanishes regularly
on the surface, is `1` far away and independent of the height outside the slab; its values in
`ℝ_{≤0}` are regular for its imaginary part and are taken, on the slices `0` and `1`, exactly on
oriented surfaces of the knots. -/
theorem SlabSurface.exists_levelFunction {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : SlabSurface K₀ K₁ g) :
    ∃ (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ) (F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ₀ σ₁ : ℝ),
      ContDiff ℝ ∞ w ∧ (∀ p, w p = 0 ↔ T.sect p = 0) ∧
      (∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) ∧ (∀ x t, 1 ≤ t → w (x, t) = w (x, 1)) ∧
      (∃ R, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1) ∧
      (∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p)) ∧
      (∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0) ∧
      IsSeifertMatrix.IsOrientedSurface K₀ F₀ ν₀ ∧ IsSeifertMatrix.IsOrientedSurface K₁ F₁ ν₁ ∧
      {x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} = F₀ ∧
      {x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} = F₁ ∧
      (σ₀ = 1 ∨ σ₀ = -1) ∧ (σ₁ = 1 ∨ σ₁ = -1) ∧
      (∀ x ∈ F₀, 0 < σ₀ * fderiv ℝ (fun y => -(w (y, 0)).im) x (ν₀ x)) ∧
      ∀ x ∈ F₁, 0 < σ₁ * fderiv ℝ (fun y => -(w (y, 1)).im) x (ν₁ x) := by
  obtain ⟨u, hu, hu0, hu₀, hu₁, ⟨R, huR⟩, hureg⟩ := T.exists_function
  obtain ⟨F₀, ν₀, g₀, σ₀, hF₀, hg₀, hg₀s, hlev₀, hσ₀, hν₀⟩ := exists_end_phase (K := K₀) hu 0
    (fun x => (hu0 _).trans (T.sect_zero_eq_zero_iff x)) ⟨R, fun x hx => huR x 0 hx⟩
    fun x hx => surjective_fderiv_slice hu (uniqueDiffWithinAt_Iic 0) (fun y t ht => hu₀ y t ht)
      (hureg _ hx)
  obtain ⟨F₁, ν₁, g₁, σ₁, hF₁, hg₁, hg₁s, hlev₁, hσ₁, hν₁⟩ := exists_end_phase (K := K₁) hu 1
    (fun x => (hu0 _).trans (T.sect_one_eq_zero_iff x)) ⟨R, fun x hx => huR x 1 hx⟩
    fun x hx => surjective_fderiv_slice hu (uniqueDiffWithinAt_Ici 1) (fun y t ht => hu₁ y t ht)
      (hureg _ hx)
  obtain ⟨w, hws, hw0, hwlo, hwhi, hwfar, hwreg, hwlev⟩ := exists_levelFunction_of_phases hu hu₀
    hu₁ huR hureg hg₀ hg₀s hg₁ hg₁s
    (fun x h1 h2 h => by
      have := hν₀ x (hlev₀.le ⟨h1, h2⟩)
      rw [fderiv_fun_neg, h] at this
      simp at this)
    (fun x h1 h2 h => by
      have := hν₁ x (hlev₁.le ⟨h1, h2⟩)
      rw [fderiv_fun_neg, h] at this
      simp at this)
  refine ⟨w, F₀, F₁, ν₀, ν₁, σ₀, σ₁, hws, fun p => (hw0 p).trans (hu0 p),
    fun x t ht => (hwlo x t ht).trans (hwlo x 0 le_rfl).symm,
    fun x t ht => (hwhi x t ht).trans (hwhi x 1 le_rfl).symm, hwfar, hwreg, hwlev, hF₀, hF₁,
    ?_, ?_, hσ₀, hσ₁, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [hwlo _ 0 le_rfl]; exact hlev₀
  · simp only [hwhi _ 1 le_rfl]; exact hlev₁
  · simp only [hwlo _ 0 le_rfl]; exact hν₀ x hx
  · simp only [hwhi _ 1 le_rfl]; exact hν₁ x hx

/-- **The level function of a surface with one boundary knot.**  As
`Knot.SlabSurface.exists_levelFunction`, the bottom slice having no value in `ℝ_{≤0}`. -/
theorem SlabSurface.exists_levelFunction_bottom_empty
    {E₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}
    {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : SlabSurface E₀ K₁ g) :
    ∃ (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ) (F₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ₁ : ℝ),
      ContDiff ℝ ∞ w ∧ (∀ p, w p = 0 ↔ T.sect p = 0) ∧
      (∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) ∧ (∀ x t, 1 ≤ t → w (x, t) = w (x, 1)) ∧
      (∃ R, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1) ∧
      (∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p)) ∧
      (∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0) ∧
      IsSeifertMatrix.IsOrientedSurface K₁ F₁ ν₁ ∧
      (∀ x, ¬((w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0)) ∧
      {x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} = F₁ ∧ (σ₁ = 1 ∨ σ₁ = -1) ∧
      ∀ x ∈ F₁, 0 < σ₁ * fderiv ℝ (fun y => -(w (y, 1)).im) x (ν₁ x) := by
  obtain ⟨u, hu, hu0, hu₀, hu₁, ⟨R, huR⟩, hureg⟩ := T.exists_function
  have hne : ∀ x, u (x, 0) ≠ 0 := fun x hx => by
    obtain ⟨i, -⟩ := mem_iUnion.1 ((T.sect_zero_eq_zero_iff x).1 ((hu0 _).1 hx))
    exact i.elim0
  obtain ⟨Q, hQ0, hQR⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ R ≤ Q := ⟨max R 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨x₀, hx₀⟩ := (isPathConnected_compl_closedBall (F := EuclideanSpace ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank]; norm_cast; simp) hQ0).nonempty
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx₀
  obtain ⟨Λ, hΛ, hΛexp, hΛ0⟩ := Complex.exists_contDiff_log_of_normedSpace
    (w := fun x => u (x, 0)) (hu.comp (contDiff_id.prodMk contDiff_const)) hne
    (y₀ := x₀) (c := 0) (by simp [huR x₀ 0 (hQR.trans hx₀.le)])
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : EuclideanSpace ℝ (Fin 3) → ℝ, g₀ = fun x => -(Λ x).im := ⟨_, rfl⟩
  have hg₀s : HasCompactSupport g₀ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) Q)
      fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hang : ∀ y, Q < ‖y‖ → ((Λ y).im : Real.Angle) = (0 : ℝ) := fun y hy => by
      have h := congrArg Complex.arg (hΛexp y)
      rw [huR y 0 (hQR.trans hy.le), Complex.arg_one, Complex.arg_exp] at h
      rw [← Real.Angle.coe_toIocMod (Λ y).im (-Real.pi), h]
    obtain ⟨m, hm⟩ := exists_forall_lift_eq hQ0 (θ := fun y => (Λ y).im)
      (Complex.continuous_im.comp hΛ.continuous).continuousOn hang
    have h0 := hm x₀ hx₀
    simp only [hΛ0, Complex.zero_im] at h0
    simp [hg₀, hm x hx, ← h0]
  have hpos : ∀ x, phaseShift (g₀ x) (u (x, 0)) = Real.exp (Λ x).re := fun x => by
    rw [phaseShift, ← hΛexp x, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    apply Complex.ext <;> simp [hg₀]
  obtain ⟨F₁, ν₁, g₁, σ₁, hF₁, hg₁, hg₁s, hlev₁, hσ₁, hν₁⟩ := exists_end_phase (K := K₁) hu 1
    (fun x => (hu0 _).trans (T.sect_one_eq_zero_iff x)) ⟨R, fun x hx => huR x 1 hx⟩
    fun x hx => surjective_fderiv_slice hu (uniqueDiffWithinAt_Ici 1) (fun y t ht => hu₁ y t ht)
      (hureg _ hx)
  have hno : ∀ x,
      ¬((phaseShift (g₀ x) (u (x, 0))).im = 0 ∧ (phaseShift (g₀ x) (u (x, 0))).re ≤ 0) :=
    fun x h => by
      rw [hpos, Complex.ofReal_re] at h
      linarith [Real.exp_pos (Λ x).re, h.2]
  obtain ⟨w, hws, hw0, hwlo, hwhi, hwfar, hwreg, hwlev⟩ := exists_levelFunction_of_phases hu hu₀
    hu₁ huR hureg (hg₀ ▸ (Complex.imCLM.contDiff.comp hΛ).neg) hg₀s hg₁ hg₁s
    (fun x h1 h2 => absurd ⟨h1, h2⟩ (hno x))
    (fun x h1 h2 h => by
      have := hν₁ x (hlev₁.le ⟨h1, h2⟩)
      rw [fderiv_fun_neg, h] at this
      simp at this)
  refine ⟨w, F₁, ν₁, σ₁, hws, fun p => (hw0 p).trans (hu0 p),
    fun x t ht => (hwlo x t ht).trans (hwlo x 0 le_rfl).symm,
    fun x t ht => (hwhi x t ht).trans (hwhi x 1 le_rfl).symm, hwfar, hwreg, hwlev, hF₁,
    fun x => by simpa only [hwlo x 0 le_rfl] using hno x, ?_, hσ₁, fun x hx => ?_⟩
  · simp only [hwhi _ 1 le_rfl]; exact hlev₁
  · simp only [hwhi _ 1 le_rfl]; exact hν₁ x hx

end Knot

end
