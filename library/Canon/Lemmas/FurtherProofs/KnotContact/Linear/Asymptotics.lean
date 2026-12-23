/-
The linearised equation of a disc at a puncture tends to that of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ZeroTerm

/-!
# Linearised equations at the ends

In the coordinate `z = x + exp w` of a strip the term of order zero of the linearised equation of a
map that is asymptotic to a cylinder tends to that of the cylinder, exponentially with all
derivatives.

## Main results

* `KnotContact.FramedTarget.isExpDecaying_potential`
* `KnotContact.LinkChord.isCylinderMap`, `KnotContact.LinkChord.fderiv_cylinder`
-/

open Set
open scoped ContDiff
open KnotContact.Compactness (fibreScaling)

noncomputable section

namespace KnotContact

section Cylinder

variable {U : ℂ → Phase} {κ : ℝ}

/-- The derivative of a map whose covectors are scaled exponentially. -/
theorem hasFDerivWithinAt_scaleFibre {S : Set ℂ} {w : ℂ} {Q : ℂ → Phase} {Q' : ℂ →L[ℝ] Phase}
    (hQ : HasFDerivWithinAt Q Q' S w) (a κ : ℝ) :
    HasFDerivWithinAt (fun w => scaleFibre (a * Real.exp (κ * w.re)) (Q w))
      ((fibreScaling (a * Real.exp (κ * w.re))).comp
        (Q' + (κ • Complex.reCLM).smulRight (0, (Q w).2))) S w := by
  have h1 : HasFDerivWithinAt (fun w : ℂ => a * Real.exp (κ * w.re)) _ S w :=
    ((Complex.reCLM.hasFDerivWithinAt.const_mul κ).exp).const_mul a
  refine (hQ.fst.prodMk (h1.smul hQ.snd)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine Prod.ext ?_ ?_
  · simp [fibreScaling]
  · simp [fibreScaling]
    module

/-- A cylinder in terms of its values on an interval. -/
theorem IsCylinderMap.eq_scaleFibre (hU : IsCylinderMap U κ) (w : ℂ) :
    U w = scaleFibre (Real.exp (κ * w.re)) (U (w.im * Complex.I)) := by
  rw [← hU.2.2, add_comm, Complex.re_add_im]

variable (U κ) in
/-- The point near a cylinder with a given distance from it, before covectors are scaled. -/
def nearPoint (a : ℝ) (q : ℝ × Phase) : Phase :=
  U (q.1 * Complex.I) + (q.2.1, (‖(U (q.1 * Complex.I)).2‖ / a) • q.2.2)

variable (U κ) in
/-- The derivative of a map near a cylinder, before covectors are scaled. -/
def nearDeriv (a : ℝ) (q : ℝ × Phase × (ℂ →L[ℝ] Phase)) : ℂ →L[ℝ] Phase :=
  (fderiv ℝ (nearPoint U a) (q.1, q.2.1)).comp (Complex.imCLM.prod q.2.2) +
    (κ • Complex.reCLM).smulRight (0, (nearPoint U a (q.1, q.2.1)).2)

theorem contDiff_nearPoint (hU : IsCylinderMap U κ) (a : ℝ) : ContDiff ℝ ∞ (nearPoint U a) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × Phase => U (q.1 * Complex.I) :=
    hU.1.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact h1.add (contDiff_snd.fst.prodMk
    (((h1.snd.norm ℝ fun _ => hU.2.1 _).div_const a).smul contDiff_snd.snd))

theorem contDiff_nearDeriv (hU : IsCylinderMap U κ) (a : ℝ) :
    ContDiff ℝ ∞ (nearDeriv U κ a) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × Phase × (ℂ →L[ℝ] Phase) => (q.1, q.2.1) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × Phase × (ℂ →L[ℝ] Phase) => Complex.imCLM.prod q.2.2 := by
    refine contDiff_clm_apply_iff.2 fun v => ?_
    exact contDiff_const.prodMk (contDiff_snd.snd.clm_apply contDiff_const)
  refine ((((contDiff_nearPoint hU a).fderiv_right (by simp)).comp h1).clm_comp h2).add
    (contDiff_clm_apply_iff.2 fun v => ?_)
  exact contDiff_const.smul (contDiff_const.prodMk ((contDiff_nearPoint hU a).comp h1).snd)

/-- The derivative of a map near a cylinder. -/
theorem hasFDerivWithinAt_near (hU : IsCylinderMap U κ) {S : Set ℂ} {w : ℂ} {g : ℂ → Phase}
    {g' : ℂ →L[ℝ] Phase} (hg : HasFDerivWithinAt g g' S w) (a b : ℝ) :
    HasFDerivWithinAt (fun w => scaleFibre (b * Real.exp (κ * w.re)) (nearPoint U a (w.im, g w)))
      ((fibreScaling (b * Real.exp (κ * w.re))).comp (nearDeriv U κ a (w.im, g w, g'))) S w := by
  have h1 : HasFDerivWithinAt (fun w : ℂ => nearPoint U a (w.im, g w))
      ((fderiv ℝ (nearPoint U a) (w.im, g w)).comp (Complex.imCLM.prod g')) S w :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := nearPoint U a) w
      ((contDiff_nearPoint hU a).differentiable (by simp) (w.im, g w)).hasFDerivAt
        (Complex.imCLM.hasFDerivWithinAt.prodMk hg)
  exact hasFDerivWithinAt_scaleFibre h1 b κ

theorem nearPoint_zero (a θ : ℝ) : nearPoint U a (θ, 0) = U (θ * Complex.I) := by
  simp [nearPoint]

theorem nearDeriv_zero (hU : IsCylinderMap U κ) (a θ : ℝ) :
    nearDeriv U κ a (θ, 0, 0) = fderiv ℝ U (θ * Complex.I) := by
  have h1 := hasFDerivWithinAt_near hU (hasFDerivAt_const (0 : Phase)
    (θ * Complex.I : ℂ)).hasFDerivWithinAt (S := univ) a 1
  rw [hasFDerivWithinAt_univ, show (fun w : ℂ => scaleFibre (1 * Real.exp (κ * w.re))
    (nearPoint U a (w.im, 0))) = U from funext fun w => by
      rw [nearPoint_zero, one_mul, ← hU.eq_scaleFibre]] at h1
  rw [h1.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [fibreScaling]

end Cylinder

namespace FramedTarget

variable {T : FramedTarget} {κ : ℝ} {u U : ℂ → Phase}

/-- The term of order zero of a cylinder. -/
theorem IsComplex.endTerm_eq (hT : T.IsComplex) {U : ℂ → Phase} {κ : ℝ} (hU : IsCylinderMap U κ)
    {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : T.endTerm U θ =
      T.zeroTerm (U (θ * Complex.I)) (fderiv ℝ U (θ * Complex.I))
        (fderiv ℝ U (θ * Complex.I) Complex.I) := by
  have hd := hU.1.differentiable (by simp) (θ * Complex.I)
  have hs := uniqueDiffOn_endStrip (θ * Complex.I) (by simpa [endStrip] using hθ)
  rw [endTerm, hT.termOn_eq hs hd.differentiableWithinAt (hU.2.1 _), hd.fderivWithin hs]

/-- The term of order zero of a cylinder is smooth. -/
theorem contDiffOn_endTerm (hT : T.IsComplex) {U : ℂ → Phase} {κ : ℝ} (hU : IsCylinderMap U κ) :
    ContDiffOn ℝ ∞ (T.endTerm U) (Icc 0 Real.pi) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => (θ * Complex.I : ℂ) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => fderiv ℝ U (θ * Complex.I) :=
    (hU.1.fderiv_right (by simp)).comp h1
  exact (hT.contDiffOn_zeroTerm (hU.1.comp h1).contDiffOn (fun _ _ => hU.2.1 _) h2.contDiffOn
    (h2.clm_apply contDiff_const).contDiffOn).congr fun θ hθ => hT.endTerm_eq hU hθ

/-- **Ends.**  At a puncture where a map tends to a cylinder the term of order zero, in strip
coordinates, tends to that of the cylinder, exponentially with all derivatives. -/
theorem isExpDecaying_potential (hT : T.IsComplex) (hi : T.IsInvariant) (hU : IsCylinderMap U κ)
    (hUT : ∀ w, fderiv ℝ U w 1 + T.acs (U w) (fderiv ℝ U w Complex.I) = 0)
    {x σ R : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ U) :
    IsExpDecaying σ fun w => (starRingEnd ℂ) (Complex.exp w) • T.potential u (x + Complex.exp w) -
      T.endTerm U w.im := by
  obtain ⟨a, ha, hg⟩ := h
  set g : ℂ → Phase := fun w => ((u (x + Complex.exp w)).1 - (U w).1,
    ‖(U w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (U w).2)) with hgdef
  have hgs : ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re} :=
    (hu.fst.sub hU.1.fst.contDiffOn).prodMk ((((hU.1.snd.norm ℝ hU.2.1).inv fun w =>
      norm_ne_zero_iff.2 (hU.2.1 w)).contDiffOn).smul
        (hu.snd.sub (hU.1.snd.const_smul a).contDiffOn))
  have hv : ∀ w, u (x + Complex.exp w) =
      scaleFibre (a * Real.exp (κ * w.re)) (nearPoint U a (w.im, g w)) := fun w => by
    have h1 := hU.eq_scaleFibre w
    have h2 : ‖(U w).2‖ = Real.exp (κ * w.re) * ‖(U (w.im * Complex.I)).2‖ := by
      rw [h1, scaleFibre, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    have h3 : ‖(U (w.im * Complex.I)).2‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _)
    refine Prod.ext ?_ ?_
    · have h4 : (U w).1 = (U (w.im * Complex.I)).1 := by rw [h1, scaleFibre]
      simp [scaleFibre, nearPoint, hgdef, h4]
    · have h4 : (U w).2 = Real.exp (κ * w.re) • (U (w.im * Complex.I)).2 := by
        conv_lhs => rw [h1, scaleFibre]
      change (u (x + Complex.exp w)).2 = (a * Real.exp (κ * w.re)) • ((U (w.im * Complex.I)).2 +
        (‖(U (w.im * Complex.I)).2‖ / a) • ‖(U w).2‖⁻¹ •
          ((u (x + Complex.exp w)).2 - a • (U w).2))
      rw [h2, h4]
      match_scalars <;> field_simp
      ring
  let f : ℂ → Phase × (ℂ →L[ℝ] Phase) := fun w => (g w, fderivWithin ℝ g endStrip w)
  have hf : ContDiffOn ℝ ∞ f {w ∈ endStrip | R + 1 ≤ σ * w.re} := fun w hw =>
    (((contDiffWithinAt_of_end hgs hw.1 (by linarith [hw.2])).prodMk
      ((contDiffWithinAt_of_end hgs hw.1 (by linarith [hw.2])).fderivWithin_right
        uniqueDiffOn_endStrip (by simp) hw.1))).mono fun _ h => h.1
  let G : ℝ × Phase × (ℂ →L[ℝ] Phase) → Vec →L[ℝ] Vec := fun q =>
    T.zeroTerm (nearPoint U a (q.1, q.2.1)) (nearDeriv U κ a q)
      (T.endVector q.1 (nearPoint U a (q.1, q.2.1)) (nearDeriv U κ a q))
  have h1 : ContDiff ℝ ∞ fun q : ℝ × Phase × (ℂ →L[ℝ] Phase) => nearPoint U a (q.1, q.2.1) :=
    (contDiff_nearPoint hU a).comp (contDiff_fst.prodMk contDiff_snd.fst)
  let Ω : Set (ℝ × Phase × (ℂ →L[ℝ] Phase)) := {q | (nearPoint U a (q.1, q.2.1)).2 ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun h1.continuous.snd continuous_const
  have hG : ContDiffOn ℝ ∞ G Ω :=
    hT.contDiffOn_zeroTerm h1.contDiffOn (fun _ hq => hq) (contDiff_nearDeriv hU a).contDiffOn
      (hT.contDiffOn_endVector contDiff_fst.contDiffOn h1.contDiffOn (fun _ hq => hq)
        (contDiff_nearDeriv hU a).contDiffOn)
  have hG0 : ∀ θ ∈ Icc 0 Real.pi, G (θ, 0) = T.endTerm U θ := fun θ hθ => by
    rw [hT.endTerm_eq hU hθ]
    change T.zeroTerm (nearPoint U a (θ, 0)) (nearDeriv U κ a (θ, 0, 0))
      (T.endVector θ (nearPoint U a (θ, 0)) (nearDeriv U κ a (θ, 0, 0))) = _
    rw [nearPoint_zero, nearDeriv_zero hU, endVector, hUT]
    simp
  have hdec := (hg.prodMk_fderivWithin hgs).comp_sub hσ hf hΩ hG fun θ _ => by
    change (nearPoint U a (θ, 0)).2 ≠ 0
    rw [nearPoint_zero]
    exact hU.2.1 _
  obtain ⟨N, hN⟩ := hg.exists_norm_lt ha
  refine hdec.congr (R := max (R + 1) N) fun w hw hR => ?_
  have h0 : (nearPoint U a (w.im, g w)).2 ≠ 0 := fun h => by
    have hn : 0 < ‖(U (w.im * Complex.I)).2‖ := norm_pos_iff.2 (hU.2.1 _)
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    have h3 := (norm_snd_le (g w)).trans_lt (hN w hw ((le_max_right _ _).trans hR.le))
    rw [norm_neg, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ha.le, div_mul_eq_mul_div,
      eq_div_iff ha.ne'] at h2
    exact h3.ne' (mul_left_cancel₀ hn.ne' h2)
  have hd : DifferentiableWithinAt ℝ g endStrip w := (contDiffWithinAt_of_end hgs hw
    (by linarith [(le_max_left _ _).trans_lt hR])).differentiableWithinAt (by simp)
  have hd' := hasFDerivWithinAt_near hU hd.hasFDerivWithinAt a a
  have hc : 0 < a * Real.exp (κ * w.re) := mul_pos ha (Real.exp_pos _)
  rw [← funext hv] at hd'
  have hA : (fderivWithin ℝ u upperHalf (x + Complex.exp w)).comp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) =
        (fibreScaling (a * Real.exp (κ * w.re))).comp (nearDeriv U κ a (w.im, f w)) := by
    rw [← hd'.fderivWithin (uniqueDiffOn_endStrip w hw)]
    exact ContinuousLinearMap.ext fun v =>
      (fderivWithin_comp_exp hw hd'.differentiableWithinAt v).symm
  have hz : (u (x + Complex.exp w)).2 ≠ 0 := by
    rw [hv]
    exact smul_ne_zero hc.ne' h0
  have hmem : x + Complex.exp w ∈ upperHalf := by
    simpa [upperHalf] using mapsTo_exp_upperHalf hw
  rw [hG0 _ hw, potential_eq, hT.termOn_eq (uniqueDiffOn_upperHalf _ hmem)
    (differentiableWithinAt_of_comp_exp hw hd'.differentiableWithinAt) hz,
    hT.conj_exp_smul_zeroTerm hz, hA, hv w, hi.endVector_scale hc h0, hT.zeroTerm_scale hc h0 hi]

end FramedTarget

theorem contDiff_flowCylinder (x : Phase) (T : ℝ) : ContDiff ℝ ∞ (flowCylinder x T) :=
  (contDiff_const.add (((Complex.imCLM.contDiff.div_const _).mul contDiff_const).smul
    contDiff_const)).prodMk ((contDiff_const.mul Complex.reCLM.contDiff).exp.smul contDiff_const)

/-- The derivative of a cylinder. -/
theorem fderiv_flowCylinder (x : Phase) (T : ℝ) (w v : ℂ) : fderiv ℝ (flowCylinder x T) w v =
    ((T / Real.pi * v.im) • x.2, (T / Real.pi * v.re) • (flowCylinder x T w).2) := by
  have h1 : HasFDerivAt (fun w : ℂ => x.1 + (w.im / Real.pi * T) • x.2) _ w :=
    (((Complex.imCLM.hasFDerivAt.mul_const (Real.pi⁻¹)).mul_const T).smul_const x.2).const_add x.1
  have h2 : HasFDerivAt (fun w : ℂ => Real.exp (T / Real.pi * w.re) • x.2) _ w :=
    ((Complex.reCLM.hasFDerivAt.const_mul (T / Real.pi)).exp).smul_const x.2
  rw [show fderiv ℝ (flowCylinder x T) w = _ from (h1.prodMk h2).fderiv]
  refine Prod.ext ?_ ?_
  · simp [smul_smul, div_eq_mul_inv]
  · simp [flowCylinder, smul_smul]
    ring_nf

/-- The cylinder over a segment of the Reeb flow is holomorphic. -/
theorem IsCylindrical.fderiv_flowCylinder {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {x : Phase} (hx : ‖x.2‖ = 1) (T : ℝ) (w : ℂ) : fderiv ℝ (flowCylinder x T) w 1 +
      J (flowCylinder x T w) (fderiv ℝ (flowCylinder x T) w Complex.I) = 0 := by
  have h0 : (flowCylinder x T w).2 ≠ 0 :=
    smul_ne_zero (Real.exp_ne_zero _) (norm_ne_zero_iff.1 (by simp [hx]))
  have h1 : (x.2, (0 : Space)) = J (flowCylinder x T w) (0, (flowCylinder x T w).2) := by
    rw [hJ.apply_radial _ h0, norm_flowCylinder hx, flowCylinder, smul_smul,
      inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]
  have h2 : fderiv ℝ (flowCylinder x T) w Complex.I = (T / Real.pi) • (x.2, (0 : Space)) := by
    simp [KnotContact.fderiv_flowCylinder]
  rw [h2, map_smul, h1, hJ.apply_apply _ h0, KnotContact.fderiv_flowCylinder]
  simp

namespace LinkChord

variable {K : SpaceKnot} {p : Space}

/-- The cylinders over chords scale covectors by translation. -/
theorem isCylinderMap (c : LinkChord K p) (b : Bool) :
    IsCylinderMap (c.cylinder b) ((bif b then -1 else 1) * (c.length / Real.pi)) := by
  have h0 : c.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [c.norm_start])
  refine ⟨?_, fun w => smul_ne_zero (Real.exp_ne_zero _) h0, fun w t => ?_⟩
  · cases b
    · exact contDiff_flowCylinder _ _
    · exact (contDiff_flowCylinder _ _).comp (contDiff_const.sub contDiff_id)
  · cases b <;> refine Prod.ext ?_ ?_ <;>
      simp [cylinder, flowCylinder, scaleFibre, smul_smul, ← Real.exp_add] <;> ring_nf

/-- The cylinders over chords are holomorphic. -/
theorem fderiv_cylinder {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    (c : LinkChord K p) (b : Bool) (w : ℂ) : fderiv ℝ (c.cylinder b) w 1 +
      J (c.cylinder b w) (fderiv ℝ (c.cylinder b) w Complex.I) = 0 := by
  cases b
  · exact hJ.fderiv_flowCylinder c.norm_start c.length w
  · have h1 : ∀ v, fderiv ℝ (c.cylinder true) w v =
        -fderiv ℝ (flowCylinder c.start c.length) (Real.pi * Complex.I - w) v := fun v => by
      have h2 := ((contDiff_flowCylinder c.start c.length).differentiable (by simp)
        (Real.pi * Complex.I - w)).hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub _)
      rw [show fderiv ℝ (c.cylinder true) w = _ from h2.fderiv]
      simp
    rw [h1, h1, map_neg, ← neg_add]
    exact neg_eq_zero.2 (hJ.fderiv_flowCylinder c.norm_start c.length _)

end LinkChord

end KnotContact

end
