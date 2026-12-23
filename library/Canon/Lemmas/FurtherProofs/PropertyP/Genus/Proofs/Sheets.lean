/-
The sheets of the covering of a surface with a plug, near time zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Banded
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Plug

/-!
# The sheets near time zero

A plug undoes the winding of the map across the band near time zero.  So the cyclic covering of the
product of the plane and a banded surface consists there of copies of the neck around the surface.

## Main result

* `FurtherProofs.PropertyP.BandedSurface.exists_sheets`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open Canon.Band (phase)

theorem IsPlug.isPlaneFun {U : ℂ → ℂ} (hU : IsPlug U) : IsPlaneFun U := ⟨hU.contDiff, hU.eq_one⟩

/-! ### A thinner annulus -/

/-- The square of the factor by which a number of a given norm is changed. -/
private def ratio (t : ℝ) : ℝ := (1 + Real.log t / 32) / t

/-- An annulus is made thinner: the new time is half of the logarithm of the radius. -/
private def squeeze (z : ℂ) : ℂ :=
  if Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1 then √(ratio (‖z‖ ^ 2)) • z else 1

section Squeeze

variable {z z' : ℂ} (hz : Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1)
  (hz' : Real.exp (-1) < ‖z'‖ ∧ ‖z'‖ < Real.exp 1)

include hz in
private theorem log_mem : Real.log ‖z‖ ∈ Ioo (-1 : ℝ) 1 :=
  have h := (Real.exp_pos _).trans hz.1
  ⟨(Real.lt_log_iff_exp_lt h).2 hz.1, (Real.log_lt_iff_lt_exp h).2 hz.2⟩

include hz in
private theorem ratio_pos : 0 < ratio (‖z‖ ^ 2) := by
  have h := (Real.exp_pos _).trans hz.1
  have h1 := (log_mem hz).1
  refine div_pos ?_ (by positivity)
  rw [Real.log_pow]
  push_cast
  linarith

include hz in
private theorem norm_squeeze_sq : ‖squeeze z‖ ^ 2 = 1 + Real.log ‖z‖ / 16 := by
  have h := (Real.exp_pos _).trans hz.1
  rw [squeeze, if_pos hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (ratio_pos hz).le, ratio, Real.log_pow, div_mul_cancel₀ _ (by positivity)]
  push_cast
  ring

include hz in
private theorem planeTime_squeeze : planeTime (squeeze z) = Real.log ‖z‖ / 2 := by
  rw [planeTime, norm_squeeze_sq hz]
  ring

private theorem abs_planeTime_squeeze (z : ℂ) : |planeTime (squeeze z)| < 1 / 2 := by
  by_cases hz : Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1
  · have h := log_mem hz
    rw [planeTime_squeeze hz, abs_lt]
    constructor <;> linarith [h.1, h.2]
  · rw [squeeze, if_neg hz, planeTime]
    norm_num

include hz hz' in
private theorem eq_of_squeeze_eq (h : squeeze z = squeeze z') : z = z' := by
  have h1 : ‖z‖ = ‖z'‖ := by
    have h2 := planeTime_squeeze hz
    rw [h, planeTime_squeeze hz'] at h2
    exact Real.log_injOn_pos ((Real.exp_pos _).trans hz.1) ((Real.exp_pos _).trans hz'.1)
      (by linarith)
  rw [squeeze, squeeze, if_pos hz, if_pos hz', h1] at h
  exact smul_right_injective ℂ (Real.sqrt_pos.2 (ratio_pos hz')).ne' h

private theorem exists_squeeze_eq {ζ : ℂ} (h : |planeTime ζ| < 1 / 2) :
    ∃ z : ℂ, (Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1) ∧ squeeze z = ζ := by
  have h1 := abs_lt.1 h
  have h0 : 0 < ‖ζ‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, planeTime, norm_zero] at h1
    norm_num at h1
  set z : ℂ := (Real.exp (2 * planeTime ζ) / ‖ζ‖) • ζ
  have h2 : ‖z‖ = Real.exp (2 * planeTime ζ) := by
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h0.ne',
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hz : Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1 := by
    rw [h2]
    exact ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith)⟩
  refine ⟨z, hz, ?_⟩
  have h3 := norm_squeeze_sq hz
  rw [h2, Real.log_exp] at h3
  have h4 : ‖squeeze z‖ = ‖ζ‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) h0.le two_ne_zero).1 (h3.trans ?_)
    rw [planeTime]
    ring
  have h5 : squeeze z = (√(ratio (‖z‖ ^ 2)) * (Real.exp (2 * planeTime ζ) / ‖ζ‖)) • ζ := by
    rw [squeeze, if_pos hz, mul_smul]
  rw [h5, norm_smul, Real.norm_of_nonneg (by positivity), mul_eq_right₀ h0.ne'] at h4
  rw [h5, h4, one_smul]

include hz in
private theorem contDiffAt_squeeze : ContDiffAt ℝ ∞ squeeze z ∧ 0 < (planeDeriv squeeze z).det := by
  have h0 := (Real.exp_pos _).trans hz.1
  set t := ‖z‖ ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have h1 : squeeze =ᶠ[𝓝 z] fun w => √(ratio (‖w‖ ^ 2)) • w := by
    filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)] with w hw
    exact if_pos hw
  have hq : HasDerivAt ratio ((t⁻¹ / 32 * t - (1 + Real.log t / 32) * 1) / t ^ 2) t :=
    (((Real.hasDerivAt_log ht0.ne').div_const 32).const_add 1).div (hasDerivAt_id t) ht0.ne'
  have hr := ratio_pos hz
  have h2 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  set d := (t⁻¹ / 32 * t - (1 + Real.log t / 32) * 1) / t ^ 2 with hd
  set c := √(ratio t) with hc
  have hs : HasDerivAt (fun s => √(ratio s)) (d / (2 * c)) t := hq.sqrt hr.ne'
  have hs' : HasFDerivAt (fun w : ℂ => √(ratio (‖w‖ ^ 2))) ((d / (2 * c)) • 2 • innerSL ℝ z) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s => √(ratio s)) z hs h2
  have h3 : HasFDerivAt (fun w : ℂ => √(ratio (‖w‖ ^ 2)) • w)
      (c • .id ℝ ℂ + ((d / (2 * c)) • 2 • innerSL ℝ z).smulRight z) z :=
    hs'.smul (hasFDerivAt_id z)
  have h4 (v : ℂ) : fderiv ℝ squeeze z v =
      c • v + (d / (2 * c) * (2 * (z.re * v.re + z.im * v.im))) • z := by
    rw [h1.fderiv_eq, h3.fderiv]
    simp [Complex.inner]
    exact .inl (.inl (by ring))
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ h1, ?_⟩
  · have h4 : ContDiffAt ℝ ∞ ratio t :=
      (contDiffAt_const.add ((contDiffAt_id.log ht0.ne').div_const 32)).div contDiffAt_id ht0.ne'
    exact ((h4.sqrt hr.ne').comp z (contDiff_norm_sq ℝ).contDiffAt).smul contDiffAt_id
  · have h5 : z.re * z.re + z.im * z.im = t := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have h6 : 0 < c := Real.sqrt_pos.2 hr
    have h7 : (planeDeriv squeeze z).det = c ^ 2 + d * t := by
      rw [planeDeriv, h4, h4, Matrix.det_fin_two_of, ← h5]
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
      field_simp
      ring
    have h8 : c ^ 2 + d * t = t⁻¹ / 32 := by
      rw [hc, Real.sq_sqrt hr.le, ratio, hd]
      field_simp
      ring
    rw [h7, h8]
    positivity

end Squeeze

/-! ### The sheets -/

namespace BandedSurface

variable (B : BandedSurface)

/-- A logarithm of the map across the band, changed by the plug. -/
private def bandLog (h : ℂ → ℂ) (p : ℂ × B) : ℂ :=
  bandExtend B.band (fun p : ℂ × ℝ => 1 + h (p.2 + planeTime p.1 * Complex.I)) p - 1

variable {B} {U h : ℂ → ℂ} (hU : IsPlug U) (hh : ContDiff ℝ ∞ h)
  (h0 : ∀ z, 3 ≤ |z.re| → h z = 0)
  (hUh : ∀ z, |z.im| < 1 / 2 → phase z.re * U z = Complex.exp (h z))

include hh h0 in
private theorem contMDiff_bandLog : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (B.bandLog h) := by
  refine (contMDiff_bandExtend (r := 3) B.isAnnularBand ?_ fun ζ s hs => ?_).sub contMDiff_const
  · have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => 1 + h (p.2 + planeTime p.1 * Complex.I) :=
      contDiff_const.add (hh.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_planeTime.comp contDiff_fst)).mul
          contDiff_const)))
    have h2 := h1.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  · rw [h0 _ (by simpa using hs), add_zero]

include hUh in
omit h0 in
private theorem hole_eq_exp {p : ℂ × B} (hp : |planeTime p.1| < 1 / 2) :
    B.hole hU.isPlaneFun p = Complex.exp (B.bandLog h p) := by
  obtain ⟨ζ, s⟩ := p
  show bandExtend B.band (fun p : ℂ × ℝ => phase p.2 * U (p.2 + planeTime p.1 * Complex.I))
    (ζ, s) = _
  by_cases hs : s ∈ range B.band
  · obtain ⟨q, rfl⟩ := hs
    have h1 := hUh (q.2 + planeTime ζ * Complex.I) (by simpa using hp)
    rw [bandLog, bandExtend_apply B.isAnnularBand, bandExtend_apply B.isAnnularBand,
      add_sub_cancel_left, ← h1]
    simp
  · rw [bandLog, bandExtend_of_notMem _ _ hs, bandExtend_of_notMem _ _ hs, sub_self,
      Complex.exp_zero]

variable (k : ℕ) [NeZero k]

/-- The sheet with the number `i`. -/
private def sheet (i : Fin k) (p : ℂ × B) : RootSpace k (B.hole hU.isPlaneFun) :=
  .mk (squeeze p.1, p.2) (Complex.exp ((B.bandLog h (squeeze p.1, p.2) +
    i * (2 * Real.pi * Complex.I)) / k)) (Complex.exp_ne_zero _) (by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k)),
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      exact hole_eq_exp hU hUh (abs_planeTime_squeeze p.1))

variable {k}

private theorem root_sheet (i : Fin k) (p : ℂ × B) : (sheet hU hUh k i p).root =
    Complex.exp (B.bandLog h (squeeze p.1, p.2) / k) *
      Complex.exp (2 * Real.pi * Complex.I / k) ^ (i : ℕ) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, mul_div_assoc', ← add_div]
  rfl

include hh h0 in
private theorem isPlaneAt_sheet (i : Fin k) {p : ℂ × B} (hp : p ∈ B.neck.region) :
    IsPlaneAt (stableFrame planeFrame B.normal B.tangent)
      (fun i => VectorField.mpullback (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
        (RootSpace.proj : RootSpace k (B.hole hU.isPlaneFun) → ℂ × B)
        (stableFrame planeFrame B.normal B.tangent i)) (normalField B.normal p.2)
      (planeDeriv squeeze p.1) (sheet hU hUh k i) p := by
  have h1 := (contDiffAt_squeeze hp).1
  have h2 : ContinuousAt (fun p : ℂ × B => (squeeze p.1, p.2)) p :=
    (h1.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  refine IsPlaneAt.of_comp_left (RootSpace.isLocalDiffeomorph_proj _ ∞ _)
    (fun i => mfderiv_mpullback (RootSpace.isLocalDiffeomorph_proj _ ∞) _ _) ?_
    (B.isStableFrame.isPlaneAt h1 p.2)
  refine RootSpace.isInducing_val.continuousAt_iff.2 (h2.prodMk ?_)
  have h3 : ContinuousAt (fun p : ℂ × B => B.bandLog h (squeeze p.1, p.2)) p :=
    (contMDiff_bandLog hh h0).continuous.continuousAt.comp h2
  exact Complex.continuous_exp.continuousAt.comp ((h3.add continuousAt_const).div_const _)

end BandedSurface

/-- **The sheets near time zero.** -/
theorem BandedSurface.exists_sheets (B : BandedSurface) {U : ℂ → ℂ} (hU : IsPlug U) (k : ℕ)
    [NeZero k] : ∃ (c : Fin k → B.neck.piece → B.piece hU.isPlaneFun k)
      (φ : Fin k → B.neck.piece → ℝ), (∀ i, Piece.IsPart (c i)) ∧
      Pairwise (Disjoint on fun i => range (c i)) ∧
      (⋃ i, range (c i)) = {x | |planeTime (B.base hU.isPlaneFun k x).proj.1| < 1 / 2} ∧
      ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (φ i) ∧ (∀ (g : Fin 2 → ℤˣ) y, φ i (g • y) = φ i y) ∧ ∀ y,
        planeTime (B.base hU.isPlaneFun k (c i y)).proj.1 = Real.log ‖B.neck.plane y‖ / 2 ∧
        ∃ r : ℝ, 0 < r ∧ (B.base hU.isPlaneFun k (c i y)).proj.1 /
          (B.base hU.isPlaneFun k (c i y)).root =
            r * (B.neck.plane y * Complex.exp (φ i y * Complex.I)) := by
  obtain ⟨h, hh, h0, hUh⟩ := hU.exists_log
  let g (i : Fin k) : ℂ × B.neck → RootSpace k (B.hole hU.isPlaneFun) := sheet hU hUh k i
  have hg1 : ∀ i p, (g i p).proj = (squeeze p.1, p.2) := fun _ _ => rfl
  have hg2 : ∀ i p, (g i p).root = Complex.exp (B.bandLog h (squeeze p.1, p.2) / k) *
      Complex.exp (2 * Real.pi * Complex.I / k) ^ (i : ℕ) := fun i p => root_sheet hU hUh i p
  have hgi : ∀ i i', ∀ p ∈ B.neck.region, ∀ p' ∈ B.neck.region, g i p = g i' p' →
      p = p' ∧ i = i' := fun i i' p hp p' hp' h => by
    have h1 : (squeeze p.1, p.2) = (squeeze p'.1, p'.2) := congrArg RootSpace.proj h
    obtain rfl : p = p' := Prod.ext (eq_of_squeeze_eq hp hp' (Prod.ext_iff.1 h1).1)
      (Prod.ext_iff.1 h1).2
    refine ⟨rfl, ?_⟩
    have h2 := congrArg RootSpace.root h
    rw [hg2, hg2, mul_right_inj' (Complex.exp_ne_zero _)] at h2
    exact Fin.ext ((Complex.isPrimitiveRoot_exp k (NeZero.ne k)).pow_inj i.2 i'.2 h2)
  have hmaps : ∀ i, MapsTo (g i) B.neck.region (B.region hU.isPlaneFun k) := fun i p hp => by
    have h1 := norm_squeeze_sq hp
    have h2 := log_mem hp
    have h3 := Real.exp_one_gt_d9
    have h4 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    refine ⟨h4.trans ?_, lt_trans (b := 2) ?_ (by linarith)⟩
    · show 1 / 2 < ‖squeeze p.1‖
      nlinarith [norm_nonneg (squeeze p.1), h2.1]
    · show ‖squeeze p.1‖ < 2
      nlinarith [norm_nonneg (squeeze p.1), h2.2]
  let r : Fin 2 → ℂ × B.neck → ℂ := ![fun p => √√(ratio (‖p.1‖ ^ 2)), 1]
  have hr : ∀ (i : Fin k) (l : Fin 2), ∀ w ∈ B.neck.region,
      B.label hU.isPlaneFun k l (g i w) = r l w ^ 2 * B.neck.label l w := fun i l w hw => by
    fin_cases l
    · show squeeze w.1 = (√√(ratio (‖w.1‖ ^ 2)) : ℂ) ^ 2 * (1 * w.1)
      rw [squeeze, if_pos (show _ ∧ _ from hw), ← Complex.ofReal_pow,
        Real.sq_sqrt (Real.sqrt_nonneg _), one_mul, Complex.real_smul]
    · show (B.angle w.2 : ℂ) = 1 ^ 2 * B.angle w.2
      rw [one_pow, one_mul]
  let c : Fin k → B.neck.piece → B.piece hU.isPlaneFun k := fun i =>
    IsLabelling.map B.neck.isLabelling SurfaceNeck.finrank_neck B.neck.isLocalFrameOn
      (B.isLabelling hU.isPlaneFun k) SurfaceNeck.finrank_neck (B.isLocalFrameOn hU.isPlaneFun k)
      (hmaps i) (hr i)
  have hc : ∀ i y, B.base hU.isPlaneFun k (c i y) = g i (B.neck.base y) := fun i y =>
    IsLabelling.base_map _ _ _
  have hcr : ∀ i, range (c i) = B.base hU.isPlaneFun k ⁻¹' (g i '' B.neck.region) := fun i =>
    IsLabelling.range_map _ _
  have hplane : ∀ i, ∀ w ∈ B.neck.region, IsPlaneAt _ _ _ (planeDeriv squeeze w.1) (g i) w :=
    fun i w hw => isPlaneAt_sheet (B := B) hU hh h0 hUh i hw
  refine ⟨c, fun i y => -((B.bandLog h (squeeze (B.neck.plane y), (B.neck.base y).2)).im +
    i * (2 * Real.pi)) / k, fun i => ?_, fun i i' hi => ?_, ?_,
    fun i => ⟨?_, ?_, fun y => ⟨?_, ?_⟩⟩⟩
  · refine IsLabelling.isPart_map (hmaps i) (hr i)
      (fun w hw => (hplane i w hw).contMDiffAt.contMDiffWithinAt) (fun l => ?_)
      (fun p hp p' hp' h => (hgi i i p hp p' hp' h).1) fun w hw =>
        ⟨_, ?_, (hplane i w hw).mfderiv_eq⟩
    · fin_cases l
      · refine fun w hw => ContinuousAt.continuousWithinAt ?_
        have h1 : 0 < ‖w.1‖ ^ 2 := pow_pos ((Real.exp_pos _).trans hw.1) 2
        have h2 : ContinuousAt ratio (‖w.1‖ ^ 2) :=
          (continuousAt_const.add ((Real.continuousAt_log h1.ne').div_const 32)).div continuousAt_id
            h1.ne'
        have h3 : ContinuousAt (fun w : ℂ × B.neck => ratio (‖w.1‖ ^ 2)) w :=
          ContinuousAt.comp (f := fun w : ℂ × B.neck => ‖w.1‖ ^ 2) h2
            (continuous_fst.norm.pow 2).continuousAt
        exact Complex.continuous_ofReal.continuousAt.comp h3.sqrt.sqrt
      · exact continuousOn_const
    · rw [det_planeMatrix]
      · exact (contDiffAt_squeeze hw).2
      · have h1 := B.isStableFrame.sum_mul_self w.2
        rw [Fin.sum_univ_three] at h1
        refine Quaternion.ext _ _ ((Quaternion.re_mul _ _).trans ?_)
          ((Quaternion.imI_mul _ _).trans ?_) ((Quaternion.imJ_mul _ _).trans ?_)
            ((Quaternion.imK_mul _ _).trans ?_)
        all_goals
          simp only [normalField, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
            Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
            Quaternion.imK_one]
          linarith
  · show Disjoint (range (c i)) (range (c i'))
    rw [hcr, hcr]
    refine Set.disjoint_left.2 ?_
    rintro x ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩
    exact hi (hgi i i' p hp p' hp' (hpx.trans hpx'.symm)).2
  · ext x
    refine mem_iUnion.trans ⟨fun ⟨i, hi⟩ => ?_, fun hx => ?_⟩
    · show |planeTime (B.base hU.isPlaneFun k x).proj.1| < 1 / 2
      obtain ⟨p, -, hpx⟩ := (hcr i).subset hi
      rw [← hpx, hg1]
      exact abs_planeTime_squeeze p.1
    · set q := B.base hU.isPlaneFun k x with hq
      obtain ⟨z, hz, hzq⟩ := exists_squeeze_eq hx
      set L := B.bandLog h q.proj with hL
      have h1 : (q.root / Complex.exp (L / k)) ^ k = 1 := by
        rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k)),
          q.root_pow, hole_eq_exp hU hUh hx, div_self (Complex.exp_ne_zero _)]
      obtain ⟨i, hi, h2⟩ := (Complex.isPrimitiveRoot_exp k (NeZero.ne k)).eq_pow_of_pow_eq_one h1
      refine ⟨⟨i, hi⟩, (hcr _).superset ⟨(z, q.proj.2), hz, ?_⟩⟩
      have h3 : (squeeze z, q.proj.2) = q.proj := by rw [hzq]
      refine RootSpace.ext h3 ((hg2 ⟨i, hi⟩ (z, q.proj.2)).trans ?_)
      rw [h2, h3, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · refine ((Complex.imCLM.contDiff.contMDiff.comp ((contMDiff_bandLog hh h0).comp ?_)).add
      contMDiff_const).neg.div_const _
    exact fun y => ((contDiffAt_squeeze (SurfaceNeck.base_mem y)).1.contMDiffAt.comp y
      (SurfaceNeck.contMDiff_plane y)).prodMk
        (contMDiffAt_snd.comp y (SurfaceNeck.contMDiff_base y))
  · intro g y
    show -((B.bandLog h (squeeze (B.neck.base (g • y)).1, (B.neck.base (g • y)).2)).im +
      i * (2 * Real.pi)) / k = _
    rw [SurfaceNeck.base_smul]
    rfl
  · rw [hc, hg1]
    exact planeTime_squeeze (SurfaceNeck.base_mem y)
  · have h1 := SurfaceNeck.base_mem y
    set p := B.neck.base y with hp
    set L := B.bandLog h (squeeze p.1, p.2) with hL
    refine ⟨√(ratio (‖p.1‖ ^ 2)) * Real.exp (-L.re / k), mul_pos (Real.sqrt_pos.2 (ratio_pos h1))
      (Real.exp_pos _), ?_⟩
    rw [hc, hg1]
    show squeeze p.1 / Complex.exp ((L + i * (2 * Real.pi * Complex.I)) / k) =
      _ * (p.1 * Complex.exp ((-(L.im + i * (2 * Real.pi)) / k : ℝ) * Complex.I))
    have h2 : -((L + i * (2 * Real.pi * Complex.I)) / k) = ((-L.re / k : ℝ) : ℂ) +
        ((-(L.im + i * (2 * Real.pi)) / k : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im L]
      push_cast
      ring
    rw [div_eq_mul_inv, ← Complex.exp_neg, h2, Complex.exp_add, squeeze,
      if_pos (show _ ∧ _ from h1), Complex.real_smul]
    push_cast
    ring

end FurtherProofs.PropertyP
