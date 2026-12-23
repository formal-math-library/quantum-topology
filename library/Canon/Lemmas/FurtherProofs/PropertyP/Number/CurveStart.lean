/-
A connection on a cylinder whose self-dual curvature is a multiple of the Kähler form.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ConformalFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCover
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CylinderCover
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SplitPair
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Winding
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# The first connection on the cylinder

The product of the plane and a covering of the curve of genus two covers the cylinder.  The map of
the curve to the sphere and a function of the plane which winds once around the circle on the right
give a connection with support in a strip, hence one on the cylinder.  It is flat on both ends, and
the self-dual part of its curvature is a multiple of the Kähler form, of compact support.

## Main definition

* `FurtherProofs.PropertyP.curveStart`: the connection on the cylinder.

## Main results

* `FurtherProofs.PropertyP.isConnection_curveStart`: it is a twisted connection.
* `FurtherProofs.PropertyP.curvature_curveStart`: it is flat on both ends.
* `FurtherProofs.PropertyP.exists_selfDualForm_curveStart`: the self-dual part of the curvature.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)

/-- The frame of the product of the plane and the covering of the curve. -/
def coverFrame (n : Fin 3 → Curve 2 → ℝ) (u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r) :
    Fin 4 → (z : ℂ × curveRoots.Cover) → TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) z :=
  stableFrame planeFrame (fun i p => n i (curveRoots.proj p)) (curveRoots.liftFrame u)

include hu in
theorem coverNormal_mul_frameDeriv (i : Fin 3) (p : curveRoots.Cover) :
    coverNormal p * frameDeriv (curveRoots.liftFrame u) i coverNormal p = n (i + 2)
      (curveRoots.proj p) • frameDeriv (curveRoots.liftFrame u) (i + 1) coverNormal p - n (i + 1)
        (curveRoots.proj p) • frameDeriv (curveRoots.liftFrame u) (i + 2) coverNormal p := by
  obtain ⟨N, -, hN, D, hD, hD'⟩ := exists_eventually_coverNormal_eq p
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℂ, ∀ i, u i (curveRoots.proj p) = v i := ⟨_, fun i => rfl⟩
  have h0 : Complex.I * v i = n (i + 2) (curveRoots.proj p) • v (i + 1) -
      n (i + 1) (curveRoots.proj p) • v (i + 2) := by
    rw [← hv, ← hv, ← hv]
    exact hu (curveRoots.proj p) i
  have h1 : ∀ i, frameDeriv (curveRoots.liftFrame u) i coverNormal p = D (v i) := fun i => by
      have h2 := hD.comp p ((RootData.contMDiff_proj (n := ∞) p).mdifferentiableAt
        (by simp)).hasMFDerivAt
      have h3 := (h2.congr_of_eventuallyEq hN).mfderiv
      exact (congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L (curveRoots.liftFrame u i p)) h3).trans
        (congrArg D ((RootData.mfderiv_proj_liftFrame i p).trans (hv i)))
  rw [h1, h1, h1, ← hD', h0, map_sub, map_smul, map_smul]

theorem frameDeriv_planeFrame_id (i : Fin 2) (z : ℂ) :
    frameDeriv planeFrame i (id : ℂ → ℂ) z = (![1, Complex.I] : Fin 2 → ℂ) i :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L (![1, Complex.I] i)) mfderiv_id

/-- The derivatives of the coordinate of the plane. -/
theorem frameDeriv_coverFrame_fst (i : Fin 4) (z : ℂ × curveRoots.Cover) :
    frameDeriv (coverFrame n u) i Prod.fst z =
      (Fin.cons 1 fun k => n k (curveRoots.proj z.2) * Complex.I : Fin 4 → ℂ) i := by
  refine (frameDeriv_stableFrame_comp_fst mdifferentiableAt_id i).trans ?_
  refine Fin.cases (frameDeriv_planeFrame_id 0 z.1) (fun k => ?_) i
  exact (congrArg (n k (curveRoots.proj z.2) • ·) (frameDeriv_planeFrame_id 1 z.1)).trans
    Complex.real_smul

/-- The derivatives of the map to the sphere. -/
theorem frameDeriv_coverFrame_snd (i : Fin 4) (z : ℂ × curveRoots.Cover) :
    frameDeriv (coverFrame n u) i (fun z => coverNormal z.2) z =
      (Fin.cons 0 fun k => frameDeriv (curveRoots.liftFrame u) k coverNormal z.2 :
        Fin 4 → ℍ[ℝ]) i :=
  frameDeriv_stableFrame_comp_snd ((contMDiff_coverNormal z.2).mdifferentiableAt (by simp)) i

include hn hu in
theorem isSplitPair_coverNormal : IsSplitPair (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (coverFrame n u)
    (fun i z => n i (curveRoots.proj z.2)) Prod.fst fun z => coverNormal z.2 where
  contMDiff_fst := contMDiff_fst
  contMDiff_snd := contMDiff_coverNormal.comp contMDiff_snd
  sum_mul_self z := hn.sum_mul_self _
  mul_self z := coverNormal_mul_self _
  fst_zero z := frameDeriv_coverFrame_fst 0 z
  fst_succ k z := frameDeriv_coverFrame_fst k.succ z
  snd_zero z := frameDeriv_coverFrame_snd 0 z
  snd_succ k z := by
    simp only [frameDeriv_coverFrame_snd]
    exact coverNormal_mul_frameDeriv hu k z.2

/-! ### The connection on the covering -/

/-- The connection on the product of the plane and the covering of the curve. -/
def stripStart (n : Fin 3 → Curve 2 → ℝ) (u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r) :
    Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ] :=
  pairForm (coverFrame n u) Prod.fst (fun z => coverNormal z.2) windingRate
    fun w => (windingFun w - 1) / 2

theorem contDiff_windingFun_sub : ContDiff ℝ ∞ fun w => (windingFun w - 1) / 2 :=
  (contDiff_windingFun.sub contDiff_const).div_const 2

include hn in
theorem isLocalFrameOn_coverFrame : IsLocalFrameOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) ∞
    (coverFrame n u) univ :=
  isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame (hn.liftFrame curveRoots)

include hn in
theorem contMDiff_stripStart (i : Fin 4) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (stripStart n u i) :=
  contMDiff_sphereForm (contMDiff_coverNormal.comp contMDiff_snd) (isLocalFrameOn_coverFrame hn)
    (contMDiff_conjForm (isLocalFrameOn_coverFrame hn) contMDiff_fst contDiff_windingRate)
    (contDiff_windingFun_sub.comp_contMDiff contMDiff_fst) i

/-- The connection vanishes outside a strip. -/
theorem stripStart_eq_zero (i : Fin 4) (z : ℂ × curveRoots.Cover) (hz : 1 / 4 < |z.1.im|) :
    stripStart n u i z = 0 := by
  simp [stripStart, pairForm, sphereForm, conjForm, windingRate_of_lt_abs_im hz,
    windingFun_of_abs_im hz.le, turnedBy_zero]

theorem isStripFun_stripStart (a : Fin 2 → ℤˣ) (i : Fin 4) : IsStripFun a (stripStart n u i) :=
  isStripFun_of_eq_zero (stripStart_eq_zero i)

/-- The connection vanishes on the left. -/
theorem stripStart_of_re_lt (i : Fin 4) (z : ℂ × curveRoots.Cover) (hz : z.1.re < -3 / 2) :
    stripStart n u i z = 0 := by
  simp [stripStart, pairForm, sphereForm, conjForm, windingRate_of_re_lt hz,
    windingFun_of_re_le hz.le, turnedBy_zero]

/-- The connection has no component in the direction of time on the right. -/
theorem stripStart_zero_of_lt_re (z : ℂ × curveRoots.Cover) (hz : 3 / 2 < z.1.re) :
    stripStart n u 0 z = 0 := by
  simp [stripStart, pairForm, sphereForm, conjForm, frameDeriv_coverFrame_fst,
    frameDeriv_coverFrame_snd, windingRate_of_lt_re hz]

/-- The connection does not depend on time on the right. -/
theorem stripStart_congr_of_lt_re (i : Fin 4) {w w' : ℂ} (hw : 3 / 2 < w.re) (hw' : 3 / 2 < w'.re)
    (h : w.im = w'.im) (p : curveRoots.Cover) :
    stripStart n u i (w, p) = stripStart n u i (w', p) := by
  simp only [stripStart, pairForm, sphereForm, conjForm, frameDeriv_coverFrame_fst,
    frameDeriv_coverFrame_snd, windingRate_of_lt_re hw, windingRate_of_lt_re hw',
    windingFun_of_le_re hw.le, windingFun_of_le_re hw'.le, h]

theorem re_stripStart (i : Fin 4) (z : ℂ × curveRoots.Cover) : (stripStart n u i z).re = 0 := by
  have h1 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun z : ℂ × curveRoots.Cover => coverNormal z.2 := contMDiff_coverNormal.comp contMDiff_snd
  unfold stripStart pairForm
  exact re_sphereForm h1 (fun z => coverNormal_mul_self z.2) i z

/-- The connection is twisted. -/
theorem stripStart_smul (i : Fin 4) (g : Fin 2 → ℤˣ) (w : ℂ) (p : curveRoots.Cover) :
    stripStart n u i (w, g • p) = pairTwist g * stripStart n u i (w, p) * (pairTwist g)⁻¹ := by
  have h0 : IsTwist (curveRoots.liftFrame u) pairTwist := curveRoots.isTwist u
  have h1 : frameDeriv (coverFrame n u) i Prod.fst (w, g • p) =
      frameDeriv (coverFrame n u) i Prod.fst (w, p) := by
    rw [frameDeriv_coverFrame_fst, frameDeriv_coverFrame_fst]
    rfl
  have h2 : frameDeriv (coverFrame n u) i (fun z => coverNormal z.2) (w, g • p) = pairTwist g *
      frameDeriv (coverFrame n u) i (fun z => coverNormal z.2) (w, p) * (pairTwist g)⁻¹ := by
    rw [frameDeriv_coverFrame_snd, frameDeriv_coverFrame_snd]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · exact IsTwisted.frameDeriv coverNormal_smul h0
        (contMDiff_coverNormal.mdifferentiable (by simp)) i g p
  unfold stripStart pairForm
  simp only [sphereForm, conjForm, h1, h2, coverNormal_smul, turnedBy_conj (h0.ne_zero g)]
  simp [mul_add, add_mul, mul_assoc, h0.ne_zero g]

/-- The factor of the self-dual part of the curvature. -/
def startDensity (u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r) (z : ℂ × curveRoots.Cover) :
    ℝ :=
  (‖windingFun z.1‖ ^ 2 - 1) / 4 *
      ∑ k : Fin 3, ‖frameDeriv (curveRoots.liftFrame u) k coverNormal z.2‖ ^ 2 -
    ((fderiv ℝ windingRate z.1 1).re + (fderiv ℝ windingRate z.1 Complex.I).im)

private theorem re_add_norm_sq (w : ℂ) :
    ((windingFun w - 1) / 2).re + ‖(windingFun w - 1) / 2‖ ^ 2 = (‖windingFun w‖ ^ 2 - 1) / 4 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

private theorem fderiv_windingFun_sub (w c : ℂ) :
    fderiv ℝ (fun w => (windingFun w - 1) / 2) w c = fderiv ℝ windingFun w c / 2 := by
  have h1 : HasFDerivAt (fun w => (windingFun w - 1) / 2) _ w :=
    (((contDiff_windingFun.differentiable (by simp) w).hasFDerivAt.sub_const 1).mul_const 2⁻¹)
  rw [h1.fderiv]
  simp [div_eq_inv_mul]

include hn hu in
/-- **The self-dual part of the curvature** is a multiple of the parallel form. -/
theorem selfDualCurvature_stripStart (j : Fin 3) (z : ℂ × curveRoots.Cover) :
    selfDualCurvature (isLocalFrameOn_coverFrame hn) (stripStart n u) j z =
      (n j (curveRoots.proj z.2) * startDensity u z) • coverNormal z.2 := by
  refine ((isSplitPair_coverNormal hn hu).selfDualCurvature_pairForm (isLocalFrameOn_coverFrame hn)
    contDiff_windingRate contDiff_windingFun_sub (fun w => ?_) j z).trans ?_
  · rw [fderiv_windingFun_sub, fderiv_windingFun_sub]
    linear_combination fderiv_windingFun_add w / 2
  · simp only [re_add_norm_sq, frameDeriv_coverFrame_snd, Fin.cons_succ, startDensity]
    ring_nf

include hn hu in
/-- **The connection is flat** on both ends. -/
theorem curvature_stripStart (i j : Fin 4) {z : ℂ × curveRoots.Cover} (hz : 3 / 2 < |z.1.re|) :
    curvature (isLocalFrameOn_coverFrame hn) (stripStart n u) i j z = 0 := by
  refine ((isSplitPair_coverNormal hn hu).curvature_pairForm (isLocalFrameOn_coverFrame hn)
    contDiff_windingRate contDiff_windingFun_sub i j z).trans ?_
  obtain ⟨r, hr⟩ := exists_fderiv_windingRate_eq hz
  have h1 (c) : halfCovDeriv windingRate (fun w => (windingFun w - 1) / 2) z.1 c = 0 := by
    rw [halfCovDeriv, fderiv_windingFun_sub, fderiv_windingFun_eq hz]
    ring
  rw [re_add_norm_sq, h1, h1, hr, hr, norm_windingFun_eq_one hz.le, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul, Complex.conj_im, Complex.conj_im, turnedBy_zero]
  have h3 : ∀ a b : ℝ, r * a * -b - r * b * -a = 0 := fun a b => by ring
  rw [h3]
  simp

/-! ### The connection on the cylinder -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {P : ℂ × curveRoots.Cover → M} {a : Fin 2 → ℤˣ} (hP : IsStripCover a (coverFrame n u) e τ P)

/-- The connection on the cylinder. -/
def curveStart (i : Fin 4) : M → ℍ[ℝ] := hP.descend (stripStart n u i)

include hn in
theorem isConnection_curveStart : IsConnection I pairTwist (curveStart hP) := fun i =>
  ⟨hP.contMDiff_descend (contMDiff_stripStart hn i) (isStripFun_stripStart a i), fun x => by
    obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
    rw [curveStart, hP.descend_apply (isStripFun_stripStart a i) hz, re_stripStart], fun g x => by
    obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
    have hz' : |(z.1, g • z.2).1.im| < 3 / 4 := hz
    rw [← hP.smul g z.1 z.2, curveStart, hP.descend_apply (isStripFun_stripStart a i) hz',
      hP.descend_apply (isStripFun_stripStart a i) hz, stripStart_smul]⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)

include hn hu in
/-- **The connection is flat** on both ends. -/
theorem curvature_curveStart (i j : Fin 4) {x : M} (hx : 3 / 2 < |τ x|) :
    curvature he (curveStart hP) i j x = 0 := by
  obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
  rw [hP.height] at hx
  exact (hP.curvature_descend he (isLocalFrameOn_coverFrame hn) (contMDiff_stripStart hn)
    (isStripFun_stripStart a) i j hz).trans (curvature_stripStart hn hu i j hx)

omit [FiniteDimensional ℝ E] in
include hn in
theorem contMDiff_startDensity : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ (startDensity u) := by
  have h1 : ContDiff ℝ ∞ fun w => (‖windingFun w‖ ^ 2 - 1) / 4 :=
    (contDiff_windingFun.norm_sq ℝ |>.sub contDiff_const).div_const 4
  have h2 : ContDiff ℝ ∞ (fderiv ℝ windingRate) := contDiff_windingRate.fderiv_right (by simp)
  have h3 : ContDiff ℝ ∞ fun w => (fderiv ℝ windingRate w 1).re +
      (fderiv ℝ windingRate w Complex.I).im :=
    (Complex.reCLM.contDiff.comp (h2.clm_apply contDiff_const)).add
      (Complex.imCLM.contDiff.comp (h2.clm_apply contDiff_const))
  have h4 : ∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞
      (frameDeriv (curveRoots.liftFrame u) k coverNormal) := fun k =>
    contMDiff_frameDeriv ((hn.liftFrame curveRoots).contMDiff_tangent k) contMDiff_coverNormal
  have h5 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun p : curveRoots.Cover =>
      ∑ k : Fin 3, ‖frameDeriv (curveRoots.liftFrame u) k coverNormal p‖ ^ 2 :=
    ContMDiff.sum fun k _ => (contDiff_norm_sq ℝ).comp_contMDiff (h4 k)
  exact ((h1.comp_contMDiff contMDiff_fst).mul (h5.comp contMDiff_snd)).sub
    (h3.comp_contMDiff contMDiff_fst)

theorem startDensity_eq_zero {z : ℂ × curveRoots.Cover} (hz : 1 / 4 < |z.1.im| ∨ 3 / 2 < |z.1.re|) :
    startDensity u z = 0 := by
  rcases hz with hz | hz
  · simp [startDensity, fderiv_windingRate_of_lt_abs_im hz, windingFun_of_abs_im hz.le]
  · obtain ⟨r, hr⟩ := exists_fderiv_windingRate_eq hz
    simp [startDensity, hr, norm_windingFun_eq_one hz.le]

/-- The factor is invariant. -/
theorem startDensity_smul (g : Fin 2 → ℤˣ) (w : ℂ) (p : curveRoots.Cover) :
    startDensity u (w, g • p) = startDensity u (w, p) := by
  have h1 : ∀ k, ‖frameDeriv (curveRoots.liftFrame u) k coverNormal (g • p)‖ =
      ‖frameDeriv (curveRoots.liftFrame u) k coverNormal p‖ := fun k => by
    rw [IsTwisted.frameDeriv coverNormal_smul (curveRoots.isTwist u)
      (contMDiff_coverNormal.mdifferentiable (by simp)) k g p, norm_mul, norm_mul, norm_inv,
      norm_pairTwist, one_mul, inv_one, mul_one]
  simp only [startDensity, h1]

/-- The multiples of the form given by the normal. -/
theorem formLeft_normalField {R : Type*} (n : Fin 3 → R → ℝ) (r : R) (v : ℍ[ℝ]) :
    formLeft (normalField n r) (functionForm v) =
      WithLp.toLp 2 (Fin.cons 0 fun i => n i r • v : Fin 4 → ℍ[ℝ]) := by
  have h0 : functionForm v 0 = v := rfl
  have h1 : functionForm v 1 = 0 := functionForm_apply_succ v 0
  have h2 : functionForm v 2 = 0 := functionForm_apply_succ v 1
  have h3 : functionForm v 3 = 0 := functionForm_apply_succ v 2
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [formLeft, normalField, h0, h1, h2, h3]
  · fin_cases i <;> simp [formLeft, normalField, h0, h1, h2, h3] <;> rfl

include hn hu in
/-- **The self-dual curvature** is a multiple of the Kähler form with compact support. -/
theorem exists_selfDualForm_curveStart [T2Space M] {s : M → ℍ[ℝ]}
    (hs : ∀ z, s (P z) = normalField n (curveRoots.proj z.2)) :
    ∃ φ : M → ℍ[ℝ], IsTwistedTest I pairTwist φ ∧ ∀ x, selfDualForm (selfDualCurvature he
      (curveStart hP)) x = formLeft (s x) (functionForm (φ x)) := by
  set F : ℂ × curveRoots.Cover → ℍ[ℝ] := fun z => startDensity u z • coverNormal z.2
  have hF : IsStripFun a F := isStripFun_of_eq_zero fun z hz => by
    simp only [F, startDensity_eq_zero (Or.inl hz), zero_smul]
  refine ⟨hP.descend F, ⟨hP.contMDiff_descend ((contMDiff_startDensity hn).smul
    (contMDiff_coverNormal.comp contMDiff_snd)) hF, ?_, fun x => ?_, fun g x => ?_⟩, fun x => ?_⟩
  · refine HasCompactSupport.intro ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_univ
      |>.image hP.isLocalDiffeomorph.contMDiff.continuous :
        IsCompact (P '' ((Icc (-3 / 2) (3 / 2) ×ℂ Icc (-1 / 4) (1 / 4)) ×ˢ univ))) fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
    rw [hP.descend_apply hF hz]
    by_contra h0
    have h1 : ¬(1 / 4 < |z.1.im| ∨ 3 / 2 < |z.1.re|) := fun h1 => h0 (by
      simp only [F, startDensity_eq_zero h1, zero_smul])
    rw [not_or, not_lt, not_lt, abs_le, abs_le] at h1
    exact hx ⟨z, ⟨Complex.mem_reProdIm.2 ⟨⟨by linarith [h1.2.1], h1.2.2⟩, by linarith [h1.1.1],
      h1.1.2⟩, mem_univ _⟩, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
    rw [hP.descend_apply hF hz, Quaternion.re_smul,
      Quaternion.re_eq_zero_of_mul_self (coverNormal_mul_self _), smul_zero]
  · obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
    have hz' : |(z.1, g • z.2).1.im| < 3 / 4 := hz
    rw [← hP.smul g z.1 z.2, hP.descend_apply hF hz', hP.descend_apply hF hz]
    simp only [F, startDensity_smul, coverNormal_smul, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
    rw [hs, hP.descend_apply hF hz, formLeft_normalField, selfDualForm]
    refine congrArg (WithLp.toLp 2) (congrArg (Fin.cons 0) (funext fun i => ?_))
    have h1 := fun i j => hP.curvature_descend he (isLocalFrameOn_coverFrame hn)
      (contMDiff_stripStart hn) (isStripFun_stripStart a) i j hz
    rw [smul_smul]
    refine Eq.trans ?_ (selfDualCurvature_stripStart hn hu i z)
    exact congrArg₂ (· + ·) (h1 _ _) (h1 _ _)

end FurtherProofs.PropertyP
