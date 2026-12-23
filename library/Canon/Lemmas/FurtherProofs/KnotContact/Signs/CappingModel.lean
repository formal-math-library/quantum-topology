/-
The linear problem of an operator with one end at a chord.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ChordIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections

/-!
# Operators with one end at a chord

The cylinder over a chord, in the coordinate of the half plane and cut off near the origin, is a map
of the half plane.  Its linearised equation, with a boundary condition that joins the tangent spaces
of the cone at the two ends of the chord, is that of a puncture at the chord outside a disc.  Its
index is the degree of the chord plus two, and two minus the degree for the reversed cylinder,
however it is changed in a compact part.

## Main results

* `KnotContact.DiscProblem.hasRadial_of_const`, `KnotContact.DiscProblem.isGaugedBy_of_static`:
  problems without punctures that are invariant under scaling far out.
* `KnotContact.LinkChord.exists_model`: the problem of a chord.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)
open KnotContact.Compactness (fibreScaling)

noncomputable section

namespace KnotContact

/-- Far along the strip the exponential function is large. -/
theorem le_norm_exp {M : ℝ} {w : ℂ} (h : Real.log (max 1 M) < 1 * w.re) : M ≤ ‖Complex.exp w‖ := by
  rw [one_mul, Real.log_lt_iff_lt_exp (by positivity), ← Complex.norm_exp] at h
  exact ((le_max_right _ _).trans_lt h).le

namespace DiscProblem

variable {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {r : Vec} {R : ℝ}

/-- A constant solution far out is the limit of a section. -/
theorem hasRadial_of_const (hr : r ≠ 0) (hB : ContDiffOn ℝ ∞ B upperHalf)
    (hF : ∀ s, r ∈ range (F s)) (h : ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z r = 0) :
    (⟨0, Fin.elim0, F, B, r, 0, Fin.elim0⟩ : DiscProblem).HasRadial := by
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (‖z‖ ^ 2 - R ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hχ1 {z : ℂ} (hz : |R| + 1 < ‖z‖) : χ z = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs R, abs_nonneg R])
  set η : ℂ → Vec := upperHalf.indicator fun z => χ z • r
  have hη {z : ℂ} (hz : z ∈ upperHalf) : η z = χ z • r := indicator_of_mem hz _
  have hηs : ContDiffOn ℝ ∞ η upperHalf :=
    (hχ.smul contDiff_const).contDiffOn.congr fun z hz => hη hz
  have hfar {w : ℂ} (hw : w ∈ endStrip) (hM : Real.log (max 1 (|R| + 2)) < 1 * w.re) :
      η (Complex.exp w) = r := by
    rw [hη (mapsTo_exp_upperHalf hw), hχ1 (by linarith [le_norm_exp hM]), one_smul]
  refine ⟨hr, η, ⟨fun z hz => indicator_of_notMem (puncturedHalf_elim0 ▸ hz) _,
      puncturedHalf_elim0 ▸ hηs, fun s _ => ?_, fun i => i.elim0, 1,
      (isExpDecaying_zero 1).congr fun w hw hM => by rw [hfar hw hM, one_smul, sub_self]⟩,
    ⟨fun z hz => if_neg hz, ?_, fun i => i.elim0,
      (isExpDecaying_zero 1).congr (R := Real.log (max 1 (|R| + 2))) fun w hw hM => ?_⟩,
    (isExpDecaying_zero 1).congr fun w hw hM => by rw [hfar hw hM, sub_self]⟩
  · obtain ⟨v, hv⟩ := hF s
    exact ⟨χ s • v, by rw [map_smul, hη (by simp [upperHalf])]; exact congrArg _ hv⟩
  · have h1 := hηs.fderivWithin uniqueDiffOn_upperHalf (m := ∞) (by simp)
    have h2 (v : ℂ) := h1.clm_apply (contDiffOn_const (c := v))
    rw [puncturedHalf_elim0]
    exact (((h2 1).add ((h2 Complex.I).const_smul Complex.I)).add (hB.clm_apply hηs)).congr
      fun z hz => if_pos (puncturedHalf_elim0.symm ▸ hz)
  · have h1 := le_norm_exp hM
    set z := Complex.exp w
    have hz : z ∈ upperHalf := mapsTo_exp_upperHalf hw
    have h2 : η =ᶠ[𝓝[upperHalf] z] fun _ => r := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (show |R| + 1 < ‖z‖ by linarith))] with v hv hv'
      rw [hη hv, hχ1 hv', one_smul]
    have h3 : fderivWithin ℝ η upperHalf z = 0 := by
      rw [h2.fderivWithin_eq (hfar hw hM)]
      exact fderivWithin_const_apply _
    rw [DiscProblem.operator, dbarOperator, if_pos (puncturedHalf_elim0.symm ▸ hz), h3, hfar hw hM]
    change (starRingEnd ℂ) z • (0 + Complex.I • 0 + B z r) = 0
    rw [h z hz (by linarith [le_abs_self R]), smul_zero, add_zero, add_zero, smul_zero]

/-- A change of frame that far out is invariant under scaling, like the term of order zero in it,
is a gauge. -/
theorem isGaugedBy_of_static {Φ : ℂ → Vec →L[ℂ] Vec} {T : ℝ → Vec →L[ℝ] Vec} (hR : 0 < R)
    (hB : ContDiffOn ℝ ∞ B upperHalf) (hΦ : ContDiffOn ℝ ∞ Φ upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z))
    (hF : ∀ s : ℝ, range (F s) = Φ s '' CR.realSubspace 3) (hT : ContDiffOn ℝ ∞ T (Icc 0 Real.pi))
    (hs : ∀ z ∈ upperHalf, R ≤ ‖z‖ → ∀ t ≥ (1 : ℝ), Φ (t * z) = Φ z)
    (h : ∀ z ∈ upperHalf, R ≤ ‖z‖ → (starRingEnd ℂ) z • gaugePotential Φ B z = T z.arg) :
    (⟨0, Fin.elim0, F, B, r, 0, Fin.elim0⟩ : DiscProblem).IsGaugedBy Φ fun _ => T := by
  have hθ {θ : ℝ} (h : θ ∈ Icc 0 Real.pi) : (Real.log R + θ * Complex.I : ℂ) ∈ endStrip := by
    simpa [endStrip] using h
  refine ⟨fun i => i.elim0, puncturedHalf_elim0 ▸ hB, puncturedHalf_elim0 ▸ hΦ,
    fun z hz => hb z (puncturedHalf_elim0 ▸ hz), fun s _ => hF s, fun _ => hT, fun i => i.elim0,
    ⟨fun θ => Φ (Complex.exp (Real.log R + θ * Complex.I)), hΦ.comp ?_ fun θ h =>
      mapsTo_exp_upperHalf (hθ h), fun θ h => hb _ (mapsTo_exp_upperHalf (hθ h)),
      (isExpDecaying_zero 1).congr (R := Real.log (max 1 R)) fun w hw hM => sub_eq_zero.2 ?_⟩,
    fun i => i.elim0,
    (isExpDecaying_zero 1).congr (R := Real.log (max 1 R)) fun w hw hM => sub_eq_zero.2 ?_⟩
  · exact (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).cexp.contDiffOn
  · have h1 : Real.log R ≤ w.re := by
      rw [← one_mul w.re]
      exact (Real.log_le_log hR (le_max_right _ _)).trans hM.le
    have h2 : Complex.exp w = (Real.exp (w.re - Real.log R) : ℝ) *
        Complex.exp (Real.log R + w.im * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      exact congrArg _ (Complex.ext (by simp) (by simp))
    rw [h2]
    refine hs _ (mapsTo_exp_upperHalf (hθ hw)) ?_ _ (Real.one_le_exp (by linarith))
    simp [Complex.norm_exp, Real.exp_log hR]
  · rw [h _ (mapsTo_exp_upperHalf hw) (le_norm_exp hM), ← Complex.log_im, Complex.log_exp
      (by linarith [hw.1, Real.pi_pos]) hw.2]

end DiscProblem

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- Far out the cut-off logarithm is one. -/
theorem cutLog_exp {w : ℂ} (hw : w ∈ endStrip) (h : Real.log 2 ≤ w.re) :
    cutLog (Complex.exp w) = w := by
  rw [cutLog_of_two_le, halfLog_exp hw.1 hw.2]
  rw [Complex.norm_exp]
  exact (Real.log_le_iff_le_exp two_pos).1 h

/-- Two changes of frame of `ℝ³` of negative determinant are joined by a smooth path. -/
theorem exists_path_of_det_neg {A A' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} (hA : A.det < 0)
    (hA' : A'.det < 0) : ∃ γ : ℝ → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, ContDiff ℝ ∞ γ ∧
      (∀ s, Function.Bijective (γ s)) ∧ (∀ s, 1 ≤ s → γ s = A) ∧ ∀ s ≤ -1, γ s = A' := by
  set M := LinearMap.toMatrix' A.toLinearMap
  set M' := LinearMap.toMatrix' A'.toLinearMap
  have hM : M.det = A.det := LinearMap.det_toMatrix' _
  have hM' : M'.det = A'.det := LinearMap.det_toMatrix' _
  obtain ⟨g, hg, h0, h1, hd⟩ := FloerAnalysis.Orientation.exists_smoothPath_of_det_pos
    (A := M⁻¹ * M') (by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hM, hM']
      exact mul_pos_of_neg_of_neg (inv_lt_zero.2 hA) hA')
  have hu : IsUnit M.det := (hM ▸ hA.ne : M.det ≠ 0).isUnit
  set σ : ℝ → ℝ := fun s => Real.smoothTransition ((1 - s) / 2)
  refine ⟨fun s => (Matrix.toLin' (M * g (σ s))).toContinuousLinearMap, ?_, fun s => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => ?_
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Matrix.mul_apply]
    exact ContDiff.sum fun j _ => (ContDiff.sum fun k _ =>
      contDiff_const.mul ((hg k j).comp hσ)).mul contDiff_const
  · have h : IsUnit (M * g (σ s)) := (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [Matrix.det_mul]
      exact hu.mul (hd _).isUnit)
    exact (Matrix.toLin'OfInv (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h))
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h))).symm.bijective
  · have h : σ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h, h0, mul_one]
    ext v
    simp [M]
  · have h : σ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [h, h1, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    ext v
    simp [M']

namespace FramedTarget

variable {T : FramedTarget} {κ : ℝ} {u U : ℂ → Phase} {w z : ℂ}

/-- Where a map is a cylinder in the coordinate of the strip, the term of order zero is that of the
cylinder. -/
theorem IsComplex.conj_exp_smul_potential (hT : T.IsComplex) (hi : T.IsInvariant)
    (hU : IsCylinderMap U κ)
    (hUT : ∀ w, fderiv ℝ U w 1 + T.acs (U w) (fderiv ℝ U w Complex.I) = 0) (hw : w ∈ endStrip)
    (hu : (fun w => u (Complex.exp w)) =ᶠ[𝓝[endStrip] w] U) :
    (starRingEnd ℂ) (Complex.exp w) • T.potential u (Complex.exp w) = T.endTerm U w.im := by
  have h0 := hU.2.1 (w.im * Complex.I)
  have hs := uniqueDiffOn_endStrip w hw
  have huw : u (Complex.exp w) = U w := hu.self_of_nhdsWithin hw
  have hd := ((hU.1.differentiable (by simp) w).differentiableWithinAt
    (s := endStrip)).congr_of_eventuallyEq hu huw
  have hd' : DifferentiableWithinAt ℝ (fun w => u ((0 : ℝ) + Complex.exp w)) endStrip w := by
    simpa using hd
  have h1 := differentiableWithinAt_of_comp_exp hw hd'
  rw [Complex.ofReal_zero, zero_add] at h1
  have hA : (fderivWithin ℝ u upperHalf (Complex.exp w)).comp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) = fderiv ℝ U w := by
    ext1 v
    have h := fderivWithin_comp_exp hw hd' v
    simp only [Complex.ofReal_zero, zero_add] at h
    rw [hu.fderivWithin_eq huw, (hU.1.differentiable (by simp) w).fderivWithin hs] at h
    exact h.symm
  have h2 : fderiv ℝ U w = (fibreScaling (Real.exp (κ * w.re))).comp
      (fderiv ℝ U (w.im * Complex.I)) := by
    have h := (hU.1.differentiable (by simp) (w.im * Complex.I)).hasFDerivAt
    have h' : HasFDerivAt (fun v => U (v + w.re)) _ (w.im * Complex.I) :=
      ((fibreScaling (Real.exp (κ * w.re))).hasFDerivAt.comp (w.im * Complex.I)
        h).congr_of_eventuallyEq (Eventually.of_forall fun v => hU.2.2 v w.re)
    rw [← h'.fderiv, fderiv_comp_add_right, add_comm, Complex.re_add_im]
  have h3 : T.endVector w.im (U w) (fderiv ℝ U w) = fderiv ℝ U w Complex.I := by
    simp [endVector, hUT]
  have hmem := mapsTo_exp_upperHalf hw
  rw [potential_eq, hT.termOn_eq (uniqueDiffOn_upperHalf _ hmem) h1 (huw ▸ hU.2.1 w), huw,
    hT.conj_exp_smul_zeroTerm (hU.2.1 w), hA, h3, h2, hU.eq_scaleFibre w, hT.endTerm_eq hU hw]
  exact hT.zeroTerm_scale (Real.exp_pos _) h0 hi _ _

end FramedTarget

namespace LinkChord

/-- The vector of the symplectisation has the same coordinates all along a cylinder. -/
theorem inverse_radial (hJ : IsCylindrical J) (c : LinkChord K p) (b : Bool) (w : ℂ) :
    (complexFrame J (c.cylinder b w)).inverse (0, (c.cylinder b w).2) = c.radial J := by
  have key {x : Phase} (hx : x.2 ≠ 0) := hJ.inverse_complexFrame_radial hx
    ((isComplex_linkTarget (K := K) (p := p) hJ).isInvertible hx)
  have hn (a : ℝ) (v : Space) : ‖Real.exp a • v‖⁻¹ • Real.exp a • v = ‖v‖⁻¹ • v := by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (Real.exp_ne_zero a), mul_one]
  rw [key ((c.isCylinderMap b).2.1 w), radial, key (norm_ne_zero_iff.1 (by simp [c.norm_start]))]
  funext i
  exact congrArg (fun v : Space => -((v i : ℝ) * Complex.I)) (hn _ _)

/-- The ends of a cylinder lie over those of the chord. -/
theorem exists_cylinder_eq (c : LinkChord K p) (b : Bool) (w : ℂ) :
    (w.im = 0 → ∃ a > 0, c.cylinder b w = scaleFibre a (bif b then c.finish else c.start)) ∧
      (w.im = Real.pi →
        ∃ a > 0, c.cylinder b w = scaleFibre a (bif b then c.start else c.finish)) := by
  have h (v : ℂ) : (v.im = 0 → flowCylinder c.start c.length v =
      scaleFibre (Real.exp (c.length / Real.pi * v.re)) c.start) ∧
        (v.im = Real.pi → flowCylinder c.start c.length v =
          scaleFibre (Real.exp (c.length / Real.pi * v.re)) c.finish) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [flowCylinder, scaleFibre, h]
    · simp [flowCylinder, scaleFibre, h, finish, reebFlow, Real.pi_ne_zero]
  cases b
  · exact ⟨fun hw => ⟨_, Real.exp_pos _, (h w).1 hw⟩, fun hw => ⟨_, Real.exp_pos _, (h w).2 hw⟩⟩
  · exact ⟨fun hw => ⟨_, Real.exp_pos _, (h _).2 (by simp [hw])⟩,
      fun hw => ⟨_, Real.exp_pos _, (h _).1 (by simp [hw])⟩⟩

/-- The vector of the symplectisation solves the equation of a cylinder. -/
theorem endTerm_radial (hJ : IsCylindrical J) (c : LinkChord K p) (b : Bool) {θ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) :
    (linkTarget K p J).endTerm (c.cylinder b) θ (c.radial J) = 0 := by
  set T := linkTarget K p J
  have hT : T.IsComplex := isComplex_linkTarget hJ
  have hU := c.isCylinderMap b
  set w : ℂ := θ * Complex.I
  set A := fderiv ℝ (c.cylinder b) w
  have h0 := hU.2.1 w
  have hr (w : ℂ) : T.frame (c.cylinder b w) (c.radial J) = (0, (c.cylinder b w).2) :=
    (hT.isInvertible (hU.2.1 w)).inverse_apply_eq.1 (c.inverse_radial hJ b w) |>.symm
  have h1 (v : ℂ) : fderiv ℝ T.frame (c.cylinder b w) (A v) (c.radial J) = (0, (A v).2) := by
    have hd := (hU.1.differentiable (by simp) w).hasFDerivAt
    have h := ((((hT.contDiffAt_frame h0).differentiableAt (by simp)).hasFDerivAt.comp w
      hd).clm_apply (hasFDerivAt_const (c.radial J) w)).unique
        (((hasFDerivAt_const (0 : Space) w).prodMk hd.snd).congr_of_eventuallyEq
          (Eventually.of_forall hr))
    simpa using DFunLike.congr_fun h v
  have h2 := fderiv_radial ((hT.contDiffAt_acs h0).differentiableAt (by simp))
    (eventually_of_mem (Ioi_mem_nhds one_pos) fun a ha => hJ.apply_scale _ a h0 ha) (A Complex.I)
  rw [hT.endTerm_eq hU hθ]
  refine (congrArg (T.frame (c.cylinder b w)).inverse ?_).trans (map_zero _)
  change fderiv ℝ T.frame (c.cylinder b w) (A 1) (c.radial J) +
    T.acs (c.cylinder b w) (fderiv ℝ T.frame (c.cylinder b w) (A Complex.I) (c.radial J)) +
      fderiv ℝ T.acs (c.cylinder b w) (T.frame (c.cylinder b w) (c.radial J)) (A Complex.I) = 0
  have h3 := congrArg Prod.snd (c.fderiv_cylinder hJ b w)
  rw [h1, h1, hr, add_assoc, add_comm (T.acs _ _), h2]
  exact Prod.ext (add_zero 0) h3

/-- **The linear problem of a chord.**  Outside a disc it is that of the cylinder `c.cylinder b`.
It keeps its index when it is changed in a compact part. -/
theorem exists_model (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) (b : Bool) :
    ∃ (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec),
      ContDiff ℝ ∞ F ∧ (∀ s, LinearIndependent ℂ fun i => F s (Pi.single i 1)) ∧
      ContDiffOn ℝ ∞ B upperHalf ∧
      (∀ s ≥ 2, F s = linkCondition K p J (bif b then c.finish else c.start)) ∧
      (∀ s ≤ -2, F s = linkCondition K p J (bif b then c.start else c.finish)) ∧
      (∀ z ∈ upperHalf, 2 < ‖z‖ → B z = ((starRingEnd ℂ) z)⁻¹ •
        linearPotential J (c.cylinder b) endStrip (z.arg * Complex.I)) ∧
      ∀ (B' : ℂ → Vec →L[ℝ] Vec) (R : ℝ), ContDiffOn ℝ ∞ B' upperHalf →
        (∀ z ∈ upperHalf, R ≤ ‖z‖ → B' z = B z) →
        (⟨0, Fin.elim0, F, B', c.radial J, 0, Fin.elim0⟩ : DiscProblem).HasIndex
          (bif b then 2 - c.degree else c.degree + 2) := by
  obtain ⟨V⟩ := nonempty_linkField h.notMem
  set T := linkTarget K p J
  set T' := V.target J
  have hT : T.IsComplex := isComplex_linkTarget hJ
  have hi : T.IsInvariant := isInvariant_linkTarget hJ
  have hT' : T'.IsComplex := V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed
  have hi' : T'.IsInvariant := V.isInvariant_target hJ
  -- the cylinder, cut off near the origin, and the change from one complex frame to the other
  set U := c.cylinder b
  have hU := c.isCylinderMap b
  have hUT := c.fderiv_cylinder hJ b
  set u : ℂ → Phase := fun z => U (cutLog z)
  have hu : ContDiffOn ℝ ∞ u upperHalf := hU.1.comp_contDiffOn contDiffOn_cutLog
  have h0 (z : ℂ) : (u z).2 ≠ 0 := hU.2.1 _
  obtain ⟨Φ, hΦ, hΦ'⟩ := FramedTarget.exists_gauge hT hT' rfl (x := (Fin.elim0 : Fin 0 → ℝ))
    (puncturedHalf_elim0 ▸ hu) fun z _ => h0 z
  rw [puncturedHalf_elim0] at hΦ hΦ'
  have hR (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hlog {z : ℂ} (hz : z ∈ upperHalf) (h2 : 2 < ‖z‖) : Complex.log z ∈ endStrip ∧
      Real.log 2 < (Complex.log z).re ∧ Complex.exp (Complex.log z) = z := by
    refine ⟨?_, ?_, Complex.exp_log (norm_ne_zero_iff.1 (by linarith))⟩
    · rw [endStrip, mem_ofPred_eq, Complex.log_im]
      exact ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩
    · rw [Complex.log_re]
      exact Real.log_lt_log two_pos h2
  have hΦx {z : ℂ} (hz : z ∈ upperHalf) {x : Phase} (hx : x.2 ≠ 0) {a : ℝ} (ha : 0 < a)
      (hzx : u z = scaleFibre a x) (ζ : Vec) : T.frame x (Φ z ζ) = T'.frame x ζ := by
    have h1 := (hΦ' z hz).2.1 ζ
    rw [hzx, (hi a x ha hx).2, (hi' a x ha hx).2] at h1
    exact Prod.ext (congrArg Prod.fst h1).symm
      (smul_right_injective _ ha.ne' (congrArg Prod.snd h1).symm)
  have hΦs (z : ℂ) (hz : z ∈ upperHalf) (h3 : 3 ≤ ‖z‖) (t : ℝ) (ht : t ≥ 1) : Φ (t * z) = Φ z := by
    obtain ⟨h1, h2, h4⟩ := hlog hz (by linarith)
    set w := Complex.log z
    have h5 : Complex.exp (w + (Real.log t : ℝ)) = t * z := by
      rw [Complex.exp_add, h4, ← Complex.ofReal_exp, Real.exp_log (by linarith), mul_comm]
    have h6 : w + (Real.log t : ℝ) ∈ endStrip := by simpa [endStrip] using h1
    have h7 := cutLog_exp h6 (by
      simpa using h2.le.trans (le_add_of_nonneg_right (Real.log_nonneg ht)))
    rw [h5] at h7
    ext1 ζ
    refine (hT.bijective _ (h0 z)).1 ?_
    have h8 : u (t * z) = scaleFibre (Real.exp (_ * Real.log t)) (u z) :=
      ((congrArg U h7).trans (hU.2.2 w (Real.log t))).trans (by
        rw [← cutLog_exp h1 h2.le, h4])
    rw [hΦx (h5 ▸ mapsTo_exp_upperHalf h6) (h0 z) (Real.exp_pos _) h8,
      hΦx hz (h0 z) one_pos (Prod.ext rfl (one_smul ℝ _).symm)]
  -- the ends of the chord
  have hcone {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) :
      x ∈ conormalCone K ∪ fibreCone p ∧ x.2 ≠ 0 := by
    have h1 : ‖x.2‖ = 1 := by
      rcases hx with ⟨s, -, h, -⟩ | h
      exacts [h, h.2]
    have h2 : x.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
    exact ⟨hx.imp (fun ⟨s, hs, _, ho⟩ => ⟨h2, s, hs, ho⟩) fun h => ⟨h.1, h2⟩, h2⟩
  set x₀ := bif b then c.finish else c.start
  set x₁ := bif b then c.start else c.finish
  have hx₀ := hcone (x := x₀) (by cases b; exacts [c.start_mem, c.finish_mem])
  have hx₁ := hcone (x := x₁) (by cases b; exacts [c.finish_mem, c.start_mem])
  obtain ⟨A₀, hA₀, hL₀⟩ := V.exists_linkFrame_eq hx₀.1
  obtain ⟨A₁, hA₁, hL₁⟩ := V.exists_linkFrame_eq hx₁.1
  obtain ⟨γ, hγ, hγb, hγ₀, hγ₁⟩ := exists_path_of_det_neg hA₀ hA₁
  -- the boundary condition
  let ι : (Fin 3 → ℝ) →L[ℝ] Vec := .pi fun i => Complex.ofRealCLM.comp (.proj i)
  let F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec := fun s => ((Φ s).restrictScalars ℝ).comp (ι.comp (γ s))
  have hFx {s : ℝ} {x : Phase} (hx : x.2 ≠ 0) {a : ℝ} (ha : 0 < a) (hsx : u s = scaleFibre a x)
      {A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} (hA : γ s = A) (hL : linkFrame K p x = (V.frame x).comp A) :
      F s = linkCondition K p J x := by
    ext1 v
    refine ((hT.isInvertible hx).inverse_apply_eq.2 ?_).symm
    change linkFrame K p x v = T.frame x (Φ s (ι (γ s v)))
    rw [hΦx (hR s) hx ha hsx, hL, hA]
    exact (complexify_ofReal (J := J) (N := V.frame) (x := x) (A v)).symm
  have hF₀ (s : ℝ) (hs : s ≥ 2) : F s = linkCondition K p J x₀ := by
    obtain ⟨a, ha, h1⟩ := (c.exists_cylinder_eq b (cutLog s)).1 (cutLog_im_pos hs)
    exact hFx hx₀.2 ha h1 (hγ₀ s (by linarith)) hL₀
  have hF₁ (s : ℝ) (hs : s ≤ -2) : F s = linkCondition K p J x₁ := by
    obtain ⟨a, ha, h1⟩ := (c.exists_cylinder_eq b (cutLog s)).2 (cutLog_im_neg hs)
    exact hFx hx₁.2 ha h1 (hγ₁ s (by linarith)) hL₁
  have hFs : ContDiff ℝ ∞ F := ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp
    (hΦ.comp_contDiff Complex.ofRealCLM.contDiff hR)).clm_comp (contDiff_const.clm_comp hγ)
  have hFi (s : ℝ) : LinearIndependent ℂ fun i => F s (Pi.single i 1) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 : ∑ i, g i • ι (γ s (Pi.single i 1)) = 0 :=
      (hΦ' s (hR s)).1.1 (by
        rw [map_zero, map_sum]
        exact (Finset.sum_congr rfl fun i _ => map_smul (Φ s) (g i) _).trans hg)
    have h2 (r : Fin 3 → ℝ) (hr : ∀ j, ∑ i, r i * γ s (Pi.single i 1) j = 0) : r = 0 := by
      refine (hγb s).1 (funext fun j => ?_)
      rw [map_zero, pi_eq_sum_univ' r, map_sum]
      simpa [Finset.sum_apply] using hr j
    have h3 := h2 (fun i => (g i).re) fun j => by
      simpa [ι] using congrArg Complex.re (congrFun h1 j)
    have h4 := h2 (fun i => (g i).im) fun j => by
      simpa [ι] using congrArg Complex.im (congrFun h1 j)
    exact Complex.ext (congrFun h3 i) (congrFun h4 i)
  -- the term of order zero
  have hstat (z : ℂ) (hz : z ∈ upperHalf) (h2 : 2 < ‖z‖) (S : FramedTarget) (hS : S.IsComplex)
      (hSi : S.IsInvariant) (hSJ : S.acs = J) :
      (starRingEnd ℂ) z • S.potential u z = S.endTerm U z.arg := by
    obtain ⟨h3, h4, h5⟩ := hlog hz h2
    have h1 := hS.conj_exp_smul_potential hSi hU (hSJ ▸ hUT) h3 (u := u) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h4)] with w hw hw'
      exact congrArg U (cutLog_exp hw (le_of_lt hw')))
    rwa [h5, Complex.log_im] at h1
  have hB : ContDiffOn ℝ ∞ (T.potential u) upperHalf :=
    puncturedHalf_elim0 ▸ hT.contDiffOn_potential (x := (Fin.elim0 : Fin 0 → ℝ))
      (puncturedHalf_elim0 ▸ hu) fun z _ => h0 z
  refine ⟨F, T.potential u, hFs, hFi, hB, hF₀, hF₁, fun z hz h2 => ?_, fun B' R hB' hBR =>
    ⟨DiscProblem.hasRadial_of_const (fun hr => ?_) hB' (fun s => ?_) (R := max 3 R)
        fun z hz h3 => ?_,
      fun j => j.elim0, Φ, fun _ => T'.endTerm U,
      fun _ => bif b then 2 - c.degree else c.degree + 2,
      DiscProblem.isGaugedBy_of_static (R := max 3 R) (by positivity) hB' hΦ
        (fun z hz => (hΦ' z hz).1) (fun s => Subset.antisymm ?_ ?_)
        (FramedTarget.contDiffOn_endTerm hT' hU)
        (fun z hz h3 => hΦs z hz ((le_max_left _ _).trans h3)) fun z hz h3 => ?_,
      fun _ => V.exists_endIndex hJ h c b, by simp⟩⟩
  · refine (eq_inv_smul_iff₀ ?_).2 (hstat z hz h2 T hT hi rfl)
    rw [ne_eq, map_eq_zero]
    exact norm_ne_zero_iff.1 (by linarith)
  · have h1 := (hT.isInvertible (hcone c.start_mem).2).inverse_apply_eq.1 hr
    exact (hcone c.start_mem).2 (congrArg Prod.snd (h1.trans (map_zero _)))
  · have h1 : T.frame (u s) (c.radial J) = (0, (u s).2) :=
      ((hT.isInvertible (h0 s)).inverse_apply_eq.1 (c.inverse_radial hJ b (cutLog s))).symm
    obtain ⟨v, hv⟩ := (hγb s).2 (‖(u s).2‖⁻¹ • fun i => (u s).2 i)
    refine ⟨v, (hT.bijective _ (h0 s)).1 ?_⟩
    have h2 : T.frame (u s) (F s v) = V.frame (u s) (γ s v) :=
      ((hΦ' s (hR s)).2.1 _).symm.trans (complexify_ofReal (J := J) (N := V.frame) (γ s v))
    rw [h2, hv, map_smul, V.frame_covector (h0 s), h1, smul_smul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 s)), one_smul]
  · have h2 : 2 < ‖z‖ := by linarith [le_max_left 3 R]
    have h5 := DFunLike.congr_fun (hstat z hz h2 T hT hi rfl) (c.radial J)
    rw [c.endTerm_radial hJ b ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩] at h5
    rw [hBR z hz ((le_max_right _ _).trans h3)]
    refine (smul_eq_zero.1 (show (starRingEnd ℂ) z • T.potential u z _ = 0 from h5)).resolve_left ?_
    rw [map_eq_zero]
    exact norm_ne_zero_iff.1 (by linarith)
  · rintro _ ⟨v, rfl⟩
    exact ⟨ι (γ s v), fun i => Complex.ofReal_im _, rfl⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨v, hv⟩ := (hγb s).2 fun i => (ζ i).re
    refine ⟨v, congrArg (Φ s) (funext fun i => ?_)⟩
    change ((γ s v i : ℝ) : ℂ) = ζ i
    rw [hv]
    exact Complex.ext rfl (hζ i).symm
  · have h1 : gaugePotential Φ B' z = T'.potential u z := by
      rw [(hΦ' _ hz).2.2, gaugePotential, gaugePotential, hBR z hz ((le_max_right _ _).trans h3)]
    rw [h1, hstat _ hz (by linarith [le_max_left 3 R]) T' hT' hi' rfl]

end LinkChord

end KnotContact

end
