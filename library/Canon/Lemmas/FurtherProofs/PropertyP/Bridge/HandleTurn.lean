/-
The neck around a handle, in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ClosedUp
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HandleWrap

/-!
# The turn around a handle

Let the hole of a cylinder be an annulus with a handle, at the time zero.  A further annulus closes
it to a surface of genus two.  The small circles around the closed surface surround the hole where
it is part of the surface.  We turn the other part of the surface around the hole, by another angle
for each point of the circles, so that all of them surround the hole.

## Main definitions

* `FurtherProofs.PropertyP.turnedHole`, `FurtherProofs.PropertyP.turnedHeight`: the angle around
  the hole and the distance from it, for the whole neck.
* `FurtherProofs.PropertyP.IsHandleTurn`: the map which moves the surface.

## Main results

* `FurtherProofs.PropertyP.IsHandle.exists_isHandleTurn`
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The time and the height of a point, and the logarithm of its radius. -/
def capCoord (p : ℝ × ℂ × ℝ) : ℂ × ℝ := (⟨p.1, p.2.2⟩, Real.log ‖p.2.1‖)

/-- The point with given coordinates and with the angle of `ζ`. -/
def ofCapCoord (ζ : ℂ) (q : ℂ × ℝ) : ℝ × ℂ × ℝ :=
  (q.1.re, Real.exp (q.2 - Real.log ‖ζ‖) * ζ, q.1.im)

theorem capCoord_ofCapCoord {ζ : ℂ} (h : ζ ≠ 0) (q : ℂ × ℝ) : capCoord (ofCapCoord ζ q) = q := by
  refine Prod.ext rfl ?_
  show Real.log ‖(Real.exp (q.2 - Real.log ‖ζ‖) : ℂ) * ζ‖ = q.2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 h), Real.log_exp, sub_add_cancel]

theorem ofCapCoord_capCoord (p : ℝ × ℂ × ℝ) : ofCapCoord p.2.1 (capCoord p) = p := by
  simp [ofCapCoord, capCoord]

theorem ofCapCoord_ne_zero {ζ : ℂ} (h : ζ ≠ 0) (q : ℂ × ℝ) : (ofCapCoord ζ q).2.1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h

theorem ofCapCoord_ofCapCoord {ζ : ℂ} (h : ζ ≠ 0) (q q' : ℂ × ℝ) :
    ofCapCoord (ofCapCoord ζ q).2.1 q' = ofCapCoord ζ q' := by
  have h1 : Real.log ‖(ofCapCoord ζ q).2.1‖ = q.2 := congrArg Prod.snd (capCoord_ofCapCoord h q)
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show (Real.exp (q'.2 - Real.log ‖(ofCapCoord ζ q).2.1‖) : ℂ) *
    (Real.exp (q.2 - Real.log ‖ζ‖) * ζ) = Real.exp (q'.2 - Real.log ‖ζ‖) * ζ
  rw [h1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_sub_cancel]

/-- The derivative of a curve with one angle. -/
theorem hasDerivAt_ofCapCoord (ζ : ℂ) {q : ℝ → ℂ × ℝ} {q' : ℂ × ℝ} {s : ℝ} (h : HasDerivAt q q' s) :
    HasDerivAt (fun s => ofCapCoord ζ (q s))
      (q'.1.re, q'.2 * (ofCapCoord ζ (q s)).2.1, q'.1.im) s := by
  have h1 : HasDerivAt (fun s => (q s).1) q'.1 s := h.fst
  have h2 : HasDerivAt (fun s => (q s).2) q'.2 s := h.snd
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1).prodMk
    (HasDerivAt.prodMk ?_ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1))
  refine (((h2.sub_const (Real.log ‖ζ‖)).exp.ofReal_comp).mul_const ζ).congr_deriv ?_
  rw [ofCapCoord]
  push_cast
  ring

theorem contDiffAt_capCoord {p : ℝ × ℂ × ℝ} (h : p.2.1 ≠ 0) : ContDiffAt ℝ ∞ capCoord p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => Real.log ‖p.2.1‖) p :=
    ((contDiffAt_norm ℝ h).log (norm_ne_zero_iff.2 h)).comp p
      (contDiff_fst.comp contDiff_snd).contDiffAt
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => (⟨p.1, p.2.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact h2.contDiffAt.prodMk h1

theorem contDiffAt_ofCapCoord {a : ℂ × ℂ × ℝ} (h : a.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : ℂ × ℂ × ℝ => ofCapCoord a.1 a.2) a := by
  have h1 : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ × ℝ => Real.log ‖a.1‖) a :=
    ((contDiffAt_norm ℝ h).log (norm_ne_zero_iff.2 h)).comp a contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ × ℝ => a.2.2) a := by fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ × ℝ => a.2.1) a := by fun_prop
  exact (Complex.reCLM.contDiff.contDiffAt.comp a h3).prodMk
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp a (h2.sub h1).exp).mul contDiffAt_fst).prodMk
      (Complex.imCLM.contDiff.contDiffAt.comp a h3))

/-- The function `σ + i Φ`, moved to `σ + i t` away from the time zero. -/
def turnedHole (Φ : ℂ × ℝ → ℝ) (p : ℝ × ℂ × ℝ) : ℂ :=
  ⟨p.1, p.2.2 + Real.smoothTransition (2 - 16 * p.1 ^ 2) * (Φ p.2 - p.2.2)⟩

/-- A function which is the distance from the hole near the hole, and zero on a closed surface. -/
def turnedHeight (Φ : ℂ × ℝ → ℝ) (p : ℝ × ℂ × ℝ) : ℝ :=
  capHeight (‖(capCoord p).1‖, (capCoord p).2) + (‖turnedHole Φ p‖ - ‖(capCoord p).1‖)

/-- The coordinate of the plane around the closed surface. -/
def closedPoint (Φ : ℂ × ℝ → ℝ) (p : ℝ × ℂ × ℝ) : ℂ := ⟨p.1, closedUp Φ p.2⟩

theorem closedPoint_eq_capPoint {Φ : ℂ × ℝ → ℝ} {p : ℝ × ℂ × ℝ} (h : Φ p.2 = p.2.2) :
    closedPoint Φ p = capPoint (capCoord p) := by
  rw [closedPoint, closedUp, h, sub_self, add_zero]
  rfl

theorem turnedHole_eq_zero_iff {Φ : ℂ × ℝ → ℝ} {p : ℝ × ℂ × ℝ} :
    turnedHole Φ p = 0 ↔ p.1 = 0 ∧ Φ p.2 = 0 := by
  rw [turnedHole, Complex.ext_iff]
  refine and_congr_right fun h => ?_
  have h1 : p.1 = 0 := h
  rw [h1, Real.smoothTransition.one_of_one_le (by norm_num), one_mul, add_sub_cancel]
  rfl

theorem turnedHole_eq {Φ : ℂ × ℝ → ℝ} {p : ℝ × ℂ × ℝ} (h : Φ p.2 = p.2.2 ∨ 3 / 8 ≤ |p.1|) :
    turnedHole Φ p = (capCoord p).1 := by
  rw [turnedHole, capCoord]
  rcases h with h | h
  · rw [h, sub_self, mul_zero, add_zero]
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
    nlinarith [sq_abs p.1]

/-- Near the surface the two functions are the same. -/
theorem turnedHole_eq_closedPoint {Φ : ℂ × ℝ → ℝ} {p : ℝ × ℂ × ℝ} (h : |p.1| ≤ 1 / 8)
    (h1 : p.2.2 ≤ 1) (h2 : |(capCoord p).2| ≤ 2) : turnedHole Φ p = closedPoint Φ p := by
  rw [turnedHole, closedPoint, closedUp, Real.smoothTransition.one_of_one_le, one_mul,
    capHeight_eq h1 h2]
  nlinarith [sq_abs p.1, abs_nonneg p.1]

theorem turnedHeight_eq {Φ : ℂ × ℝ → ℝ} {p : ℝ × ℂ × ℝ} (h : ‖(capCoord p).1‖ ≤ 1)
    (h2 : |(capCoord p).2| ≤ 2) : turnedHeight Φ p = ‖turnedHole Φ p‖ := by
  rw [turnedHeight, capHeight_eq h h2]
  ring

/-- The region where the time, the height and the logarithm of the radius are less than four. -/
def handleRegion : Set (ℝ × ℂ × ℝ) := {p | |p.1| < 4 ∧ p.2 ∈ handleBox}

/-- The frame of the model in polar coordinates. -/
def polarFrame (i : Fin 4) (p : ℝ × ℂ × ℝ) : ℝ × ℂ × ℝ :=
  (![(0, p.2.1 * Complex.I, 0), (1, 0, 0), (0, 0, 1), (0, p.2.1, 0)] : Fin 4 → ℝ × ℂ × ℝ) i

theorem contDiff_polarFrame (i : Fin 4) : ContDiff ℝ ∞ (polarFrame i) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  fin_cases i
  · exact contDiff_const.prodMk ((h.mul contDiff_const).prodMk contDiff_const)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.prodMk (h.prodMk contDiff_const)

theorem linearIndependent_polarFrame {p : ℝ × ℂ × ℝ} (h : p.2.1 ≠ 0) :
    LinearIndependent ℝ fun i => polarFrame i p := by
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  simp only [polarFrame, Fin.sum_univ_four] at ha
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg (fun v : ℝ × ℂ × ℝ => v.2.2) ha
  have h3 := congrArg (fun v : ℝ × ℂ × ℝ => v.2.1) ha
  simp at h1 h2 h3
  have h4 : (⟨a 3, a 0⟩ : ℂ) = 0 := by
    refine (mul_eq_zero.1 (Eq.trans ?_ h3)).resolve_right h
    rw [Complex.mk_eq_add_mul_I]
    ring
  have h5 := congrArg Complex.re h4
  have h6 := congrArg Complex.im h4
  intro i
  fin_cases i
  exacts [h6, h1, h2, h5]

/-- The neighbourhood of the closed surface. -/
def closedTube (Φ : ℂ × ℝ → ℝ) (ε : ℝ) : Set (ℝ × ℂ × ℝ) :=
  {p | p.2.1 ≠ 0 ∧ closedPoint Φ p ≠ 0 ∧ ‖closedPoint Φ p‖ < ε}

theorem IsHandle.isOpen_closedTube {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) (ε : ℝ) :
    IsOpen (closedTube Φ ε) := by
  have h1 : IsOpen {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have h2 : ContinuousOn (closedPoint Φ) {p | p.2.1 ≠ 0} :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_fst.prodMk (hΦ.contDiffOn_closedUp.continuousOn.comp continuousOn_snd
        fun p hp => hp))
  exact h2.isOpen_inter_preimage h1 (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const))

/-- **The turn around a handle**: with the map `X` all small circles around the closed surface
surround the hole.  It is joined to the identity by the path of points `c` and, in polar
coordinates, by the path of matrices `M`. -/
structure IsHandleTurn (Φ : ℂ × ℝ → ℝ) (ε : ℝ) (X : ℝ × ℂ × ℝ → ℝ × ℂ × ℝ)
    (c : ℝ × ℝ × ℂ × ℝ → ℝ × ℂ × ℝ) (M : ℝ × ℝ × ℂ × ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  pos : 0 < ε
  contDiffOn : ContDiffOn ℝ ∞ X (closedTube Φ ε)
  injOn : InjOn X (closedTube Φ ε)
  exists_eq {p : ℝ × ℂ × ℝ} : p.2.1 ≠ 0 → turnedHeight Φ p ∈ Ioo 0 ε → ∃ q ∈ closedTube Φ ε, X q = p
  turnedHeight_apply {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε →
    turnedHeight Φ (X p) = ‖closedPoint Φ p‖
  turnedHole_apply {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε →
    ∃ r : ℝ, 0 < r ∧ turnedHole Φ (X p) = r * closedPoint Φ p
  angle_apply {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → ∃ r : ℝ, 0 < r ∧ (X p).2.1 = r * p.2.1
  contDiffOn_path : ContDiffOn ℝ ∞ c (univ ×ˢ closedTube Φ ε)
  path_mem (t : ℝ) {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → c (t, p) ∈ handleRegion
  path_zero {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → c (0, p) = p
  path_one {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → c (1, p) = X p
  contDiffOn_matrix (i j : Fin 4) : ContDiffOn ℝ ∞ (fun a => M a i j) (univ ×ˢ closedTube Φ ε)
  det_ne_zero (t : ℝ) {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → (M (t, p)).det ≠ 0
  matrix_zero {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → M (0, p) = 1
  fderiv_apply {p : ℝ × ℂ × ℝ} : p ∈ closedTube Φ ε → ∀ i,
    fderiv ℝ X p (polarFrame i p) = ∑ j, M (1, p) i j • polarFrame j (X p)

theorem abs_lt_of_mem_closedTube {Φ : ℂ × ℝ → ℝ} {ε : ℝ} {p : ℝ × ℂ × ℝ} (h : p ∈ closedTube Φ ε) :
    |p.1| < ε ∧ |closedUp Φ p.2| < ε :=
  ⟨(Complex.abs_re_le_norm (closedPoint Φ p)).trans_lt h.2.2,
    (Complex.abs_im_le_norm (closedPoint Φ p)).trans_lt h.2.2⟩

theorem IsHandle.lt_of_apply_ne {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) {p : ℝ × ℂ × ℝ} (h0 : p.2.1 ≠ 0)
    (h : Φ p.2 ≠ p.2.2) : |(capCoord p).2| < 1 ∧ |p.2.2| < 1 / 2 := by
  by_contra! h1
  refine h (hΦ.apply_eq h0 ?_)
  by_contra! h2
  exact (h1 h2.1).not_gt h2.2

/-- The function `turnedHeight` is positive in a compact part of the region only. -/
theorem IsHandle.norm_lt_of_turnedHeight_pos {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) {p : ℝ × ℂ × ℝ}
    (h0 : p.2.1 ≠ 0) (h : 0 < turnedHeight Φ p) :
    ‖(capCoord p).1‖ < 3 ∧ |(capCoord p).2| < 7 / 2 := by
  by_cases h1 : Φ p.2 = p.2.2 ∨ 3 / 8 ≤ |p.1|
  · rw [turnedHeight, turnedHole_eq h1, sub_self, add_zero] at h
    exact (lt_of_le_capHeight (a := (‖(capCoord p).1‖, (capCoord p).2)) (by linarith)).2
  · push Not at h1
    obtain ⟨h2, h3⟩ := hΦ.lt_of_apply_ne h0 h1.1
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, by linarith⟩
    show |p.1| + |p.2.2| < 3
    linarith

theorem mem_handleRegion {p : ℝ × ℂ × ℝ} (h0 : p.2.1 ≠ 0) : p ∈ handleRegion ↔
    |(capCoord p).1.re| < 4 ∧ |(capCoord p).1.im| < 4 ∧ |(capCoord p).2| < 4 :=
  ⟨fun h => ⟨h.1, h.2.2.2, h.2.2.1⟩, fun h => ⟨h.1, h0, h.2.2, h.2.1⟩⟩

theorem isOpen_handleRegion : IsOpen handleRegion := by
  have h1 : IsOpen {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have h2 : ContinuousOn capCoord {p | p.2.1 ≠ 0} := fun p hp =>
    (contDiffAt_capCoord hp).continuousAt.continuousWithinAt
  have h3 : IsOpen {q : ℂ × ℝ | |q.1.re| < 4 ∧ |q.1.im| < 4 ∧ |q.2| < 4} :=
    (isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))
  convert h2.isOpen_inter_preimage h1 h3 using 1
  ext p
  exact ⟨fun hp => ⟨hp.2.1, (mem_handleRegion hp.2.1).1 hp⟩,
    fun hp => (mem_handleRegion hp.1).2 hp.2⟩

theorem IsHandle.mem_of_turnedHeight_pos {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) {p : ℝ × ℂ × ℝ}
    (h0 : p.2.1 ≠ 0) (h : 0 < turnedHeight Φ p) : p ∈ handleRegion := by
  obtain ⟨h1, h2⟩ := hΦ.norm_lt_of_turnedHeight_pos h0 h
  exact (mem_handleRegion h0).2 ⟨(Complex.abs_re_le_norm _).trans_lt (by linarith),
    (Complex.abs_im_le_norm _).trans_lt (by linarith), by linarith⟩

theorem IsHandle.closedTube_subset {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) {ε : ℝ} (hε : ε ≤ 1 / 8) :
    closedTube Φ ε ⊆ handleRegion := fun p hp => by
  obtain ⟨h1, h2⟩ := abs_lt_of_mem_closedTube hp
  obtain ⟨h3, h4⟩ := hΦ.lt_of_le_closedUp hp.1 (by linarith [(abs_lt.1 h2).1])
  exact ⟨by linarith, hp.1, by linarith, by linarith⟩

theorem IsHandle.contDiffOn_turnedHole {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) :
    ContDiffOn ℝ ∞ (turnedHole Φ) {p | p.2.1 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => Φ p.2) {p | p.2.1 ≠ 0} :=
    hΦ.contDiffOn.comp contDiffOn_snd fun p hp => hp
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => Real.smoothTransition (2 - 16 * p.1 ^ 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.2) {p | p.2.1 ≠ 0} := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (contDiffOn_fst.prodMk (h3.add (h2.contDiffOn.mul (h1.sub h3))))

theorem turnedHole_ne_zero {Φ : ℂ × ℝ → ℝ} {p : ℝ × ℂ × ℝ} (h : 0 < turnedHeight Φ p) :
    turnedHole Φ p ≠ 0 := fun h0 => by
  have h1 := capHeight_le (‖(capCoord p).1‖, (capCoord p).2)
  rw [turnedHeight, h0, norm_zero] at h
  linarith

namespace IsHandle

variable {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ)

include hΦ

theorem continuousOn_turnedHeight : ContinuousOn (turnedHeight Φ) {p | p.2.1 ≠ 0} := by
  have h1 : ContinuousOn capCoord {p | p.2.1 ≠ 0} := fun p hp =>
    (contDiffAt_capCoord hp).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun p => ‖(capCoord p).1‖) {p | p.2.1 ≠ 0} :=
    (continuous_norm.comp continuous_fst).comp_continuousOn h1
  exact (contDiff_capHeight.continuous.comp_continuousOn (h2.prodMk
    (continuous_snd.comp_continuousOn h1))).add (hΦ.contDiffOn_turnedHole.continuousOn.norm.sub h2)

/-- The part behind the neck is compact. -/
theorem isCompact_le_turnedHeight {ε : ℝ} (hε : 0 < ε) :
    IsCompact {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0 ∧ ε ≤ turnedHeight Φ p} := by
  let D : Set (ℝ × ℂ × ℝ) := Icc (-3) 3 ×ˢ
    ({ζ | Real.exp (-(7 / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (7 / 2)} ×ˢ Icc (-3) 3)
  have hD : IsCompact D := by
    refine isCompact_Icc.prod (IsCompact.prod ?_ isCompact_Icc)
    refine (isCompact_closedBall (0 : ℂ) (Real.exp (7 / 2))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    simpa using hz.2
  have hD0 : D ⊆ {p | p.2.1 ≠ 0} := fun p hp h0 => by
    have h1 := (Real.exp_pos _).trans_le hp.2.1.1
    rw [h0, norm_zero] at h1
    exact h1.false
  have hc := (hΦ.continuousOn_turnedHeight.mono hD0).preimage_isClosed_of_isClosed hD.isClosed
    (isClosed_Ici (a := ε))
  convert hD.of_isClosed_subset hc inter_subset_left using 1
  ext p
  refine ⟨fun hp => ⟨?_, hp.2⟩, fun hp => ⟨hD0 hp.1, hp.2⟩⟩
  obtain ⟨h1, h2⟩ := hΦ.norm_lt_of_turnedHeight_pos hp.1 (hε.trans_le hp.2)
  have h3 := norm_pos_iff.2 hp.1
  refine ⟨abs_le.1 ((Complex.abs_re_le_norm _).trans h1.le), ⟨?_, ?_⟩,
    abs_le.1 ((Complex.abs_im_le_norm _).trans h1.le)⟩
  · exact (Real.le_log_iff_exp_le h3).1 (abs_le.1 h2.le).1
  · exact (Real.log_le_iff_le_exp h3).1 (abs_le.1 h2.le).2

end IsHandle

/-- The sum of the identity of a line and a linear map. -/
def consMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 fun _ => 0) fun i => Fin.cons 0 fun j => A i j)

theorem consMatrix_one : consMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det_consMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : (consMatrix A).det = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [consMatrix]
  rfl

/-- **The turn around a handle exists.** -/
theorem IsHandle.exists_isHandleTurn {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) :
    ∃ ε X c M, ε ≤ 1 / 8 ∧ IsHandleTurn Φ ε X c M := by
  obtain ⟨ε, χ, χ', M, hε, hε1, hχ, -, hl, hr, hχ1, hχh, hχi, hM, hM0, hM1, hMi, hMd⟩ := exists_wrap
  set N : Set (ℂ × ℝ) := {q | capPoint q ≠ 0 ∧ ‖capPoint q‖ < ε}
  set U := closedTube Φ ε
  have hN {p} (hp : p ∈ U) (h : Φ p.2 = p.2.2) : capCoord p ∈ N := by
    have h1 := closedPoint_eq_capPoint h
    exact ⟨h1 ▸ hp.2.1, h1 ▸ hp.2.2⟩
  -- the map is the identity where its values are near the hole
  have hid {q} (hq : q ∈ N) (h1 : ‖(χ q).1‖ ≤ 1) (h2 : |(χ q).2| < 2) :
      χ q = q ∧ q.1.im < 1 ∧ |q.2| < 2 := by
    have h3 := hχh q hq
    rw [capHeight_eq h1 h2.le] at h3
    have h4 : (χ q).1.im < 1 := by
      have := (Complex.im_le_norm (χ q).1).trans_eq h3
      have := hq.2
      linarith
    have h5 : capPoint (χ q) = (χ q).1 := by
      rw [capPoint, capHeight_eq h4.le h2.le]
    have h6 : χ q ∈ N := by
      refine ⟨?_, ?_⟩
      · rw [h5, ← norm_ne_zero_iff]
        exact h3.trans_ne (norm_ne_zero_iff.2 hq.1)
      · rw [h5]
        exact h3.trans_lt hq.2
    have h7 := hχi _ h6 h4 h2
    have h8 := hl _ h6
    rw [h7, hl q hq] at h8
    rw [← h8] at h4 h2
    exact ⟨h8.symm, h4, h2⟩
  set X : ℝ × ℂ × ℝ → ℝ × ℂ × ℝ := fun p =>
    if |(capCoord p).2| < 2 ∧ p.2.2 < 1 then p else ofCapCoord p.2.1 (χ (capCoord p))
  have hX0 {p} (h : |(capCoord p).2| < 2 ∧ p.2.2 < 1) : X p = p := if_pos h
  have hX1 {p} (hp : p ∈ U) (h : Φ p.2 = p.2.2) :
      X p = ofCapCoord p.2.1 (χ (capCoord p)) := by
    by_cases h1 : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [hX0 h1, hχi _ (hN hp h) h1.2 h1.1, ofCapCoord_capCoord]
    · exact if_neg h1
  -- the part near the hole
  have hlow {p} (hp : p ∈ U) (h : |(capCoord p).2| < 2 ∧ p.2.2 < 1) : ‖(capCoord p).1‖ ≤ 1 ∧
      turnedHole Φ p = closedPoint Φ p ∧ turnedHeight Φ p = ‖closedPoint Φ p‖ := by
    obtain ⟨h1, h2⟩ := abs_lt_of_mem_closedTube hp
    have h3 : |p.2.2| < 1 / 2 := by
      by_contra! h3
      rw [closedUp, hΦ.apply_eq hp.1 (.inr h3), sub_self, add_zero,
        capHeight_eq h.2.le h.1.le] at h2
      have : |p.2.2| < ε := h2
      linarith
    have h4 : ‖(capCoord p).1‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      show |p.1| + |p.2.2| ≤ 1
      linarith)
    have h5 := turnedHole_eq_closedPoint (Φ := Φ) (h1.le.trans hε1) h.2.le h.1.le
    exact ⟨h4, h5, h5 ▸ turnedHeight_eq h4 h.1.le⟩
  -- the other part
  have hhigh {p} (hp : p ∈ U) (h : ¬ (|(capCoord p).2| < 2 ∧ p.2.2 < 1)) : Φ p.2 = p.2.2 := by
    by_contra! h1
    obtain ⟨h2, h3⟩ := hΦ.lt_of_apply_ne hp.1 h1
    exact h ⟨h2.trans one_lt_two, by linarith [(abs_lt.1 h3).2]⟩
  have hcoord {p} (hp : p ∈ U) (h : ¬ (|(capCoord p).2| < 2 ∧ p.2.2 < 1)) :
      capCoord (X p) = χ (capCoord p) := by
    rw [hX1 hp (hhigh hp h), capCoord_ofCapCoord hp.1]
  have hhole {p} (hp : p ∈ U) (h : ¬ (|(capCoord p).2| < 2 ∧ p.2.2 < 1)) :
      turnedHole Φ (X p) = (χ (capCoord p)).1 := by
    rw [← hcoord hp h]
    refine turnedHole_eq ?_
    by_contra! h1
    have h2 : (X p).2.1 ≠ 0 := by
      rw [hX1 hp (hhigh hp h)]
      exact ofCapCoord_ne_zero hp.1 _
    obtain ⟨h3, h4⟩ := hΦ.lt_of_apply_ne h2 h1.1
    rw [hcoord hp h] at h3
    have h5 := hid (hN hp (hhigh hp h)) ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      (h3.trans one_lt_two)
    · exact h ⟨h5.2.2, h5.2.1⟩
    · rw [← hcoord hp h]
      show |(X p).1| + |(X p).2.2| ≤ 1
      linarith [h1.2]
  have hne {p} (hp : p ∈ U) : (X p).2.1 ≠ 0 := by
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [hX0 h]
      exact hp.1
    · rw [hX1 hp (hhigh hp h)]
      exact ofCapCoord_ne_zero hp.1 _
  have hheight {p} (hp : p ∈ U) : turnedHeight Φ (X p) = ‖closedPoint Φ p‖ := by
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [hX0 h]
      exact (hlow hp h).2.2
    · have h1 := hN hp (hhigh hp h)
      rw [turnedHeight, hhole hp h, hcoord hp h, sub_self, add_zero, hχh _ h1,
        closedPoint_eq_capPoint (hhigh hp h)]
  have hUo : IsOpen U := hΦ.isOpen_closedTube ε
  have hNo : IsOpen N := by
    have h1 : Continuous capPoint := Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_fst).prodMk (contDiff_capHeight.continuous.comp
        ((Complex.continuous_im.comp continuous_fst).prodMk continuous_snd)))
    exact (isOpen_ne.preimage h1).inter (isOpen_lt h1.norm continuous_const)
  have hcc {p : ℝ × ℂ × ℝ} (h : p.2.1 ≠ 0) : ContinuousAt capCoord p :=
    (contDiffAt_capCoord h).continuousAt
  -- both descriptions of the map hold on open sets
  have hnear {p} (hp : p ∈ U) (h : |(capCoord p).2| < 2 ∧ p.2.2 < 1) : X =ᶠ[𝓝 p] id := by
    filter_upwards [(hcc hp.1).snd.norm.eventually_lt_const h.1,
      (continuous_snd.comp continuous_snd).continuousAt.eventually_lt_const h.2] with q h1 h2
    exact hX0 ⟨h1, h2⟩
  have hfar {p} (hp : p ∈ U) (h : ¬ (|(capCoord p).2| < 2 ∧ p.2.2 < 1)) : ∀ᶠ q in 𝓝 p, q ∈ U ∧
      Φ q.2 = q.2.2 := by
    have h1 : 1 < |(capCoord p).2| ∨ 1 / 2 < p.2.2 := by
      by_contra! h1
      exact h ⟨h1.1.trans_lt one_lt_two, by linarith⟩
    rcases h1 with h1 | h1
    · filter_upwards [hUo.mem_nhds hp, (hcc hp.1).snd.norm.eventually_const_lt h1] with q hq h2
      exact ⟨hq, hΦ.apply_eq hq.1 (.inl h2.le)⟩
    · filter_upwards [hUo.mem_nhds hp, (continuous_snd.comp
        continuous_snd).continuousAt.eventually_const_lt h1] with q hq h2
      exact ⟨hq, hΦ.apply_eq hq.1 (.inr (h2.le.trans (le_abs_self _)))⟩
  have hXs : ContDiffOn ℝ ∞ X U := fun p hp => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · exact contDiffAt_id.congr_of_eventuallyEq (hnear hp h)
    · have h1 : ContDiffAt ℝ ∞ (fun p => ofCapCoord p.2.1 (χ (capCoord p))) p :=
        ContDiffAt.comp (f := fun p : ℝ × ℂ × ℝ => (p.2.1, χ (capCoord p))) p
          (contDiffAt_ofCapCoord (a := (p.2.1, χ (capCoord p))) hp.1)
          ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
            (((hχ _ (hN hp (hhigh hp h))).contDiffAt (hNo.mem_nhds (hN hp (hhigh hp h)))).comp p
              (contDiffAt_capCoord hp.1)))
      exact h1.congr_of_eventuallyEq ((hfar hp h).mono fun q hq => hX1 hq.1 hq.2)
  let s : ℝ → ℝ := Real.smoothTransition
  let c : ℝ × ℝ × ℂ × ℝ → ℝ × ℂ × ℝ := fun a => ofCapCoord a.2.2.1
    ((1 - s a.1) • capCoord a.2 + s a.1 • capCoord (X a.2))
  let L : ℝ × ℝ × ℂ × ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun a =>
    if |(capCoord a.2).2| < 2 ∧ a.2.2.2 < 1 then 1 else consMatrix (M (a.1, capCoord a.2))
  have hL (τ) {p} (hp : p ∈ U) (h : Φ p.2 = p.2.2) :
      L (τ, p) = consMatrix (M (τ, capCoord p)) := by
    by_cases h1 : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [hMi τ _ (hN hp h) h1.2 h1.1, consMatrix_one]
      exact if_pos h1
    · exact if_neg h1
  refine ⟨ε, X, c, L, hε1, hε, hXs, ?_, ?_, hheight, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injective
    intro p hp q hq h
    have key : ∀ {p q}, p ∈ U → q ∈ U → X p = X q → |(capCoord p).2| < 2 ∧ p.2.2 < 1 →
        |(capCoord q).2| < 2 ∧ q.2.2 < 1 := fun {p q} hp hq h h1 => by
      by_contra h2
      rw [hX0 h1] at h
      have h3 := hcoord hq h2
      rw [← h] at h3
      obtain ⟨-, h4, h5⟩ := hid (hN hq (hhigh hq h2)) (h3 ▸ (hlow hp h1).1) (h3 ▸ h1.1)
      exact h2 ⟨h5, h4⟩
    by_cases h1 : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · have h2 := key hp hq h h1
      rwa [hX0 h1, hX0 h2] at h
    · have h2 : ¬ (|(capCoord q).2| < 2 ∧ q.2.2 < 1) := fun h2 => h1 (key hq hp h.symm h2)
      have h3 : capCoord p = capCoord q := by
        rw [← hl _ (hN hp (hhigh hp h1)), ← hl _ (hN hq (hhigh hq h2)), ← hcoord hp h1,
          ← hcoord hq h2, h]
      have h4 : ∀ {p}, p ∈ U → ¬ (|(capCoord p).2| < 2 ∧ p.2.2 < 1) →
          ofCapCoord (X p).2.1 (capCoord p) = p := fun {p} hp h => by
        rw [hX1 hp (hhigh hp h), ofCapCoord_ofCapCoord hp.1, ofCapCoord_capCoord]
      rw [← h4 hp h1, ← h4 hq h2, h, h3]
  · -- surjective
    intro p hp h
    by_cases h1 : Φ p.2 = p.2.2 ∨ 3 / 8 ≤ |p.1|
    · rw [turnedHeight, turnedHole_eq h1, sub_self, add_zero] at h
      obtain ⟨h2, h3⟩ := hr (capCoord p) h
      set q := χ' (capCoord p)
      have h4 : capCoord (ofCapCoord p.2.1 q) = q := capCoord_ofCapCoord hp q
      have h5 : Φ (ofCapCoord p.2.1 q).2 = (ofCapCoord p.2.1 q).2.2 := by
        by_contra h5
        obtain ⟨h6, h7⟩ := hΦ.lt_of_apply_ne (ofCapCoord_ne_zero hp q) h5
        rw [h4] at h6
        have h8 := hχi q h2 ((le_abs_self _).trans_lt (h7.trans (by norm_num)))
          (h6.trans one_lt_two)
        have h9 : ofCapCoord p.2.1 q = p := by rw [← h8, h3, ofCapCoord_capCoord]
        rw [h9] at h5
        have h10 := h1.resolve_left h5
        have h11 : |q.1.re| < ε := (Complex.abs_re_le_norm (capPoint q)).trans_lt h2.2
        rw [← h8, h3] at h11
        have : |p.1| < ε := h11
        linarith
      have h6 : ofCapCoord p.2.1 q ∈ U := by
        have h7 := closedPoint_eq_capPoint h5
        rw [h4] at h7
        exact ⟨ofCapCoord_ne_zero hp q, h7 ▸ h2.1, h7 ▸ h2.2⟩
      refine ⟨_, h6, ?_⟩
      rw [hX1 h6 h5, h4, h3, ofCapCoord_ofCapCoord hp, ofCapCoord_capCoord]
    · push Not at h1
      obtain ⟨h2, h3⟩ := hΦ.lt_of_apply_ne hp h1.1
      have h4 : ‖(capCoord p).1‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
        show |p.1| + |p.2.2| ≤ 1
        linarith)
      have h5 : |(capCoord p).2| < 2 ∧ p.2.2 < 1 :=
        ⟨h2.trans one_lt_two, by linarith [(abs_lt.1 h3).2]⟩
      rw [turnedHeight_eq h4 h5.1.le] at h
      have h6 : |p.1| ≤ 1 / 8 := ((Complex.abs_re_le_norm (turnedHole Φ p)).trans h.2.le).trans hε1
      rw [turnedHole_eq_closedPoint h6 h5.2.le h5.1.le] at h
      exact ⟨p, ⟨hp, norm_pos_iff.1 h.1, h.2⟩, hX0 h5⟩
  · -- the hole
    intro p hp
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · exact ⟨1, one_pos, by rw [hX0 h, (hlow hp h).2.1, Complex.ofReal_one, one_mul]⟩
    · obtain ⟨r, h1, h2⟩ := hχ1 _ (hN hp (hhigh hp h))
      exact ⟨r, h1, by rw [hhole hp h, h2, closedPoint_eq_capPoint (hhigh hp h)]⟩
  · -- the angle
    intro p hp
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · exact ⟨1, one_pos, by rw [hX0 h, Complex.ofReal_one, one_mul]⟩
    · exact ⟨_, Real.exp_pos _, by rw [hX1 hp (hhigh hp h)]; rfl⟩
  · -- the path of points
    rintro ⟨τ, p⟩ ⟨-, hp⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℂ × ℝ => capCoord a.2) (τ, p) :=
      (contDiffAt_capCoord hp.1).comp (τ, p) contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℂ × ℝ => capCoord (X a.2)) (τ, p) :=
      ContDiffAt.comp (f := fun a : ℝ × ℝ × ℂ × ℝ => X a.2) (τ, p) (contDiffAt_capCoord (hne hp))
        (((hXs p hp).contDiffAt (hUo.mem_nhds hp)).comp (τ, p) contDiffAt_snd)
    have h3 : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℂ × ℝ => s a.1) (τ, p) :=
      Real.smoothTransition.contDiff.contDiffAt.comp (τ, p) contDiffAt_fst
    exact ContDiffAt.comp (g := fun a : ℂ × ℂ × ℝ => ofCapCoord a.1 a.2)
      (f := fun a : ℝ × ℝ × ℂ × ℝ => (a.2.2.1,
        (1 - s a.1) • capCoord a.2 + s a.1 • capCoord (X a.2))) (τ, p)
      (contDiffAt_ofCapCoord hp.1)
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.prodMk
        (((contDiffAt_const.sub h3).smul h1).add (h3.smul h2)))
  · -- it is in the region
    intro τ p hp
    have h1 : 0 < turnedHeight Φ (X p) := (hheight hp).symm ▸ norm_pos_iff.2 hp.2.1
    have h2 := (mem_handleRegion (hne hp)).1 (hΦ.mem_of_turnedHeight_pos (hne hp) h1)
    have h3 := (mem_handleRegion hp.1).1 (hΦ.closedTube_subset hε1 hp)
    have h4 {a b : ℝ} (ha : |a| < 4) (hb : |b| < 4) : |(1 - s τ) * a + s τ * b| < 4 :=
      mem_ball_zero_iff.1 (convex_ball (0 : ℝ) 4 (mem_ball_zero_iff.2 ha) (mem_ball_zero_iff.2 hb)
        (sub_nonneg.2 (Real.smoothTransition.le_one τ)) (Real.smoothTransition.nonneg τ)
        (sub_add_cancel _ _))
    refine (mem_handleRegion (ofCapCoord_ne_zero hp.1 _)).2 ?_
    rw [capCoord_ofCapCoord hp.1]
    simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact ⟨h4 h3.1 h2.1, h4 h3.2.1 h2.2.1, h4 h3.2.2 h2.2.2⟩
  · intro p hp
    show ofCapCoord p.2.1 ((1 - s 0) • capCoord p + s 0 • capCoord (X p)) = p
    rw [show s 0 = 0 from Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero,
      ofCapCoord_capCoord]
  · intro p hp
    show ofCapCoord p.2.1 ((1 - s 1) • capCoord p + s 1 • capCoord (X p)) = X p
    rw [show s 1 = 1 from Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [hX0 h, ofCapCoord_capCoord]
    · rw [hcoord hp h, hX1 hp (hhigh hp h)]
  · -- the matrices
    rintro i j ⟨τ, p⟩ ⟨-, hp⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · refine (contDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually ((hcc hp.1).snd.norm.eventually_lt_const h.1),
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_lt_const
          h.2] with a h1 h2
      exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (if_pos ⟨h1, h2⟩)
    · have h1 : ∀ i j, ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℂ × ℝ => M (a.1, capCoord a.2) i j)
          (τ, p) := fun i j => by
        have h2 := hN hp (hhigh hp h)
        exact ContDiffAt.comp (f := fun a : ℝ × ℝ × ℂ × ℝ => (a.1, capCoord a.2)) (τ, p)
          (((hM i j) (τ, capCoord p) ⟨trivial, h2⟩).contDiffAt
            ((isOpen_univ.prod hNo).mem_nhds ⟨trivial, h2⟩))
          (contDiffAt_fst.prodMk ((contDiffAt_capCoord hp.1).comp (τ, p) contDiffAt_snd))
      refine ContDiffAt.congr_of_eventuallyEq
        (f := fun a : ℝ × ℝ × ℂ × ℝ => consMatrix (M (a.1, capCoord a.2)) i j) ?_ ?_
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Fin.cases contDiffAt_const (fun j => contDiffAt_const) j
        · exact Fin.cases contDiffAt_const (fun j => h1 i j) j
      · filter_upwards [continuousAt_snd.eventually (hfar hp h)] with a ha
        rw [← hL a.1 ha.1 ha.2]
  · intro τ p hp
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [show L (τ, p) = 1 from if_pos h, Matrix.det_one]
      exact one_ne_zero
    · rw [hL τ hp (hhigh hp h), det_consMatrix]
      exact hM0 τ _ (hN hp (hhigh hp h))
  · intro p hp
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · exact if_pos h
    · rw [hL 0 hp (hhigh hp h), hM1 _ (hN hp (hhigh hp h)), consMatrix_one]
  · -- the derivative
    intro p hp i
    by_cases h : |(capCoord p).2| < 2 ∧ p.2.2 < 1
    · rw [(hnear hp h).fderiv_eq, fderiv_id, show L (1, p) = 1 from if_pos h, hX0 h]
      simp [Matrix.one_apply]
    · have h1 := hN hp (hhigh hp h)
      have h2 : HasFDerivAt X (fderiv ℝ X p) p :=
        (((hXs p hp).contDiffAt (hUo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      rw [hL 1 hp (hhigh hp h)]
      -- the map along a curve
      have key : ∀ {γ δ : ℝ → ℝ × ℂ × ℝ} {v w : ℝ × ℂ × ℝ}, γ 0 = p → HasDerivAt γ v 0 →
          (∀ s, δ s = ofCapCoord (γ s).2.1 (χ (capCoord (γ s)))) → HasDerivAt δ w 0 →
          fderiv ℝ X p v = w := fun {γ δ v w} h3 h4 h5 h6 => by
        rw [← h3] at h2
        have h7 := h2.comp_hasDerivAt 0 h4
        rw [h3] at h7
        refine h7.unique (h6.congr_of_eventuallyEq ?_)
        have h8 := hfar hp h
        rw [← h3] at h8
        filter_upwards [h4.continuousAt.eventually h8] with s hs
        rw [Function.comp_apply, hX1 hs.1 hs.2, h5]
      refine Fin.cases ?_ (fun i => ?_) i
      · -- the angle turns
        have h3 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) Complex.I 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp
        have h4 : ∀ (a b : ℝ) (z : ℂ), HasDerivAt (fun s : ℝ =>
            ((a, Complex.exp (s * Complex.I) * z, b) : ℝ × ℂ × ℝ)) (0, z * Complex.I, 0) 0 :=
          fun a b z => (hasDerivAt_const 0 a).prodMk
            (((h3.mul_const z).congr_deriv (mul_comm _ _)).prodMk (hasDerivAt_const 0 b))
        refine (key (γ := fun s => (p.1, Complex.exp (s * Complex.I) * p.2.1, p.2.2))
          (δ := fun s => ((X p).1, Complex.exp (s * Complex.I) * (X p).2.1, (X p).2.2)) (by simp)
          (h4 _ _ _) (fun s => ?_) (h4 _ _ _)).trans ?_
        · have h5 : capCoord (p.1, Complex.exp (s * Complex.I) * p.2.1, p.2.2) = capCoord p := by
            simp [capCoord, Complex.norm_exp_ofReal_mul_I]
          rw [h5, hX1 hp (hhigh hp h)]
          simp only [ofCapCoord, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          rw [mul_left_comm]
        · rw [Fin.sum_univ_succ]
          simp [consMatrix, polarFrame]
      · -- the other directions
        set e : Fin 3 → ℂ × ℝ := ![(1, 0), (Complex.I, 0), (0, 1)]
        have h3 : HasDerivAt (fun s : ℝ => capCoord p + s • e i) (e i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add (capCoord p)
        have h4 : HasDerivAt (fun s : ℝ => χ (capCoord p + s • e i))
            (∑ j, M (1, capCoord p) i j • e j) 0 := by
          have h5 : HasFDerivAt χ (fderiv ℝ χ (capCoord p)) (capCoord p + (0 : ℝ) • e i) := by
            rw [zero_smul, add_zero]
            exact (((hχ _ h1).contDiffAt (hNo.mem_nhds h1)).differentiableAt (by simp)).hasFDerivAt
          rw [← hMd _ h1 i]
          exact h5.comp_hasDerivAt 0 h3
        refine (key (γ := fun s => ofCapCoord p.2.1 (capCoord p + s • e i))
          (δ := fun s => ofCapCoord p.2.1 (χ (capCoord p + s • e i)))
          (by simp [ofCapCoord_capCoord]) ((hasDerivAt_ofCapCoord _ h3).congr_deriv ?_)
          (fun s => ?_) (hasDerivAt_ofCapCoord _ h4)).trans ?_
        · rw [zero_smul, add_zero, ofCapCoord_capCoord]
          fin_cases i <;> simp [polarFrame, e]
        · rw [ofCapCoord_ofCapCoord hp.1, capCoord_ofCapCoord hp.1]
        · have h5 : ∀ a : Fin 3 → ℝ, ∑ j, (Fin.cons 0 a : Fin 4 → ℝ) j • polarFrame j (X p) =
              (a 0, a 2 * (X p).2.1, a 1) := fun a => by
            rw [Fin.sum_univ_succ]
            simp [polarFrame, Fin.sum_univ_three]
          rw [zero_smul, add_zero, ← hX1 hp (hhigh hp h)]
          refine Eq.trans ?_ (h5 (M (1, capCoord p) i)).symm
          simp [e, Fin.sum_univ_three]

end FurtherProofs.PropertyP
