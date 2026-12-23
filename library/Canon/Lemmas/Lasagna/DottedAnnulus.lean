/-
An annulus born along the great circle, with a dot ball on it.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.PlanarPants
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A dotted annulus of the great circle

The annulus born along the great circle with its untwisted tube is parametrised over the round
annulus `1/6 ≤ |z| ≤ 1` of the plane, the parameter of the arc being affine in `|z|`.  The dot
ball is the round hole at `-3/8`, thickened along the framing and along the radius.

## Main results

* `Lasagna.DottedAnnulus.exists_isDottedAnnulus`: this diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Module Filter

noncomputable section

namespace Lasagna.DottedAnnulus

/-- The space of the diagrams. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Radius, direction along the component and disc coordinate. -/
abbrev Coord : Type := ℝ × ℂ × ℂ

/-- The vector of `ℝ⁴` with the two complex coordinates. -/
def pairVec (u w : ℂ) : R4 := !₂[u.re, u.im, w.re, w.im]

theorem contDiff_pairVec : ContDiff ℝ ∞ fun p : ℂ × ℂ => pairVec p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The point of `ℝ⁴` with the given coordinates. -/
def point (q : Coord) : R4 := (q.1 * (√(1 + ‖q.2.2‖ ^ 2))⁻¹) • pairVec q.2.1 q.2.2

theorem contDiff_point : ContDiff ℝ ∞ point := by
  have h : ContDiff ℝ ∞ fun q : Coord => √(1 + ‖q.2.2‖ ^ 2) :=
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))).sqrt
      fun q => (show (0 : ℝ) < 1 + ‖q.2.2‖ ^ 2 by positivity).ne'
  exact (contDiff_fst.mul (h.inv fun q => by positivity)).smul
    (contDiff_pairVec.comp contDiff_snd)

/-- The coordinates of a point of `ℝ⁴` off the plane `x₀ = x₁ = 0`. -/
def back (x : R4) : Coord :=
  (‖x‖, (√(x 0 ^ 2 + x 1 ^ 2))⁻¹ • (⟨x 0, x 1⟩ : ℂ), (√(x 0 ^ 2 + x 1 ^ 2))⁻¹ • (⟨x 2, x 3⟩ : ℂ))

theorem point_sq {q : Coord} (hu : ‖q.2.1‖ = 1) :
    point q 0 ^ 2 + point q 1 ^ 2 = (q.1 * (√(1 + ‖q.2.2‖ ^ 2))⁻¹) ^ 2 := by
  have h : q.2.1.re ^ 2 + q.2.1.im ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hu
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h1
    linarith
  simp [point, pairVec]
  linear_combination (q.1 * (√(1 + ‖q.2.2‖ ^ 2))⁻¹) ^ 2 * h

theorem norm_point {q : Coord} (hu : ‖q.2.1‖ = 1) : ‖point q‖ = |q.1| := by
  have h1 : ‖pairVec q.2.1 q.2.2‖ ^ 2 = 1 + ‖q.2.2‖ ^ 2 := by
    rw [← one_pow 2, ← hu, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp [pairVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    ring
  have h2 : ‖pairVec q.2.1 q.2.2‖ = √(1 + ‖q.2.2‖ ^ 2) := by
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  rw [point, norm_smul, h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (√(1 + ‖q.2.2‖ ^ 2))⁻¹), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

theorem back_point {q : Coord} (hρ : 0 < q.1) (hu : ‖q.2.1‖ = 1) : back (point q) = q := by
  have hc : 0 < q.1 * (√(1 + ‖q.2.2‖ ^ 2))⁻¹ := by positivity
  have hd := hc.ne'
  rw [back, point_sq hu, Real.sqrt_sq hc.le, norm_point hu, abs_of_pos hρ]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    apply Complex.ext <;> simp [point, pairVec] <;> field_simp

theorem differentiableAt_back {x : R4} (h : 0 < x 0 ^ 2 + x 1 ^ 2) :
    DifferentiableAt ℝ back x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : R4 => y i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hd : DifferentiableAt ℝ (fun y : R4 => (√(y 0 ^ 2 + y 1 ^ 2))⁻¹) x :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).sqrt h.ne').fun_inv (by positivity)
  have hp : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y : R4 => (⟨y i, y j⟩ : ℂ)) x := fun i j =>
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).differentiableAt.comp x
      ((hc i).prodMk (hc j))
  exact (differentiableAt_id.norm ℝ hx).prodMk ((hd.smul (hp 0 1)).prodMk (hd.smul (hp 2 3)))

/-- The unit complex number of the angle `t`. -/
def dirAt (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

theorem norm_dirAt (t : ℝ) : ‖dirAt t‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_apply]
  simp [dirAt, ← sq]

theorem norm_smul_dirAt {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : ‖c • dirAt t‖ = c := by
  rw [norm_smul, norm_dirAt, Real.norm_of_nonneg hc, mul_one]

theorem hasDerivAt_dirAt (t : ℝ) : HasDerivAt dirAt (⟨-Real.sin t, Real.cos t⟩ : ℂ) t :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
    ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))

theorem point_dirAt (ρ t : ℝ) (w : ℂ) :
    point (ρ, dirAt t, w) = ρ • Knot.SphereTube.tubeFun 0 (t, w) := by
  ext i
  fin_cases i <;>
    simp [point, pairVec, dirAt, Knot.SphereTube.tubeFun, Knot.SphereTube.twist,
      Knot.SphereTube.rho] <;> ring

/-- The cable without copies. -/
abbrev noCopy : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 0, fun _ => 0)

/-- One pair of copies. -/
abbrev onePair : (Fin 1 → ℕ) × (Fin 1 → ℕ) := addPair noCopy 0

/-- The arc of the annulus. -/
def arc (s : ℝ) : ℂ := ⟨Real.cos (Real.pi * s) / 2, Real.sin (Real.pi * s) / 2⟩

theorem bornArc_eq (s : ℝ) : bornArc noCopy 0 s = arc s := by
  rw [bornArc, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [copyRadius, arc, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem bornRadius_bounds {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    bornRadius s ∈ Set.Icc (3 / 4 : ℝ) 1 := by
  have h0 : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
  have h1 := Real.sin_le_one (Real.pi * s)
  constructor <;> (unfold bornRadius; linarith)

theorem bornRadius_pos (s : ℝ) : 0 < bornRadius s := by
  unfold bornRadius
  linarith [Real.sin_le_one (Real.pi * s)]

theorem hasDerivAt_bornRadius (s : ℝ) :
    HasDerivAt bornRadius (-(Real.cos (Real.pi * s) * Real.pi / 4)) s := by
  have h := (Real.hasDerivAt_sin (Real.pi * s)).comp s ((hasDerivAt_id s).const_mul Real.pi)
  exact ((h.div_const 4).const_sub 1).congr_deriv (by ring)

theorem hasDerivAt_arc (s : ℝ) : HasDerivAt arc
    (⟨-(Real.sin (Real.pi * s) * Real.pi / 2), Real.cos (Real.pi * s) * Real.pi / 2⟩ : ℂ) s := by
  have h0 := (Real.hasDerivAt_cos (Real.pi * s)).comp s ((hasDerivAt_id s).const_mul Real.pi)
  have h1 := (Real.hasDerivAt_sin (Real.pi * s)).comp s ((hasDerivAt_id s).const_mul Real.pi)
  refine ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s
    ((h0.div_const 2).prodMk (h1.div_const 2))).congr_deriv ?_
  apply Complex.ext <;> simp
  all_goals ring

theorem contDiff_arc : ContDiff ℝ ∞ arc := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.pi * s := contDiff_const.mul contDiff_id
  exact (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp
    (((Real.contDiff_cos.comp h).div_const 2).prodMk ((Real.contDiff_sin.comp h).div_const 2))

theorem arc_injOn : Set.InjOn arc (Set.Icc 0 1) := fun s hs s' hs' h => by
  have h0 := congrArg Complex.re h
  simp [arc] at h0
  have h1 := Real.injOn_cos
    ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
    ⟨mul_nonneg Real.pi_pos.le hs'.1, mul_le_of_le_one_right Real.pi_pos.le hs'.2⟩ h0
  exact mul_left_cancel₀ Real.pi_ne_zero h1

/-- The parameter of the arc at a point of the plane. -/
def time (z : ℂ) : ℝ := 6 / 5 * (1 - ‖z‖)

/-- The direction of a point of the plane. -/
def direction (z : ℂ) : ℂ := ‖z‖⁻¹ • z

theorem norm_direction {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

theorem eq_smul_direction {z : ℂ} (hz : z ≠ 0) : z = (1 - 5 / 6 * time z) • direction z := by
  rw [direction, time, smul_smul,
    show (1 - 5 / 6 * (6 / 5 * (1 - ‖z‖))) * ‖z‖⁻¹ = 1 by
      field_simp [norm_ne_zero_iff.2 hz]; ring, one_smul]

theorem contDiffAt_time {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ time z :=
  contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hz))

theorem contDiffAt_direction {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ direction z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- The coordinates of the annulus over the plane. -/
def core (z : ℂ) : Coord := (bornRadius (time z), direction z, arc (time z))

theorem contDiffAt_core {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ core z := by
  have h : ContDiff ℝ ∞ bornRadius := contDiff_const.sub
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 4)
  exact (h.contDiffAt.comp z (contDiffAt_time hz)).prodMk ((contDiffAt_direction hz).prodMk
    (contDiff_arc.contDiffAt.comp z (contDiffAt_time hz)))

theorem fderiv_core {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ core z v =
      (fderiv ℝ time z v * -(Real.cos (Real.pi * time z) * Real.pi / 4),
        fderiv ℝ direction z v, fderiv ℝ time z v •
          (⟨-(Real.sin (Real.pi * time z) * Real.pi / 2),
            Real.cos (Real.pi * time z) * Real.pi / 2⟩ : ℂ)) := by
  have ht := ((contDiffAt_time hz).differentiableAt (by simp)).hasFDerivAt
  have hd := ((contDiffAt_direction hz).differentiableAt (by simp)).hasFDerivAt
  have h := ((hasDerivAt_bornRadius _).hasFDerivAt.comp z ht).prodMk
    (hd.prodMk ((hasDerivAt_arc _).hasFDerivAt.comp z ht))
  exact congrArg (fun D => D v) h.fderiv

/-- The parametrisation of the annulus. -/
def surfaceMap (z : ℂ) : R4 := point (core z)

theorem contDiffAt_surfaceMap {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ surfaceMap z :=
  contDiff_point.contDiffAt.comp z (contDiffAt_core hz)

theorem differentiableAt_surfaceMap {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℝ surfaceMap z :=
  (contDiffAt_surfaceMap hz).differentiableAt (by simp)

theorem back_surfaceMap {z : ℂ} (hz : z ≠ 0) : back (surfaceMap z) = core z :=
  back_point (bornRadius_pos _) (norm_direction hz)

theorem norm_surfaceMap {z : ℂ} (hz : z ≠ 0) : ‖surfaceMap z‖ = bornRadius (time z) :=
  (norm_point (q := core z) (norm_direction hz)).trans (abs_of_pos (bornRadius_pos _))

theorem differentiableAt_back_point {q : Coord} (hρ : 0 < q.1) (hu : ‖q.2.1‖ = 1) :
    DifferentiableAt ℝ back (point q) := by
  refine differentiableAt_back ?_
  rw [point_sq hu]
  positivity

theorem back_fderiv_surfaceMap {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ back (surfaceMap z) (fderiv ℝ surfaceMap z v) = fderiv ℝ core z v := by
  have h := (differentiableAt_back_point (q := core z) (bornRadius_pos _)
    (norm_direction hz)).hasFDerivAt.comp z (differentiableAt_surfaceMap hz).hasFDerivAt
  have h2 := h.congr_of_eventuallyEq (f₁ := core) (by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (back_surfaceMap hw).symm)
  exact (congrArg (fun D => D v) h2.fderiv).symm

/-- The vector of the framing in the coordinates. -/
def normalCoord : Coord := (0, 0, Complex.I)

/-- The framing vector of the annulus. -/
def normalVec (q : Coord) : R4 := fderiv ℝ point q normalCoord

theorem contDiff_normalVec : ContDiff ℝ ∞ normalVec :=
  (contDiff_point.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_point_line (q : Coord) :
    HasDerivAt (fun τ : ℝ => point (q + τ • normalCoord)) (normalVec q) 0 := by
  have hl : HasDerivAt (fun τ : ℝ => q + τ • normalCoord) normalCoord 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normalCoord).const_add q
  exact (contDiff_point.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by simp)

theorem back_normalVec {q : Coord} (hρ : 0 < q.1) (hu : ‖q.2.1‖ = 1) :
    fderiv ℝ back (point q) (normalVec q) = normalCoord := by
  have h := (differentiableAt_back_point hρ hu).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_point_line q) (by simp)
  have e : back ∘ (fun τ : ℝ => point (q + τ • normalCoord)) = fun τ : ℝ => q + τ • normalCoord :=
    funext fun τ => back_point (by simpa [normalCoord] using hρ) (by simpa [normalCoord] using hu)
  rw [e] at h
  exact h.unique (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normalCoord).const_add q)

theorem fderiv_surfaceMap_injective {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ surfaceMap z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := back_fderiv_surfaceMap hz v
  rw [hv, map_zero, fderiv_core hz] at h
  have h2 : fderiv ℝ direction z v = 0 := (congrArg (fun q : Coord => q.2.1) h).symm
  have h3 := (congrArg (fun q : Coord => q.2.2) h).symm
  have h1 : fderiv ℝ time z v = 0 := by
    refine (smul_eq_zero.1 h3).resolve_right fun e => ?_
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp [Real.pi_ne_zero] at e0 e1
    have := Real.sin_sq_add_cos_sq (Real.pi * time z)
    rw [e0, e1] at this
    norm_num at this
  have hid := ((((((contDiffAt_time hz).differentiableAt (by simp)).hasFDerivAt).const_mul
    (5 / 6)).const_sub 1).smul
      ((contDiffAt_direction hz).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (f₁ := id) (by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact eq_smul_direction hw)
  have e := congrArg (fun D => D v) hid.fderiv
  simpa [h1, h2] using e

theorem normalVec_ne {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    normalVec (core z) ≠ fderiv ℝ surfaceMap z v := fun h => by
  have h2 := back_normalVec (q := core z) (bornRadius_pos _) (norm_direction hz)
  rw [h] at h2
  have h3 := (back_fderiv_surfaceMap hz v).symm.trans h2
  rw [fderiv_core hz] at h3
  have e0 := congrArg (fun q : Coord => q.1) h3
  have e1 := congrArg (fun q : Coord => q.2.2.im) h3
  simp [normalCoord, Real.pi_ne_zero] at e0 e1
  rcases e0 with e0 | e0 <;> simp [e0] at e1

/-- The round annulus of the plane. -/
def roundAnnulus : Set ℂ := {z | 1 / 6 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem ne_zero_of_mem {z : ℂ} (hz : z ∈ roundAnnulus) : z ≠ 0 := fun e => by
  have h := hz.1
  rw [e, norm_zero] at h
  norm_num at h

theorem time_mem {z : ℂ} (hz : z ∈ roundAnnulus) : time z ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hz
  constructor <;> (unfold time; linarith)

theorem injOn_surfaceMap : Set.InjOn surfaceMap roundAnnulus := fun z hz z' hz' h => by
  have e := congrArg back h
  rw [back_surfaceMap (ne_zero_of_mem hz), back_surfaceMap (ne_zero_of_mem hz')] at e
  have hs := arc_injOn (time_mem hz) (time_mem hz') (congrArg (fun q : Coord => q.2.2) e)
  have hd : direction z = direction z' := congrArg (fun q : Coord => q.2.1) e
  rw [eq_smul_direction (ne_zero_of_mem hz), eq_smul_direction (ne_zero_of_mem hz'), hs, hd]

theorem core_smul_dirAt {s : ℝ} (hs : s ≤ 1) (t : ℝ) :
    core ((1 - 5 / 6 * s) • dirAt t) = (bornRadius s, dirAt t, arc s) := by
  have hc : 0 < 1 - 5 / 6 * s := by linarith
  have ht : time ((1 - 5 / 6 * s) • dirAt t) = s := by
    rw [time, norm_smul_dirAt hc.le]
    ring
  rw [core, ht, direction, norm_smul_dirAt hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem smul_dirAt_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (1 - 5 / 6 * s) • dirAt t ∈ roundAnnulus := by
  obtain ⟨h1, h2⟩ := hs
  rw [roundAnnulus, Set.mem_ofPred_eq, norm_smul_dirAt (by linarith)]
  constructor <;> linarith

theorem eq_smul_dirAt {z : ℂ} (hz : z ≠ 0) :
    z = (1 - 5 / 6 * time z) • dirAt z.arg := by
  have hn := norm_ne_zero_iff.2 hz
  have e : 1 - 5 / 6 * time z = ‖z‖ := by
    unfold time
    ring
  rw [e, dirAt, Complex.cos_arg hz, Complex.sin_arg]
  apply Complex.ext <;> simp <;> field_simp

/-- The tube of the great circle. -/
abbrev T : Knot.Tube Knot.SphereTube.greatCircle := Knot.SphereTube.tube 0

/-- The set of the born annulus. -/
def bornAnnulus : Set R4 :=
  {x | ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
    x = bornRadius s • (T 0 (t, bornArc noCopy 0 s) : R4)}

theorem surfaceMap_smul_dirAt {s : ℝ} (hs : s ≤ 1) (t : ℝ) :
    surfaceMap ((1 - 5 / 6 * s) • dirAt t) = bornRadius s • (T 0 (t, bornArc noCopy 0 s) : R4) := by
  rw [surfaceMap, core_smul_dirAt hs, point_dirAt, bornArc_eq]
  rfl

theorem bornAnnulus_eq : bornAnnulus = surfaceMap '' roundAnnulus := by
  ext x
  constructor
  · rintro ⟨t, s, hs, rfl⟩
    exact ⟨_, smul_dirAt_mem hs t, surfaceMap_smul_dirAt hs.2 t⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.arg, time z, time_mem hz, ?_⟩
    rw [← surfaceMap_smul_dirAt (time_mem hz).2, ← eq_smul_dirAt (ne_zero_of_mem hz)]

theorem tangentMap_comp_val {f : R4 → R4} {γ : ℝ → sphere (0 : R4) 1} {v : R4} {τ : ℝ}
    (hf : DifferentiableAt ℝ f (γ τ)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ τ)
    (hv : HasDerivAt (fun s => (γ s : R4)) v τ) (c : ℝ) :
    tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : R4) 1 => f q)
        ⟨γ τ, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ τ (1 : ℝ)⟩ =
      ⟨f (γ τ), fderiv ℝ f (γ τ) (c • v)⟩ := by
  have : Fact (finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : R4) 1 → R4) (γ τ) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have h2 := (hc.hasMFDerivAt.comp τ hγ.hasMFDerivAt).mfderiv.symm.trans
    hv.hasFDerivAt.hasMFDerivAt.mfderiv
  have e : mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : R4) 1 → R4) (γ τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ τ (1 : ℝ)) = v :=
    (congrArg (fun D => D (1 : ℝ)) h2).trans (one_smul ℝ v)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv (𝓡 3) (𝓡 4) (f ∘ Subtype.val) (γ τ) (c • _) = _
  rw [(hf.hasFDerivAt.hasMFDerivAt.comp (γ τ) hc.hasMFDerivAt).mfderiv]
  refine congrArg (fderiv ℝ f (γ τ)) ?_
  exact (map_smul _ _ _).trans (congrArg (c • ·) e)

theorem radialField_parallelField (ρ t : ℝ) (p : ℂ) :
    radialField ρ (T.parallelField p Complex.I 0 t) =
      ⟨point (ρ, dirAt t, p), normalVec (ρ, dirAt t, p)⟩ := by
  have : Fact (finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let γ : ℝ → sphere (0 : R4) 1 := fun s => T 0 (t, p + s • Complex.I)
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0)
      (t, p + (0 : ℝ) • Complex.I) := ((T.contMDiff 0).mdifferentiable (by simp)) _
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun s : ℝ => (t, p + s • Complex.I)) 0
      ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t (0 : ℝ)).prodMk
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).hasFDerivAt).const_add
        p).hasMFDerivAt
  have hγ := hT.hasMFDerivAt.comp (0 : ℝ) hc
  have hline : HasDerivAt (fun s : ℝ => (t, p + s • Complex.I)) ((0 : ℝ), Complex.I) 0 := by
    refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add p
  have hv : HasDerivAt (fun s => (γ s : R4))
      (fderiv ℝ (Knot.SphereTube.tubeFun 0) (t, p) ((0 : ℝ), Complex.I)) 0 :=
    ((Knot.SphereTube.contDiff_tubeFun 0).differentiable (by simp)
      (t, p)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h1 : tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : R4) 1 => ρ • (q : R4))
      ⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ =
      radialField ρ ⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ :=
    tangentMap_comp_at (f := Subtype.val) (g := fun y : R4 => ρ • y) _
      (differentiableAt_id.const_smul ρ).mdifferentiableAt
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
  have h2 := tangentMap_comp_val (f := fun y : R4 => ρ • y) (γ := γ)
    (differentiableAt_id.const_smul ρ) hγ.mdifferentiableAt hv 1
  have e : (⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) (sphere (0 : R4) 1)) = T.parallelField p Complex.I 0 t := by
    refine Bundle.TotalSpace.ext (by simp [γ]; rfl) (heq_of_eq ?_)
    rw [one_smul]
    refine (congrArg (fun D => D (1 : ℝ)) hγ.mfderiv).trans ?_
    have hx : ((t, p + (0 : ℝ) • Complex.I) : ℝ × ℂ) = (t, p) := by simp
    have key : ∀ x : ℝ × ℂ, x = (t, p) →
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) x ((0 : ℝ), (1 : ℝ) • Complex.I) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, p) ((0 : ℝ), Complex.I) := by
      rintro x rfl
      rw [one_smul]
    exact key _ hx
  rw [← e, ← h1, h2, one_smul]
  have hp : ρ • (γ 0 : R4) = point (ρ, dirAt t, p) := by
    rw [point_dirAt]
    simp [γ]
    rfl
  refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
  have hl : HasDerivAt (fun s : ℝ => point ((ρ, dirAt t, p) + s • normalCoord))
      (ρ • fderiv ℝ (Knot.SphereTube.tubeFun 0) (t, p) ((0 : ℝ), Complex.I)) 0 := by
    refine (hv.const_smul ρ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [normalCoord, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, γ, point_dirAt]
    rfl
  rw [show fderiv ℝ (fun y : R4 => ρ • y) (γ 0) = ρ • ContinuousLinearMap.id ℝ R4 from
    ((hasFDerivAt_id _).const_smul ρ).fderiv]
  exact hl.unique (hasDerivAt_point_line _)

open PlanarPants
open PlanarDomain (region)

theorem mem_roundAnnulus (z : Pants) : (z : ℂ) ∈ roundAnnulus :=
  ⟨(mem_iff.1 z.2).2.1, (mem_iff.1 z.2).1⟩

/-- The surface, as a map of the annulus with a hole. -/
def pantsMap (z : Pants) : R4 := surfaceMap z

theorem contMDiff_pantsMap : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ pantsMap := fun z =>
  (contDiffAt_surfaceMap (ne_zero_of_mem (mem_roundAnnulus z))).contMDiffAt.comp z
    (contMDiff_val z)

theorem mfderiv_pantsMap (z : Pants) (v : TangentSpace (𝓡∂ 2) z) :
    mfderiv (𝓡∂ 2) (𝓡 4) pantsMap z v =
      fderiv ℝ surfaceMap z (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) z v) := by
  have h := HasMFDerivAt.comp z
    (differentiableAt_surfaceMap (ne_zero_of_mem (mem_roundAnnulus z))).hasFDerivAt.hasMFDerivAt
    ((contMDiff_val.mdifferentiable (by simp)) z).hasMFDerivAt
  have e : pantsMap = surfaceMap ∘ (Subtype.val : Pants → ℂ) := rfl
  rw [e, h.mfderiv]
  rfl

/-- The framing along the surface. -/
def pantsField (z : Pants) : TangentBundle (𝓡 4) R4 := ⟨pantsMap z, normalVec (core z)⟩

theorem contMDiff_pantsField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ pantsField := by
  intro z
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_pantsMap z, ?_⟩
  simp only [pantsField]
  exact (((contDiff_normalVec.contDiffAt.comp (z : ℂ)
    (contDiffAt_core (ne_zero_of_mem (mem_roundAnnulus z)))).contMDiffAt.comp z
      (contMDiff_val z))).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)

/-- The surface of the diagram. -/
def pantsSurface : Surface (𝓡 4) R4 where
  carrier := Set.range pantsMap
  boundary := pantsMap '' (𝓡∂ 2).boundary Pants
  frames := {p | ∃ (z : Pants) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) z)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) z)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      (PlanarPants.orientation.toFun z) ∧
    p = (⟨pantsMap z, mfderiv (𝓡∂ 2) (𝓡 4) pantsMap z (b 0)⟩,
      ⟨pantsMap z, mfderiv (𝓡∂ 2) (𝓡 4) pantsMap z (b 1)⟩)}
  normal := Set.range pantsField
  exists_parametrization' := ⟨Pants, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, PlanarPants.orientation, pantsMap, pantsField, contMDiff_pantsMap,
    fun z z' h => Subtype.ext (injOn_surfaceMap (mem_roundAnnulus z) (mem_roundAnnulus z') h),
    fun z u v h => (bijective_mfderiv_val z).1
      (fderiv_surfaceMap_injective (ne_zero_of_mem (mem_roundAnnulus z))
        ((mfderiv_pantsMap z u).symm.trans (h.trans (mfderiv_pantsMap z v)))),
    contMDiff_pantsField, fun _ => rfl,
    fun z v h => normalVec_ne (ne_zero_of_mem (mem_roundAnnulus z)) _
      ((eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2).trans (mfderiv_pantsMap z v)),
    rfl, rfl, rfl, rfl⟩

theorem mem_frames {z : ℂ} (hz : z ∈ region centre holeRadius) {u v : ℂ}
    (hd : 0 < u.re * v.im - u.im * v.re) :
    ((⟨surfaceMap z, fderiv ℝ surfaceMap z u⟩, ⟨surfaceMap z, fderiv ℝ surfaceMap z v⟩) :
      TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ pantsSurface.frames := by
  obtain ⟨b, hb, rfl, rfl⟩ := PlanarPants.exists_basis ⟨z, hz⟩ hd
  refine ⟨⟨z, hz⟩, b, hb, ?_⟩
  rw [mfderiv_pantsMap, mfderiv_pantsMap]
  rfl

/-- The point of the plane below a point of the dot ball. -/
def hole (p : R4) : ℂ := -3 / 8 + (1 / 16 : ℝ) • (⟨p 0, p 1⟩ : ℂ)

/-- The coordinates of a point of the dot ball, its last coordinate scaled by `σ`. -/
def dotCoord (σ : ℝ) (p : R4) : Coord :=
  core (hole p) + (σ / 16 * p 3, 0, p 2 • Complex.I)

/-- The map of the dot ball. -/
def dotMap (σ : ℝ) (p : R4) : R4 := point (dotCoord σ p)

/-- The domain of the dot ball. -/
abbrev dotDomain : Set R4 := Metric.ball 0 (3 / 2)

theorem contDiff_hole : ContDiff ℝ ∞ hole := by
  have h : ContDiff ℝ ∞ fun p : R4 => (⟨p 0, p 1⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  exact contDiff_const.add ((contDiff_const (c := (1 / 16 : ℝ))).smul h)

theorem sq_sum (p : R4) : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

theorem hole_bounds (p : R4) : ‖hole p + 3 / 8‖ ≤ ‖p‖ / 16 ∧ |p 3| ≤ ‖p‖ := by
  have h : ‖(⟨p 0, p 1⟩ : ℂ)‖ ≤ ‖p‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    nlinarith [sq_sum p, sq_nonneg (p 2), sq_nonneg (p 3)]
  refine ⟨?_, ?_⟩
  · rw [hole, neg_div, neg_add_cancel_comm, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_sum p, sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

theorem norm_hole_bounds (p : R4) :
    3 / 8 - ‖p‖ / 16 ≤ ‖hole p‖ ∧ ‖hole p‖ ≤ 3 / 8 + ‖p‖ / 16 := by
  have h := (hole_bounds p).1
  have h8 : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by norm_num
  have h1 := abs_norm_sub_norm_le (hole p) (-(3 / 8 : ℂ))
  rw [sub_neg_eq_add, norm_neg, h8] at h1
  obtain ⟨h2, h3⟩ := abs_le.1 (h1.trans h)
  constructor <;> linarith

theorem hole_mem {p : R4} (hp : p ∈ dotDomain) :
    hole p ∈ roundAnnulus ∧ 0 < time (hole p) ∧ time (hole p) < 1 := by
  rw [dotDomain, mem_ball_zero_iff] at hp
  obtain ⟨h1, h2⟩ := norm_hole_bounds p
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> (unfold time; linarith)

theorem dotCoord_fst_pos {σ : ℝ} (hσ : |σ| = 1) {p : R4} (hp : p ∈ dotDomain) :
    0 < (dotCoord σ p).1 := by
  rw [dotDomain, mem_ball_zero_iff] at hp
  have h : |σ / 16 * p 3| ≤ 3 / 32 := by
    rw [abs_mul, abs_div, hσ]
    have := (hole_bounds p).2
    norm_num
    linarith
  have hb := Real.sin_le_one (Real.pi * time (hole p))
  simp only [dotCoord, core, Prod.fst_add, bornRadius]
  linarith [(abs_le.1 h).1]

theorem norm_dotCoord_snd {σ : ℝ} {p : R4} (hp : p ∈ dotDomain) :
    ‖(dotCoord σ p).2.1‖ = 1 := by
  simpa [dotCoord, core] using norm_direction (ne_zero_of_mem (hole_mem hp).1)

theorem back_dotMap {σ : ℝ} (hσ : |σ| = 1) {p : R4} (hp : p ∈ dotDomain) :
    back (dotMap σ p) = dotCoord σ p :=
  back_point (dotCoord_fst_pos hσ hp) (norm_dotCoord_snd hp)

theorem norm_dotMap {σ : ℝ} (hσ : |σ| = 1) {p : R4} (hp : ‖p‖ ≤ 1) :
    1 / 2 < ‖dotMap σ p‖ ∧ ‖dotMap σ p‖ < 1 := by
  have hd : p ∈ dotDomain := mem_ball_zero_iff.2 (by linarith)
  rw [dotMap, norm_point (norm_dotCoord_snd hd), abs_of_pos (dotCoord_fst_pos hσ hd)]
  obtain ⟨h1, h2⟩ := norm_hole_bounds p
  have hlo : 27 / 40 ≤ time (hole p) := by unfold time; linarith
  have hhi : time (hole p) ≤ 33 / 40 := by unfold time; linarith
  have hs : 1 / 2 ≤ Real.sin (Real.pi * time (hole p)) := by
    rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub (Real.pi * time (hole p))]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_ <;>
      nlinarith [Real.pi_pos]
  have hb := Real.sin_le_one (Real.pi * time (hole p))
  have h3 : |σ / 16 * p 3| ≤ 1 / 16 := by
    rw [abs_mul, abs_div, hσ]
    have := (hole_bounds p).2
    norm_num
    linarith
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  simp only [dotCoord, core, Prod.fst_add, bornRadius]
  constructor <;> linarith

/-- The point of the dot ball with the given coordinates. -/
def dotInv (σ : ℝ) (q : Coord) : R4 :=
  let s := Real.arccos (2 * q.2.2.re) / Real.pi
  let z := (1 - 5 / 6 * s) • q.2.1
  !₂[16 * (z.re + 3 / 8), 16 * z.im, q.2.2.im - Real.sin (Real.pi * s) / 2,
    16 * σ * (q.1 - bornRadius s)]

theorem two_mul_re_dotCoord {σ : ℝ} (p : R4) :
    2 * (dotCoord σ p).2.2.re = Real.cos (Real.pi * time (hole p)) := by
  simp [dotCoord, core, arc]
  ring

theorem dotInv_dotCoord {σ : ℝ} (hσ : |σ| = 1) {p : R4} (hp : p ∈ dotDomain) :
    dotInv σ (dotCoord σ p) = p := by
  obtain ⟨hz, h0, h1⟩ := hole_mem hp
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, mul_one]
  have hs : Real.arccos (2 * (dotCoord σ p).2.2.re) / Real.pi = time (hole p) := by
    rw [two_mul_re_dotCoord, Real.arccos_cos (mul_nonneg Real.pi_pos.le h0.le)
      (mul_le_of_le_one_right Real.pi_pos.le h1.le), mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hd : (1 - 5 / 6 * time (hole p)) • (dotCoord σ p).2.1 = hole p := by
    simpa [dotCoord, core] using (eq_smul_direction (ne_zero_of_mem hz)).symm
  have e : (dotCoord σ p).1 - bornRadius (time (hole p)) = σ / 16 * p 3 := by
    simp [dotCoord, core]
  have e2 : (dotCoord σ p).2.2.im = Real.sin (Real.pi * time (hole p)) / 2 + p 2 := by
    simp [dotCoord, core, arc]
  simp only [dotInv, hs, hd, e, e2]
  ext i
  fin_cases i <;> simp [hole] <;> ring_nf
  rw [sq, hσ2, one_mul]

theorem injOn_dotMap {σ : ℝ} (hσ : |σ| = 1) : Set.InjOn (dotMap σ) dotDomain :=
  fun p hp q hq h => by
    rw [← dotInv_dotCoord hσ hp, ← dotInv_dotCoord hσ hq, ← back_dotMap hσ hp, ← back_dotMap hσ hq,
      h]

theorem contDiffAt_dotMap (σ : ℝ) {p : R4} (hp : p ∈ dotDomain) :
    ContDiffAt ℝ ∞ (dotMap σ) p := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : R4 => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_point.contDiffAt.comp p
    (((contDiffAt_core (ne_zero_of_mem (hole_mem hp).1)).comp p contDiff_hole.contDiffAt).add
      ((contDiff_const.mul (hc 3)).prodMk
        (contDiff_const.prodMk ((hc 2).smul contDiff_const))).contDiffAt)

theorem fderiv_dotMap_injective {σ : ℝ} (hσ : |σ| = 1) {p : R4} (hp : p ∈ dotDomain) :
    Function.Injective (fderiv ℝ (dotMap σ) p) := by
  obtain ⟨-, h0, h1⟩ := hole_mem hp
  have hr := two_mul_re_dotCoord (σ := σ) p
  have hlt : 0 < Real.sin (Real.pi * time (hole p)) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos h0) (mul_lt_of_lt_one_right Real.pi_pos h1)
  have hne : 2 * (dotCoord σ p).2.2.re ≠ -1 ∧ 2 * (dotCoord σ p).2.2.re ≠ 1 := by
    constructor <;> intro e <;> rw [hr] at e <;>
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * time (hole p)), mul_pos hlt hlt]
  have hre : DifferentiableAt ℝ (fun q : Coord => 2 * q.2.2.re) (dotCoord σ p) := by
    exact ((Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)))).differentiableAt).const_mul 2
  have hac : DifferentiableAt ℝ (fun q : Coord => Real.arccos (2 * q.2.2.re) / Real.pi)
      (dotCoord σ p) := by
    have h : DifferentiableAt ℝ Real.arccos (2 * (dotCoord σ p).2.2.re) :=
      Real.differentiableAt_arccos.2 hne
    have h' : DifferentiableAt ℝ (fun q : Coord => Real.arccos (2 * q.2.2.re)) (dotCoord σ p) :=
      DifferentiableAt.comp (f := fun q : Coord => 2 * q.2.2.re) (dotCoord σ p) h hre
    simp only [div_eq_mul_inv]
    exact h'.mul_const _
  have hb : ∀ s : ℝ, DifferentiableAt ℝ bornRadius s := fun s =>
    (hasDerivAt_bornRadius s).differentiableAt
  have hinv : DifferentiableAt ℝ (dotInv σ) (dotCoord σ p) := by
    have hu : DifferentiableAt ℝ (fun q : Coord =>
        (1 - 5 / 6 * (Real.arccos (2 * q.2.2.re) / Real.pi)) • q.2.1) (dotCoord σ p) :=
      ((hac.const_mul _).const_sub 1).smul (differentiableAt_snd.fst)
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((Complex.reCLM.differentiableAt.comp _ hu).add_const _).const_mul _
    · exact (Complex.imCLM.differentiableAt.comp _ hu).const_mul _
    · refine (Complex.imCLM.differentiableAt.comp _ differentiableAt_snd.snd).sub ?_
      simp only [div_eq_mul_inv] at hac ⊢
      exact (hac.const_mul Real.pi).sin.mul_const _
    · exact (differentiableAt_fst.sub ((hb _).comp _ hac)).const_mul _
  have hback : DifferentiableAt ℝ back (dotMap σ p) :=
    differentiableAt_back_point (dotCoord_fst_pos hσ hp) (norm_dotCoord_snd hp)
  have h := ((back_dotMap hσ hp).symm ▸ hinv).hasFDerivAt.comp p
    (hback.hasFDerivAt.comp p ((contDiffAt_dotMap σ hp).differentiableAt (by simp)).hasFDerivAt)
  have h2 := h.congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    simp [back_dotMap hσ hy, dotInv_dotCoord hσ hy])
  intro u v huv
  have eu := congrArg (fun D => D u) h2.fderiv
  have ev := congrArg (fun D => D v) h2.fderiv
  simp only [fderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply] at eu ev
  rw [eu, ev, huv]

/-- The reflection of the last coordinate. -/
def reflect : R4 →L[ℝ] R4 :=
  ContinuousLinearMap.id ℝ R4 - (2 : ℝ) •
    (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))

theorem reflect_apply (p : R4) : reflect p = !₂[p 0, p 1, p 2, -p 3] := by
  ext i
  fin_cases i <;> simp [reflect]
  ring

theorem det_reflect : LinearMap.det (reflect : R4 →ₗ[ℝ] R4) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, LinearMap.toMatrix_apply, reflect]
    norm_num
  · intro i j (hij : i < j)
    fin_cases i <;> fin_cases j <;> simp_all [LinearMap.toMatrix_apply, reflect]

/-- For one of the two signs the dot ball is positively oriented. -/
theorem exists_det_pos : ∃ σ : ℝ, |σ| = 1 ∧ ∀ p ∈ dotDomain,
    0 < LinearMap.det (fderiv ℝ (dotMap σ) p : R4 →ₗ[ℝ] R4) := by
  let d : R4 → ℝ := fun p => LinearMap.det (fderiv ℝ (dotMap 1) p : R4 →ₗ[ℝ] R4)
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hne : ∀ p ∈ dotDomain, d p ≠ 0 := fun p hp => by
    intro e
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero e
    rw [LinearMap.ker_eq_bot.2 (fderiv_dotMap_injective h1 hp)] at hlt
    exact lt_irrefl _ hlt
  have hcd : ContDiffOn ℝ ∞ (dotMap 1) dotDomain := fun p hp =>
    (contDiffAt_dotMap 1 hp).contDiffWithinAt
  have hcont : ContinuousOn d dotDomain :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hcd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have h0 : (0 : R4) ∈ dotDomain := mem_ball_self (by norm_num)
  have hsame : ∀ p ∈ dotDomain, ∀ q ∈ dotDomain, 0 < d p → 0 < d q := fun p hp q hq hpos => by
    by_contra hle
    obtain ⟨x, hx, hx0⟩ := (convex_ball _ _).isPreconnected.intermediate_value hq hp hcont
      ⟨not_lt.1 hle, hpos.le⟩
    exact hne x hx hx0
  rcases lt_or_gt_of_ne (hne 0 h0) with hneg | hpos
  · refine ⟨-1, by simp, fun p hp => ?_⟩
    have hr : reflect p ∈ dotDomain := by
      rw [dotDomain, mem_ball_zero_iff] at hp ⊢
      rwa [show ‖reflect p‖ = ‖p‖ by
        simp [reflect_apply, EuclideanSpace.norm_eq, Fin.sum_univ_four]]
    have e : dotMap (-1) = dotMap 1 ∘ reflect := funext fun y => by
      simp [dotMap, dotCoord, hole, reflect_apply, neg_div]
    have hd := ((contDiffAt_dotMap 1 hr).differentiableAt (by simp)).hasFDerivAt.comp p
      reflect.hasFDerivAt
    rw [← e] at hd
    rw [hd.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_reflect]
    have : d (reflect p) < 0 := (hne _ hr).lt_or_gt.resolve_right fun h =>
      lt_asymm hneg (hsame _ hr 0 h0 h)
    change 0 < d (reflect p) * (-1)
    linarith
  · exact ⟨1, h1, fun p hp => hsame 0 h0 p hp hpos⟩

theorem dotMap_plane (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dotMap σ (FlatDisc.plane x) = surfaceMap (-3 / 8 + (1 / 16 : ℝ) • (⟨x 0, x 1⟩ : ℂ)) := by
  simp [dotMap, dotCoord, surfaceMap, hole, FlatDisc.plane_apply, Prod.mk_zero_zero]

theorem eq_hole {σ : ℝ} (hσ : |σ| = 1) {p : R4} (hp : p ∈ dotDomain) {z : ℂ}
    (hz : z ∈ roundAnnulus) (h : dotMap σ p = surfaceMap z) :
    z = hole p ∧ p 2 = 0 ∧ p 3 = 0 := by
  have e := congrArg back h
  rw [back_dotMap hσ hp, back_surfaceMap (ne_zero_of_mem hz)] at e
  have hp' := (hole_mem hp).1
  have e0 := congrArg (fun q : Coord => q.1) e
  have e1 : direction (hole p) = direction z := by
    simpa [dotCoord, core] using congrArg (fun q : Coord => q.2.1) e
  have e2 := congrArg (fun q : Coord => q.2.2.re) e
  have e3 := congrArg (fun q : Coord => q.2.2.im) e
  simp [dotCoord, core, arc] at e0 e2 e3
  have ht : time (hole p) = time z := mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨mul_nonneg Real.pi_pos.le (time_mem hp').1,
      mul_le_of_le_one_right Real.pi_pos.le (time_mem hp').2⟩
    ⟨mul_nonneg Real.pi_pos.le (time_mem hz).1,
      mul_le_of_le_one_right Real.pi_pos.le (time_mem hz).2⟩ e2)
  rw [ht] at e0 e3
  refine ⟨?_, by linarith, ?_⟩
  · rw [eq_smul_direction (ne_zero_of_mem hz), ← ht, ← e1,
      ← eq_smul_direction (ne_zero_of_mem hp')]
  · have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
    simpa [hσ0] using e0

theorem norm_hole_add {p : R4} (h2 : p 2 = 0) (h3 : p 3 = 0) :
    ‖hole p + 3 / 8‖ = ‖p‖ / 16 := by
  have h : ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq_sum p, h2, h3]
    ring
  rw [hole, neg_div, neg_add_cancel_comm, norm_smul, Real.norm_of_nonneg (by norm_num), h]
  ring

/-- The images of discs about the centre of the hole. -/
theorem exists_flat_of_norm_le {σ : ℝ} {z : ℂ} (hz : ‖z + 3 / 8‖ ≤ 1 / 16) :
    ∃ p ∈ flatDisc, ‖p‖ = 16 * ‖z + 3 / 8‖ ∧ dotMap σ p = surfaceMap z := by
  set w := (16 : ℝ) • (z + 3 / 8) with hw
  have hn : ‖(!₂[w.re, w.im] : EuclideanSpace ℝ (Fin 2))‖ = 16 * ‖z + 3 / 8‖ := by
    rw [← Real.norm_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num), ← norm_smul, ← hw,
      Complex.norm_eq_sqrt_sq_add_sq]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine ⟨FlatDisc.plane !₂[w.re, w.im], ⟨?_, ?_, ?_⟩, by rw [FlatDisc.norm_plane, hn], ?_⟩
  · rw [FlatDisc.norm_plane, hn]
    linarith
  · simp [FlatDisc.plane_apply]
  · simp [FlatDisc.plane_apply]
  · rw [dotMap_plane]
    refine congrArg surfaceMap ?_
    rw [show (⟨(!₂[w.re, w.im] : EuclideanSpace ℝ (Fin 2)) 0,
      (!₂[w.re, w.im] : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = w from Complex.ext (by simp) (by simp),
      hw, smul_smul]
    norm_num

theorem mem_dotDomain {p : R4} (hp : ‖p‖ ≤ 1) : p ∈ dotDomain :=
  mem_ball_zero_iff.2 (by linarith)

theorem flatDisc_subset {σ : ℝ} : dotMap σ '' flatDisc ⊆ bornAnnulus := by
  rw [bornAnnulus_eq]
  rintro _ ⟨p, ⟨hp, h2, h3⟩, rfl⟩
  refine ⟨hole p, (hole_mem (mem_dotDomain hp)).1, ?_⟩
  simp [dotMap, dotCoord, surfaceMap, h2, h3, Prod.mk_zero_zero]

theorem image_inter_bornAnnulus {σ : ℝ} (hσ : |σ| = 1) :
    dotMap σ '' closedBall 0 1 ∩ bornAnnulus = dotMap σ '' flatDisc := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    rw [bornAnnulus_eq] at hx
    obtain ⟨z, hz, he⟩ := hx
    rw [mem_closedBall_zero_iff] at hp
    obtain ⟨-, h2, h3⟩ := eq_hole hσ (mem_dotDomain hp) hz he.symm
    exact ⟨p, ⟨hp, h2, h3⟩, rfl⟩
  · intro hx
    refine ⟨?_, flatDisc_subset hx⟩
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, mem_closedBall_zero_iff.2 hp.1, rfl⟩

theorem range_pantsMap {σ : ℝ} (hσ : |σ| = 1) :
    Set.range pantsMap = bornAnnulus \ dotMap σ '' Metric.ball 0 1 := by
  rw [bornAnnulus_eq]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨z, mem_roundAnnulus z, rfl⟩, fun ⟨p, hp, he⟩ => ?_⟩
    rw [mem_ball_zero_iff] at hp
    obtain ⟨hzp, h2, h3⟩ := eq_hole hσ (mem_dotDomain hp.le) (mem_roundAnnulus z) he
    have h := (mem_iff.1 z.2).2.2
    rw [hzp, norm_hole_add h2 h3] at h
    linarith
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    refine ⟨⟨z, mem_iff.2 ⟨hz.2, hz.1, not_lt.1 fun h => hx ?_⟩⟩, rfl⟩
    obtain ⟨p, -, hpn, hpe⟩ := exists_flat_of_norm_le (σ := σ) h.le
    exact ⟨p, mem_ball_zero_iff.2 (by linarith), hpe⟩

theorem range_pantsField {σ : ℝ} (hσ : |σ| = 1) :
    Set.range pantsField = {x | x.proj ∉ dotMap σ '' Metric.ball 0 1 ∧
      ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        x = radialField (bornRadius s) (T.parallelField (bornArc noCopy 0 s) Complex.I 0 t)} := by
  have key : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ,
      radialField (bornRadius s) (T.parallelField (bornArc noCopy 0 s) Complex.I 0 t) =
        ⟨surfaceMap ((1 - 5 / 6 * s) • dirAt t),
          normalVec (core ((1 - 5 / 6 * s) • dirAt t))⟩ := fun {s} hs t => by
    rw [radialField_parallelField, surfaceMap, core_smul_dirAt hs.2, bornArc_eq]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨((range_pantsMap hσ).subset ⟨z, rfl⟩).2, (z : ℂ).arg, time z,
      time_mem (mem_roundAnnulus z), ?_⟩
    rw [key (time_mem (mem_roundAnnulus z)),
      ← eq_smul_dirAt (ne_zero_of_mem (mem_roundAnnulus z))]
    rfl
  · rintro ⟨hx, t, s, hs, rfl⟩
    rw [key hs t] at hx ⊢
    obtain ⟨z, hz⟩ := (range_pantsMap hσ).symm.subset
      ⟨bornAnnulus_eq.symm.subset ⟨_, smul_dirAt_mem hs t, rfl⟩, hx⟩
    have e := injOn_surfaceMap (mem_roundAnnulus z) (smul_dirAt_mem hs t) hz
    exact ⟨z, by rw [pantsField, pantsMap, e]⟩

theorem carrier_roundUnknot :
    roundUnknot.carrier = Set.range (Knot.SphereTube.greatCircle 0) := by
  ext x
  constructor
  · rintro ⟨v, ⟨t, c, -, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩

/-- The point over the rim of the hole. -/
def rim (t : ℝ) : ℂ := -3 / 8 + (1 / 16 : ℝ) • dirAt t

theorem norm_rim_add (t : ℝ) : ‖rim t + 3 / 8‖ = 1 / 16 := by
  rw [rim, neg_div, neg_add_cancel_comm, norm_smul_dirAt (by norm_num)]

theorem rim_mem (t : ℝ) : rim t ∈ region centre holeRadius := by
  have h := abs_norm_sub_norm_le (rim t) (-(3 / 8 : ℂ))
  rw [sub_neg_eq_add, norm_rim_add, norm_neg, show ‖(3 / 8 : ℂ)‖ = 3 / 8 by norm_num] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact mem_iff.2 ⟨by linarith, by linarith, (norm_rim_add t).ge⟩

theorem dotMap_coe_greatCircle (σ t : ℝ) :
    dotMap σ (Knot.SphereTube.greatCircle 0 t : R4) = surfaceMap (rim t) := by
  rw [FlatDisc.coe_greatCircle_eq_plane, dotMap_plane]
  refine congrArg surfaceMap (congrArg (fun w : ℂ => -3 / 8 + (1 / 16 : ℝ) • w) ?_)
  exact Complex.ext (by simp [dirAt]) (by simp [dirAt])

theorem image_roundUnknot (σ : ℝ) :
    (fun q : sphere (0 : R4) 1 => dotMap σ q) '' roundUnknot.carrier =
      Set.range fun t => surfaceMap (rim t) := by
  rw [carrier_roundUnknot, ← Set.range_comp]
  exact congrArg Set.range (funext fun t => dotMap_coe_greatCircle σ t)

theorem carrier_inter_dot {σ : ℝ} (hσ : |σ| = 1) :
    pantsSurface.carrier ∩ dotMap σ '' closedBall 0 1 = Set.range fun t => surfaceMap (rim t) := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, p, hp, he⟩
    rw [mem_closedBall_zero_iff] at hp
    obtain ⟨hzp, h2, h3⟩ := eq_hole hσ (mem_dotDomain hp) (mem_roundAnnulus z) he
    have h := (mem_iff.1 z.2).2.2
    rw [hzp, norm_hole_add h2 h3] at h
    have hn : ‖(z : ℂ) + 3 / 8‖ = 1 / 16 := by rw [hzp, norm_hole_add h2 h3]; linarith
    refine ⟨((16 : ℝ) • ((z : ℂ) + 3 / 8)).arg, congrArg surfaceMap ?_⟩
    set w := (16 : ℝ) • ((z : ℂ) + 3 / 8) with hw
    have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, hn]; norm_num
    have hw0 : w ≠ 0 := fun e => by simp [e] at hw1
    have e : dirAt w.arg = w := Complex.ext
      (by simp [dirAt, Complex.cos_arg hw0, hw1]) (by simp [dirAt, Complex.sin_arg, hw1])
    rw [rim, e, hw, smul_smul]
    norm_num
  · rintro ⟨t, rfl⟩
    refine ⟨⟨⟨rim t, rim_mem t⟩, rfl⟩, _, ?_, dotMap_coe_greatCircle σ t⟩
    exact sphere_subset_closedBall (Knot.SphereTube.greatCircle 0 t).2

/-- A ball whose map is the dot map crosses the surface along the round unknot. -/
theorem crosses_dot {σ : ℝ} (hσ : |σ| = 1) (b : Ball (Manifold.Orientation.euclidean 4))
    (hb : b.toFun = dotMap σ) : pantsSurface.Crosses b roundUnknot := by
  have hs : b.sphereMap = fun q : sphere (0 : R4) 1 => dotMap σ q := funext fun q => by
    rw [Ball.sphereMap, hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, image_roundUnknot]
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨h1, q, rfl⟩ := hx
      exact (carrier_inter_dot hσ).subset ⟨h1, q, sphere_subset_closedBall q.2, rfl⟩
    · exact ⟨((carrier_inter_dot hσ).symm.subset hx).1,
        Set.image_subset_range _ _ ((image_roundUnknot σ).symm.subset hx)⟩
  · rintro v ⟨t, c, hc, rfl⟩
    rw [hs, hb]
    set x : R4 := (Knot.SphereTube.greatCircle 0 t : R4) with hx
    have hxd : x ∈ dotDomain := mem_dotDomain (mem_sphere_zero_iff_norm.1 (Subtype.prop _)).le
    have hd := ((contDiffAt_dotMap σ hxd).differentiableAt (by simp))
    have hS := differentiableAt_surfaceMap (ne_zero_of_mem ((mem_roundAnnulus ⟨_, rim_mem t⟩)))
    have hline : ∀ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (dotMap σ) x (FlatDisc.plane y) =
        fderiv ℝ surfaceMap (rim t) ((1 / 16 : ℝ) • (⟨y 0, y 1⟩ : ℂ)) := fun y => by
      have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const (FlatDisc.plane y)).const_add x) (by simp)
      have h2 := hS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const
          ((1 / 16 : ℝ) • (⟨y 0, y 1⟩ : ℂ))).const_add (rim t)) (by simp)
      have e : dotMap σ ∘ (fun s : ℝ => x + id s • FlatDisc.plane y) =
          surfaceMap ∘ fun s : ℝ => rim t + id s • ((1 / 16 : ℝ) • (⟨y 0, y 1⟩ : ℂ)) := by
        funext s
        simp only [Function.comp_apply, id, hx, FlatDisc.coe_greatCircle_eq_plane, ← map_smul,
          ← map_add, dotMap_plane]
        refine congrArg surfaceMap ?_
        apply Complex.ext <;> simp [rim, dirAt] <;> ring
      rw [e] at h1
      simpa using h1.unique h2
    refine ⟨x, by rw [real_inner_self_eq_norm_sq, hx, norm_eq_of_mem_sphere]; norm_num, ?_⟩
    have hK : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t :=
      ((Knot.SphereTube.greatCircle.contMDiff 0).mdifferentiable (by simp)) t
    have hv : HasDerivAt (fun s => (Knot.SphereTube.greatCircle 0 s : R4))
        (FlatDisc.plane !₂[-Real.sin t, Real.cos t]) t := by
      simp only [FlatDisc.coe_greatCircle_eq_plane]
      refine FlatDisc.plane.hasFDerivAt.comp_hasDerivAt t ?_
      have e2 : ∀ a b : ℝ, (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
          a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun a b => by
        ext i
        fin_cases i <;> simp
      simp only [e2]
      exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
    rw [tangentMap_comp_val hd hK hv c, ← map_smul FlatDisc.plane, hline]
    have hfr := mem_frames (rim_mem t) (u := (1 / 16 : ℝ) • dirAt t)
      (v := (1 / 16 : ℝ) • (⟨c * -Real.sin t, c * Real.cos t⟩ : ℂ)) (by
        simp [dirAt]
        nlinarith [Real.cos_sq_add_sin_sq t])
    have hx' : fderiv ℝ (dotMap σ) x x = fderiv ℝ surfaceMap (rim t) ((1 / 16 : ℝ) • dirAt t) := by
      conv_lhs => arg 2; rw [hx, FlatDisc.coe_greatCircle_eq_plane]
      rw [hline]
      exact congrArg (fun w : ℂ => fderiv ℝ surfaceMap (rim t) ((1 / 16 : ℝ) • w))
        (Complex.ext (by simp [dirAt]) (by simp [dirAt]))
    convert hfr using 1
    refine Prod.ext ?_ ?_
    · refine Bundle.TotalSpace.ext (dotMap_coe_greatCircle σ t) (heq_of_eq ?_)
      exact (congrArg (fun D : R4 →L[ℝ] R4 => D x) mfderiv_eq_fderiv).trans hx'
    · refine Bundle.TotalSpace.ext (dotMap_coe_greatCircle σ t) (heq_of_eq ?_)
      refine congrArg (fun w : ℂ => fderiv ℝ surfaceMap (rim t) ((1 / 16 : ℝ) • w)) ?_
      exact Complex.ext (by simp) (by simp)
  · rintro _ ⟨v, ⟨t, rfl⟩, rfl⟩
    rw [hs]
    refine ⟨⟨rim t, rim_mem t⟩, ?_⟩
    set x : R4 := (Knot.SphereTube.greatCircle 0 t : R4) with hx
    have hxd : x ∈ dotDomain := mem_dotDomain (mem_sphere_zero_iff_norm.1 (Subtype.prop _)).le
    have hd := ((contDiffAt_dotMap σ hxd).differentiableAt (by simp))
    have : Fact (finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hcomp := tangentMap_comp_at (f := Subtype.val) (g := dotMap σ)
      ((Knot.SphereTube.tube 0).coreField 1 0 t) (hg := by
        rw [show (((Knot.SphereTube.tube 0).coreField 1 0 t).proj : R4) = x from
          congrArg Subtype.val ((Knot.SphereTube.tube 0).proj_coreField 1 0 t)]
        exact hd.mdifferentiableAt)
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
    refine Eq.trans ?_ hcomp.symm
    rw [FlatDisc.tangentMap_coe_coreField]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · exact (dotMap_coe_greatCircle σ t).symm.trans
        (congrArg (dotMap σ) (FlatDisc.coe_greatCircle_eq_plane t))
    · have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const FlatDisc.normalVector).const_add x) (by simp)
      have e : dotMap σ ∘ (fun s : ℝ => x + id s • FlatDisc.normalVector) =
          fun s : ℝ => point (core (rim t) + s • normalCoord) := by
        funext s
        simp only [Function.comp_apply, id, dotMap, hx, FlatDisc.coe_greatCircle_eq_plane,
          FlatDisc.plane_apply, FlatDisc.normalVector]
        refine congrArg point ?_
        simp [dotCoord, hole, normalCoord, rim]
        exact congrArg core (congrArg (fun w : ℂ => -3 / 8 + w)
          (Complex.ext (by simp [dirAt]) (by simp [dirAt])))
      rw [e] at h1
      have h2 := h1.unique (hasDerivAt_point_line (core (rim t)))
      refine Eq.trans (h2.symm.trans ?_)
        (congrArg (fun D : R4 →L[ℝ] R4 => D FlatDisc.normalVector) mfderiv_eq_fderiv.symm)
      rw [one_smul, hx, FlatDisc.coe_greatCircle_eq_plane]

/-- The strands of one pair are at `1/2`, forwards, and at `-1/2`, backwards. -/
theorem strand_cases (a : Strand onePair) :
    (a.point = 1 / 2 ∧ Strand.direction a = 1) ∨
      (a.point = -(1 / 2) ∧ Strand.direction a = -1) := by
  obtain ⟨i, j | j⟩ := a
  · have h : onePair.1 i = 1 := by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [addPair]
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    left
    simp [Strand.point, Strand.direction, copyRadius, hj]
  · have h : onePair.2 i = 1 := by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [addPair]
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    right
    simp [Strand.point, Strand.direction, copyRadius, hj]

theorem exists_strand {s : ℝ} (hs : s = 0 ∨ s = 1) :
    ∃ a : Strand onePair, a.point = arc s := by
  have h1 : 0 < onePair.1 0 := by simp [addPair]
  have h2 : 0 < onePair.2 0 := by simp [addPair]
  rcases hs with rfl | rfl
  · refine ⟨⟨0, Sum.inl ⟨0, h1⟩⟩, ?_⟩
    apply Complex.ext <;> simp [Strand.point, copyRadius, arc]
  · refine ⟨⟨0, Sum.inr ⟨0, h2⟩⟩, ?_⟩
    apply Complex.ext <;> simp [Strand.point, copyRadius, arc]
    norm_num

/-- The end of the arc at a strand. -/
theorem exists_end (a : Strand onePair) :
    ∃ s : ℝ, (s = 0 ∨ s = 1) ∧ a.point = arc s ∧ a.direction = 1 - 2 * s := by
  rcases strand_cases a with ⟨hp, hd⟩ | ⟨hp, hd⟩
  · refine ⟨0, Or.inl rfl, ?_, by rw [hd]; norm_num⟩
    rw [hp]
    apply Complex.ext <;> simp [arc]
  · refine ⟨1, Or.inr rfl, ?_, by rw [hd]; norm_num⟩
    rw [hp]
    apply Complex.ext <;> simp [arc]
    norm_num

theorem bornRadius_end {s : ℝ} (hs : s = 0 ∨ s = 1) : bornRadius s = 1 := by
  rcases hs with rfl | rfl <;> simp [bornRadius]

theorem end_mem {s : ℝ} (hs : s = 0 ∨ s = 1) (t : ℝ) :
    (1 - 5 / 6 * s) • dirAt t ∈ region centre holeRadius := by
  have hm : s ∈ Set.Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := smul_dirAt_mem hm t
  have h := abs_norm_sub_norm_le ((1 - 5 / 6 * s) • dirAt t) (-(3 / 8 : ℂ))
  rw [sub_neg_eq_add, norm_neg, show ‖(3 / 8 : ℂ)‖ = 3 / 8 by norm_num,
    norm_smul_dirAt (by linarith [hm.2])] at h
  refine mem_iff.2 ⟨h2, h1, le_trans ?_ h⟩
  rcases hs with rfl | rfl <;> norm_num

theorem surfaceMap_end {s : ℝ} (hs : s = 0 ∨ s = 1) (t : ℝ) :
    surfaceMap ((1 - 5 / 6 * s) • dirAt t) = (T 0 (t, arc s) : R4) := by
  have hm : s ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [surfaceMap_smul_dirAt hm, bornRadius_end hs, one_smul, bornArc_eq]

theorem carrier_cable_onePair :
    (Subtype.val '' (cable T onePair).carrier : Set R4) =
      {x | ∃ s : ℝ, (s = 0 ∨ s = 1) ∧ ∃ t, x = surfaceMap ((1 - 5 / 6 * s) • dirAt t)} := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨s, hs, hp, -⟩ := exists_end a
    refine ⟨s, hs, a.direction * t, ?_⟩
    rw [surfaceMap_end hs, ← hp, Subsingleton.elim (0 : Fin 1) a.1]
    rfl
  · rintro ⟨s, hs, t, rfl⟩
    obtain ⟨a, hp⟩ := exists_strand hs
    refine ⟨_, ⟨_, ⟨a, a.direction * t, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
    have hd : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with h | h <;> rw [h] <;> ring
    rw [surfaceMap_end hs, ← hp, Subsingleton.elim (0 : Fin 1) a.1]
    simp [strandCurve, hd]

theorem bornRadius_eq_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : bornRadius s = 1) :
    s = 0 ∨ s = 1 := by
  by_contra hne
  rw [not_or] at hne
  have := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (lt_of_le_of_ne hs.1 (Ne.symm hne.1)))
    (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hs.2 hne.2))
  unfold bornRadius at h
  linarith

theorem carrier_inter_sphere :
    pantsSurface.carrier ∩ Set.range Ball.standard.sphereMap =
      Subtype.val '' (cable T onePair).carrier := by
  rw [carrier_cable_onePair]
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, q, hq⟩
    have hn : ‖pantsMap z‖ = 1 := by
      rw [← hq]
      exact mem_sphere_zero_iff_norm.1 q.2
    have hz := ne_zero_of_mem (mem_roundAnnulus z)
    rw [pantsMap, norm_surfaceMap hz] at hn
    exact ⟨time z, bornRadius_eq_one (time_mem (mem_roundAnnulus z)) hn, (z : ℂ).arg,
      congrArg surfaceMap (eq_smul_dirAt hz)⟩
  · rintro ⟨s, hs, t, rfl⟩
    refine ⟨⟨⟨_, end_mem hs t⟩, rfl⟩, T 0 (t, arc s), ?_⟩
    exact (surfaceMap_end hs t).symm

theorem hasDerivAt_smul_dirAt (s d t : ℝ) :
    HasDerivAt (fun τ => (1 - 5 / 6 * s) • dirAt (d * τ))
      ((1 - 5 / 6 * s) • d • (⟨-Real.sin (d * t), Real.cos (d * t)⟩ : ℂ)) t := by
  have h : HasDerivAt (fun τ : ℝ => d * τ) d t := by
    simpa using (hasDerivAt_id t).const_mul d
  exact ((hasDerivAt_dirAt (d * t)).scomp t h).const_smul (1 - 5 / 6 * s)

/-- Along the ends of the arc the radial vectors of the annulus point out of the sphere. -/
theorem inner_surfaceMap_pos {s : ℝ} (hs : s = 0 ∨ s = 1) (t : ℝ) :
    0 < inner ℝ (fderiv ℝ surfaceMap ((1 - 5 / 6 * s) • dirAt t) ((1 - 2 * s) • dirAt t))
      (surfaceMap ((1 - 5 / 6 * s) • dirAt t)) := by
  set c := 1 - 5 / 6 * s with hc
  set e := 1 - 2 * s with he
  have hcpos : 0 < c := by rcases hs with rfl | rfl <;> norm_num [hc]
  have hz : c • dirAt t ≠ 0 := by
    intro h0
    have h1 := norm_smul_dirAt hcpos.le t
    rw [h0, norm_zero] at h1
    linarith
  have h1 := (differentiableAt_surfaceMap hz).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const (e • dirAt t)).const_add (c • dirAt t)) (by simp)
  simp only [one_smul] at h1
  have hsq := h1.norm_sq
  have ht : HasDerivAt (fun l : ℝ => 6 / 5 * (1 - (c + l * e))) (-(6 / 5 * e)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const e).const_add c).const_sub 1).const_mul (6 / 5)
      |>.congr_deriv (by ring)
  have hs0 : 6 / 5 * (1 - (c + 0 * e)) = s := by rw [hc]; ring
  have hg := ((hasDerivAt_bornRadius s).comp_of_eq (0 : ℝ) ht hs0.symm).pow 2
  have heq : (fun l : ℝ => bornRadius (6 / 5 * (1 - (c + l * e))) ^ 2) =ᶠ[𝓝 0]
      fun l => ‖(surfaceMap ∘ fun l : ℝ => c • dirAt t + id l • (e • dirAt t)) l‖ ^ 2 := by
    have hopen : ∀ᶠ l in 𝓝 (0 : ℝ), 0 < c + l * e :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
        (eventually_gt_nhds (show (0 : ℝ) < c + 0 * e by rwa [zero_mul, add_zero]))
    filter_upwards [hopen] with l hl
    have hzl : (c + l * e) • dirAt t ≠ 0 := by
      intro h0
      have h1 := norm_smul_dirAt hl.le t
      rw [h0, norm_zero] at h1
      linarith
    simp only [Function.comp_apply, id, smul_smul, ← add_smul]
    rw [norm_surfaceMap hzl, time, norm_smul_dirAt hl.le]
  have hu := hg.unique (hsq.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply, id, zero_smul, add_zero] at hu
  rw [real_inner_comm]
  have hpos : 0 < 2 * inner ℝ (surfaceMap (c • dirAt t))
      (fderiv ℝ surfaceMap (c • dirAt t) (e • dirAt t)) := by
    rw [← hu, hs0, bornRadius_end hs, he]
    rcases hs with rfl | rfl <;> norm_num <;> nlinarith [Real.pi_pos]
  linarith

theorem crosses_standard : pantsSurface.Crosses Ball.standard (cable T onePair) := by
  have hs : Ball.standard.sphereMap = fun q : sphere (0 : R4) 1 => id (q : R4) := rfl
  refine ⟨carrier_inter_sphere, ?_, ?_⟩
  · rintro v ⟨a, t, c, hc, rfl⟩
    obtain ⟨s, hse, hp, hd⟩ := exists_end a
    have h0 : (0 : Fin 1) = a.1 := Subsingleton.elim _ _
    have hm : s ≤ 1 := by rcases hse with rfl | rfl <;> norm_num
    have hcurve : (fun τ => (strandCurve T a τ : R4)) =
        surfaceMap ∘ fun τ => (1 - 5 / 6 * s) • dirAt (a.direction * τ) := funext fun τ => by
      rw [Function.comp_apply, surfaceMap_end hse, ← hp, h0]
      rfl
    set z := (1 - 5 / 6 * s) • dirAt (a.direction * t) with hz
    have hzmem := end_mem hse (a.direction * t)
    have hznz : z ≠ 0 := ne_zero_of_mem (mem_roundAnnulus ⟨_, hzmem⟩)
    have hv : HasDerivAt (fun τ => (strandCurve T a τ : R4))
        (fderiv ℝ surfaceMap z ((1 - 5 / 6 * s) • a.direction •
          (⟨-Real.sin (a.direction * t), Real.cos (a.direction * t)⟩ : ℂ))) t := by
      rw [hcurve]
      exact (differentiableAt_surfaceMap hznz).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_smul_dirAt s a.direction t)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t :=
      (Knot.Tube.contMDiff_comp_curve (c₁ := fun τ => a.direction * τ)
        (T.contMDiff _) (contDiff_const.mul contDiff_id) contDiff_const).mdifferentiableAt
          (by simp)
    have hx : (strandCurve T a t : R4) = surfaceMap z := congrFun hcurve t
    refine ⟨fderiv ℝ surfaceMap z ((1 - 2 * s) • dirAt (a.direction * t)), ?_, ?_⟩
    · rw [hx]
      exact inner_surfaceMap_pos hse _
    · rw [hs, tangentMap_comp_val differentiableAt_id hγ hv c, fderiv_id,
        ContinuousLinearMap.id_apply, ← map_smul]
      have hfr := mem_frames hzmem (u := (1 - 2 * s) • dirAt (a.direction * t))
        (v := c • (1 - 5 / 6 * s) • a.direction •
          (⟨-Real.sin (a.direction * t), Real.cos (a.direction * t)⟩ : ℂ)) (by
        rw [hd]
        simp [dirAt]
        rcases hse with rfl | rfl <;> norm_num <;> nlinarith [Real.cos_sq_add_sin_sq t])
      convert hfr using 1
      refine Prod.ext (Bundle.TotalSpace.ext hx (heq_of_eq ?_))
        (Bundle.TotalSpace.ext hx HEq.rfl)
      exact (congrArg (fun D : R4 →L[ℝ] R4 =>
        D (fderiv ℝ surfaceMap z ((1 - 2 * s) • dirAt (a.direction * t))))
          (mfderiv_eq_fderiv.trans fderiv_id))
  · rintro _ ⟨v, ⟨a, t, rfl⟩, rfl⟩
    obtain ⟨s, hse, hp, -⟩ := exists_end a
    have h0 : a.1 = (0 : Fin 1) := Subsingleton.elim _ _
    have hm : s ≤ 1 := by rcases hse with rfl | rfl <;> norm_num
    refine ⟨⟨_, end_mem hse t⟩, ?_⟩
    have h := radialField_parallelField (bornRadius s) t (arc s)
    rw [← core_smul_dirAt hm t, bornRadius_end hse] at h
    rw [pantsField, pantsMap, surfaceMap, ← h, hp, h0]
    have : Fact (finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hg : ((fun q : R4 => (1 : ℝ) • q)) = id := funext fun q => one_smul ℝ q
    rw [radialField, hg, tangentMap_id]
    rfl

theorem boundary_pantsSurface (σ : ℝ) :
    pantsSurface.boundary = Subtype.val '' (cable T onePair).carrier ∪
      (fun q : sphere (0 : R4) 1 => dotMap σ q) '' roundUnknot.carrier := by
  rw [image_roundUnknot, carrier_cable_onePair]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 := ne_zero_of_mem (mem_roundAnnulus z)
    rcases (PlanarPants.mem_boundary_iff z).1 hz with h | h | h
    · exact Or.inl ⟨time z, Or.inl (by rw [time, h]; norm_num), (z : ℂ).arg,
        congrArg surfaceMap (eq_smul_dirAt hz0)⟩
    · exact Or.inl ⟨time z, Or.inr (by rw [time, h]; norm_num), (z : ℂ).arg,
        congrArg surfaceMap (eq_smul_dirAt hz0)⟩
    · refine Or.inr ⟨((16 : ℝ) • ((z : ℂ) + 3 / 8)).arg, congrArg surfaceMap ?_⟩
      set w := (16 : ℝ) • ((z : ℂ) + 3 / 8) with hw
      have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, h]; norm_num
      have hw0 : w ≠ 0 := fun e => by simp [e] at hw1
      have e : dirAt w.arg = w := Complex.ext
        (by simp [dirAt, Complex.cos_arg hw0, hw1]) (by simp [dirAt, Complex.sin_arg, hw1])
      rw [rim, e, hw, smul_smul]
      norm_num
  · rintro (⟨s, hs, t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨⟨_, end_mem hs t⟩, (PlanarPants.mem_boundary_iff _).2 ?_, rfl⟩
      have hm : (0 : ℝ) ≤ 1 - 5 / 6 * s := by rcases hs with rfl | rfl <;> norm_num
      rw [norm_smul_dirAt hm]
      rcases hs with rfl | rfl <;> norm_num
    · exact ⟨⟨rim t, rim_mem t⟩,
        (PlanarPants.mem_boundary_iff _).2 (Or.inr (Or.inr (norm_rim_add t))), rfl⟩

theorem half_lt_norm {z : Pants} : 1 / 2 < ‖pantsMap z‖ := by
  rw [pantsMap, norm_surfaceMap (ne_zero_of_mem (mem_roundAnnulus z))]
  linarith [(bornRadius_bounds (time_mem (mem_roundAnnulus z))).1]

/-- There is a dotted annulus born along the great circle, with a surface that is not empty. -/
theorem exists_isDottedAnnulus :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T noCopy)
        (cable T onePair), E.IsDottedAnnulus T 0 ∧ E.surface.carrier.Nonempty := by
  obtain ⟨σ, hσ, hdet⟩ := exists_det_pos
  let dot : Ball (Manifold.Orientation.euclidean 4) :=
    { toFun := dotMap σ
      exists_open' := ⟨dotDomain, isOpen_ball, fun p hp => mem_dotDomain
          (mem_closedBall_zero_iff.1 hp),
        contMDiffOn_iff_contDiffOn.2 fun p hp => (contDiffAt_dotMap σ hp).contDiffWithinAt,
        injOn_dotMap hσ,
        fun p hp => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
          (mfderiv_eq_fderiv) (hdet p hp),
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩ }
  let inner := Ball.affine (0 : R4) (1 / 2) (by norm_num)
  have hempty : IsEmpty (Strand noCopy) :=
    ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
  have hcar : (cable T noCopy).carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, h, _⟩ => isEmptyElim h.choose
  have hinner : ∀ q ∈ closedBall (0 : R4) 1, inner.toFun q = (1 / 2 : ℝ) • q := fun q _ => by
    simp [inner, Ball.affine]
  have hfar : pantsSurface.carrier ∩ inner.image = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨z, rfl⟩, q, hq, he⟩
    rw [hinner q hq] at he
    have h1 := half_lt_norm (z := z)
    rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    linarith [mem_closedBall_zero_iff.1 hq]
  have hsep : Disjoint dot.image inner.image := by
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    rw [hinner q hq] at he
    have h1 := (norm_dotMap hσ (mem_closedBall_zero_iff.1 hp)).1
    rw [show dot.toFun p = dotMap σ p from rfl] at he
    rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    linarith [mem_closedBall_zero_iff.1 hq]
  have hsphere : dot.sphereMap = fun q : sphere (0 : R4) 1 => dotMap σ q := rfl
  have hE : strandCylinders T (fun (a : Strand noCopy) _ => a.point) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose
  have hF : strandCylinderField T (fun (a : Strand noCopy) _ => a.point) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose
  refine ⟨{
    ball := fun b => b.elim dot fun _ => inner
    surface := pantsSurface
    disjoint' := ?_
    inter_image' := ?_
    crosses' := ?_
    image_subset' := ?_
    carrier_subset' := ?_
    crosses_standard' := crosses_standard
    boundary_eq' := ?_ }, ⟨hinner, ?_, ?_, ?_, ?_⟩,
    ⟨_, ⟨rim 0, rim_mem 0⟩, rfl⟩⟩
  · rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) hne
    · exact absurd rfl hne
    · exact hsep
    · exact hsep.symm
    · exact absurd rfl hne
  · rintro (_ | ⟨⟨⟩⟩)
    · change pantsSurface.carrier ∩ dot.image = dot.sphereMap '' roundUnknot.carrier
      rw [hsphere, image_roundUnknot]
      exact carrier_inter_dot hσ
    · change pantsSurface.carrier ∩ inner.image = inner.sphereMap '' (cable T noCopy).carrier
      rw [hfar, hcar, Set.image_empty]
  · rintro (_ | ⟨⟨⟩⟩)
    · exact crosses_dot hσ dot rfl
    · change pantsSurface.Crosses inner (cable T noCopy)
      refine ⟨?_, fun v hv => isEmptyElim hv.choose,
        Set.image_subset_iff.2 fun v hv => isEmptyElim hv.choose⟩
      rw [hcar, Set.image_empty, ← Set.subset_empty_iff, ← hfar]
      exact Set.inter_subset_inter_right _ fun x ⟨q, hq⟩ =>
        ⟨q, sphere_subset_closedBall q.2, hq⟩
  · rintro (_ | ⟨⟨⟩⟩) x ⟨p, hp, rfl⟩
    · exact mem_ball_zero_iff.2 (norm_dotMap hσ (mem_closedBall_zero_iff.1 hp)).2
    · change inner.toFun p ∈ Metric.ball 0 1
      rw [hinner p hp, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp]
  · rintro x ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, pantsMap,
      norm_surfaceMap (ne_zero_of_mem (mem_roundAnnulus z))]
    exact (bornRadius_bounds (time_mem (mem_roundAnnulus z))).2
  · rw [boundary_pantsSurface σ]
    refine congrArg₂ (· ∪ ·) rfl ?_
    ext x
    simp only [Set.mem_iUnion]
    refine ⟨fun h => ⟨none, h⟩, ?_⟩
    rintro ⟨_ | ⟨⟨⟩⟩, h⟩
    · exact h
    · change x ∈ inner.sphereMap '' (cable T noCopy).carrier at h
      simp [hcar] at h
  · change dotMap σ '' closedBall 0 1 ∩ (_ ∪ bornAnnulus) = dotMap σ '' flatDisc
    rw [hE, Set.empty_union]
    exact image_inter_bornAnnulus hσ
  · exact flatDisc_subset
  · change Set.range pantsMap = (_ ∪ bornAnnulus) \ dotMap σ '' Metric.ball 0 1
    rw [hE, Set.empty_union]
    exact range_pantsMap hσ
  · change Set.range pantsField = _
    rw [range_pantsField hσ, hF]
    simp
    rfl

end Lasagna.DottedAnnulus

end
