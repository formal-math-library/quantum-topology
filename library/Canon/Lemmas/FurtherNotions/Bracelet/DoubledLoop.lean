/-
Loops in the plane with one crossing that run round marked points.
-/
import Canon.Lemmas.CurveDiagram.MarkedPlanes
import Canon.Lemmas.CurveDiagram.PuncturedPlane
import Canon.Lemmas.FurtherNotions.Bracelet.PlaneWinding
import Canon.Skein.Bracelet.Chain
import Canon.Skein.Diagram.TautDiagram

/-!
# Limaçons that run round marked points

In the plane with the marks `0` and `1`, the limaçon `s ↦ 5 / 2 + 4 (w + w ^ 2)`, `w = exp (2πis)`,
runs twice round both marks and crosses itself once.

* `FurtherNotions.Bracelet.doubledLoop`: the loop.
* `FurtherNotions.Bracelet.isTautDiagram_doubledLoop`: no loop homotopic to it has fewer crossings.
* `FurtherNotions.Bracelet.isPowerPath_doubledLoop`: it is freely homotopic to the circle of radius `2`
  about `0`, run through twice.
* `FurtherNotions.Bracelet.isPowerPath_kinkedLoop`: in the plane with the mark `1`, the kinked loop is
  freely homotopic to the core loop, which has no crossing.
-/

open Set Function Surface CurveDiagram
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

/-- The limaçon `5 / 2 + 4 (w + w ^ 2)` avoids the points `0` and `1`: divided by `w ^ 2`, its
distance vector from either point has positive real part. -/
theorem re_pos {c : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (h0 : 3 / 2 ≤ c) (h1 : c ≤ 5 / 2) :
    0 < (4 + 4 * star w + c * star w ^ 2 : ℂ).re := by
  have h2 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rwa [hw, Complex.normSq_apply, one_pow, eq_comm] at this
  have h3 : (4 + 4 * star w + c * star w ^ 2 : ℂ).re =
      4 + 4 * w.re + c * (w.re * w.re - w.im * w.im) := by
    simp [pow_two, Complex.mul_re]
  rw [h3, show w.im * w.im = 1 - w.re * w.re by linarith]
  nlinarith [sq_nonneg (w.re + 1 / 2), sq_nonneg (w.re + 2 / 3), sq_nonneg (w.re + 2 / 5)]

/-- The distance vector from the point `5 / 2 - c` to the limaçon `5 / 2 + 4 (w + w ^ 2)`. -/
theorem limacon_eq {c : ℝ} {w : ℂ} (hw : ‖w‖ = 1) :
    4 * (w + w ^ 2) + c = w ^ 2 * (4 + 4 * star w + c * star w ^ 2) := by
  have h : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  linear_combination (-4 * w - c * w * star w - c) * h

/-- The map `z ↦ 5 / 2 + 4 z` is injective. -/
theorem eq_of_affine_eq {a b : ℂ} (h : 5 / 2 + 4 * a = 5 / 2 + 4 * b) : a = b := by
  linear_combination h / 4

/-- The limaçon `s ↦ 5 / 2 + 4 (w + w ^ 2)`, `w = exp (2πis)`, as a closed curve in the plane with
the marks `0` and `1`. -/
noncomputable def doubledCurve : PlaneLoop ({0, 1} : Finset ℂ) where
  curve s := 5 / 2 + 4 * kinkedCurve.curve s
  velocity s := 4 * kinkedCurve.velocity s
  contDiff := contDiff_const.add (contDiff_const.mul kinkedCurve.contDiff)
  hasDerivAt s := ((kinkedCurve.hasDerivAt s).const_mul 4).const_add _
  velocity_ne_zero s := mul_ne_zero (by norm_num) (kinkedCurve.velocity_ne_zero s)
  periodic s := congrArg (fun z => 5 / 2 + 4 * z) (kinkedCurve.periodic s)
  notMem s := by
    have hw := norm_exp_two_pi_I_mul s
    have h2 : ∀ c : ℝ, 3 / 2 ≤ c → c ≤ 5 / 2 → 4 * kinkedCurve.curve s + c ≠ 0 := by
      intro c h0 h1 h
      have h3 := (limacon_eq (c := c) hw).symm.trans h
      have h4 := re_pos hw h0 h1
      rw [(mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 (Complex.exp_ne_zero _))] at h4
      exact lt_irrefl _ h4
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h2 (5 / 2) (by norm_num) le_rfl ?_,
      fun h => h2 (3 / 2) le_rfl (by norm_num) ?_⟩
    · push_cast
      linear_combination h
    · push_cast
      linear_combination h
  simple s hs t ht u hu hst hsu :=
    kinkedCurve.simple s hs t ht u hu (eq_of_affine_eq hst) (eq_of_affine_eq hsu)
  transverse s hs t ht hne hst := by
    have h := LinearIndependent.pair_iff.1 (kinkedCurve.transverse s hs t ht hne
      (eq_of_affine_eq hst))
    refine LinearIndependent.pair_iff.2 fun a b hab => h a b ?_
    simp only [Complex.real_smul] at hab ⊢
    linear_combination hab / 4
  finite := (kinkedCurve.finite.image fun z => 5 / 2 + 4 * z).subset
    fun x ⟨s, hs, t, ht, hne, hxs, hxt⟩ => ⟨_, ⟨s, hs, t, ht, hne, rfl,
      (eq_of_affine_eq (hxs.trans hxt.symm)).symm⟩, hxs⟩

/-- The doubled loop: the limaçon `s ↦ 5 / 2 + 4 (w + w ^ 2)`, `w = exp (2πis)`, in the plane with
the marks `0` and `1`.  It runs twice round both marks and has one crossing. -/
noncomputable def doubledLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) :=
  doubledCurve.toCurveDiagram

/-- The doubled loop has one crossing, at `-3 / 2`. -/
theorem cross_doubledLoop : doubledLoop.cross = {(-3 / 2 : ℂ)} := by
  have h : doubledLoop.cross = (fun z => 5 / 2 + 4 * z) '' kinkedLoop.cross := by
    rw [doubledLoop, kinkedLoop, PlaneLoop.cross_toCurveDiagram, PlaneLoop.cross_toCurveDiagram]
    ext x
    constructor
    · rintro ⟨s, hs, t, ht, hne, hxs, hxt⟩
      exact ⟨kinkedCurve.curve s, ⟨s, hs, t, ht, hne, rfl,
        (eq_of_affine_eq (hxs.trans hxt.symm)).symm⟩, hxs⟩
    · rintro ⟨_, ⟨s, hs, t, ht, hne, rfl, hzt⟩, rfl⟩
      exact ⟨s, hs, t, ht, hne, rfl, congrArg (fun z : ℂ => 5 / 2 + 4 * z) hzt⟩
  rw [h, cross_kinkedLoop, image_singleton]
  norm_num

/-- The doubled loop is a loop. -/
theorem isLoop_doubledLoop : doubledLoop.IsLoop := ⟨rfl, rfl⟩

/-- The coordinate of the point `exp (2πis)` of the circle. -/
theorem coe_exp_two_pi_mul (s : ℝ) :
    (Circle.exp (2 * Real.pi * s) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * s) := by
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The doubled loop winds twice round the mark `0`. -/
theorem exists_degree_doubledLoop (j : Fin doubledLoop.nL) :
    ∃ (κ : C(Circle, ℂ)) (h0 : ∀ z, κ z ≠ 0),
      (∀ s, κ (Circle.exp (2 * Real.pi * s)) = doubledLoop.path (.inr j) s) ∧
        Circle.degree (Disc.directionFrom 0 κ h0) = (2 : ℕ) := by
  let κ : C(Circle, ℂ) := ⟨fun z => 5 / 2 + 4 * (z + z ^ 2), by fun_prop⟩
  let g : C(Circle, ℂ) := ⟨fun z => 4 + 4 * star (z : ℂ) + (5 / 2 : ℝ) * star (z : ℂ) ^ 2,
    by fun_prop⟩
  have hg : ∀ z, 0 < (g z).re := fun z => re_pos z.norm_coe (by norm_num) le_rfl
  have hκ : ∀ z : Circle, κ z = 0 + (z : ℂ) ^ 2 * g z := fun z => by
    rw [zero_add]
    refine Eq.trans ?_ (limacon_eq z.norm_coe)
    change (5 / 2 + 4 * ((z : ℂ) + z ^ 2) : ℂ) = _
    push_cast
    ring
  have h0 : ∀ z, κ z ≠ 0 := fun z h => by
    rw [hκ, zero_add] at h
    have h1 := hg z
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 z.coe_ne_zero)] at h1
    exact lt_irrefl _ h1
  refine ⟨κ, h0, fun s => ?_, degree_directionFrom_eq hg hκ h0⟩
  change 5 / 2 + 4 * ((Circle.exp (2 * Real.pi * s) : ℂ) + Circle.exp (2 * Real.pi * s) ^ 2) = _
  rw [coe_exp_two_pi_mul]
  rfl

/-- The doubled loop is taut: no diagram homotopic to it is free of crossings, since a simple closed
curve winds at most once round a point. -/
theorem isTautDiagram_doubledLoop : doubledLoop.IsTautDiagram := by
  refine ⟨fun ⟨D', h, hlt⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [cross_doubledLoop, ncard_singleton, Nat.lt_one_iff] at hlt
    obtain ⟨κ, h0, hκ, hdeg⟩ := exists_degree_doubledLoop (0 : Fin 1)
    have h1 := natAbs_degree_le_one_of_homotopic h
      ((ncard_eq_zero D'.doublePoints_finite).1 hlt) (by simp) hκ h0
    rw [hdeg] at h1
    norm_num at h1
  · rcases c with i | j
    · exact i.elim0
    · obtain ⟨κ, h0, hκ, hdeg⟩ := exists_degree_doubledLoop j
      exact not_isTrivialComponent_of_degree_ne_zero (by simp) hκ h0 (by rw [hdeg]; norm_num) hc

/-- The doubled loop is freely homotopic, off the marks, to the circle of radius `2` about `0`, run
through twice. -/
theorem isPowerPath_doubledLoop :
    pairLoop.IsPowerPath 2 fun s => doubledLoop.path (.inr (0 : Fin 1)) s := by
  let w : ℝ → ℂ := fun s => Complex.exp (2 * Real.pi * Complex.I * s)
  have hw : ∀ s, ‖w s‖ = 1 := norm_exp_two_pi_I_mul
  have hwc : Continuous w := by fun_prop
  refine ⟨⟨rfl, rfl⟩, (0 : Fin 1), fun q => ((1 - q.1 : ℝ) : ℂ) *
    (5 / 2 + 4 * (w q.2 + w q.2 ^ 2)) + ((q.1 : ℝ) : ℂ) * (2 * w q.2 ^ 2), by fun_prop, fun s => ?_,
      fun s => ?_, fun t => ?_, fun q => ?_⟩
  · change _ = 5 / 2 + 4 * (w s + w s ^ 2)
    simp
  · change _ = 0 + 2 * Complex.exp (2 * Real.pi * Complex.I * ((2 : ℕ) * (s : ℝ) : ℝ))
    simp only [w, ← Complex.exp_nat_mul]
    simp
    ring_nf
  · have h : w (1 : unitInterval) = w (0 : unitInterval) := by simp [w]
    simp only [h]
  · -- the distance vector from a mark, divided by `w ^ 2`, has positive real part
    set t := (q.1 : ℝ)
    have ht : t ∈ Icc (0 : ℝ) 1 := q.1.2
    set v := w q.2
    have key : ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ((1 - t : ℝ) : ℂ) * (5 / 2 + 4 * (v + v ^ 2)) + (t : ℂ) * (2 * v ^ 2) ≠ m := by
      intro m h0 h1 h
      have e1 : v * star v = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
        simp
      have e2 := limacon_eq (c := 5 / 2 - m) (hw q.2)
      have e3 : v ^ 2 * (((1 - t : ℝ) : ℂ) * (4 + 4 * star v + ((5 / 2 - m : ℝ) : ℂ) * star v ^ 2) +
          (t : ℂ) * (2 - m * star v ^ 2)) = 0 := by
        push_cast at e2 h ⊢
        linear_combination h - (1 - t) * e2 - (t * m * (v * star v + 1)) * e1
      have e4 := congrArg Complex.re ((mul_eq_zero.1 e3).resolve_left
        (pow_ne_zero 2 (Complex.exp_ne_zero _)))
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at e4
      have e5 := re_pos (hw q.2) (c := 5 / 2 - m) (by linarith) (by linarith)
      have e6 : 1 ≤ (2 - m * star v ^ 2 : ℂ).re := by
        have := (Complex.re_le_norm (m * star v ^ 2)).trans_eq
          (by rw [norm_mul, norm_pow, norm_star, hw, one_pow, mul_one, Complex.norm_real,
            Real.norm_of_nonneg h0])
        rw [Complex.sub_re, Complex.re_ofNat]
        linarith
      rcases ht.2.lt_or_eq with h2 | h2
      · nlinarith [mul_pos (sub_pos.2 h2) e5, mul_nonneg ht.1 (zero_le_one.trans e6)]
      · rw [h2] at e4
        linarith
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using key 0 le_rfl zero_le_one, by simpa using key 1 zero_le_one le_rfl⟩

/-- The kinked loop is freely homotopic to the core loop: its kink is pulled tight. -/
theorem isPowerPath_kinkedLoop :
    coreLoop.IsPowerPath 1 fun s => kinkedLoop.path (.inr (0 : Fin 1)) s := by
  refine ⟨⟨rfl, rfl⟩, (0 : Fin 1), fun q => 1 + Complex.exp (2 * Real.pi * Complex.I * q.2) *
    (1 + 2 * (((1 - q.1) * Real.sin (2 * Real.pi * q.2) : ℝ) : ℂ) * Complex.I), by fun_prop,
      fun s => ?_, fun s => ?_, fun t => ?_, fun q => ?_⟩
  · refine Eq.trans ?_ (exp_add_exp_sq_eq s).symm
    simp
  · refine Eq.trans ?_ (path_coreLoop _ _).symm
    simp
  · simp
  · rw [Finset.mem_singleton, add_eq_left, mul_eq_zero, not_or]
    exact ⟨Complex.exp_ne_zero _, fun h =>
      one_ne_zero (α := ℝ) ((re_one_add_two_mul_I _).symm.trans (congrArg Complex.re h))⟩

end FurtherNotions.Bracelet
