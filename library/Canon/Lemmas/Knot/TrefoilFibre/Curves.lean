/-
Closed curves on the fibre of the trefoil and their displacement off it.
-/
import Canon.Lemmas.Knot.TrefoilFibre.Knot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Curves on the fibre of the trefoil

The weighted rotations `(e^{3it} z, e^{2it} w)` multiply `z² + w³` by `e^{6it}`, so for
`0 < t ≤ π / 6` they displace the interior of the surface off it.

For a cube root of unity `c`, a simple closed curve in the interior of the surface, a *cycle*, lies
over a segment on which `w / c` has the real part `-1/2`.  A further curve bounds a disc.

## Main definitions

* `TrefoilFibre.push`: the displacement.
* `TrefoilFibre.cycle`: the three cycles.
* `TrefoilFibre.disc`: a disc in the surface, and `TrefoilFibre.small`: its boundary circle.

## Main results

* `TrefoilFibre.contMDiff_push`, `TrefoilFibre.velocity_push_notMem`, `TrefoilFibre.push_notMem`:
  the displacement of a curve is smooth, starts in a direction that is not tangent to the surface,
  and leaves the surface.
* `TrefoilFibre.isEmbedded_cycle`, `TrefoilFibre.isEmbedded_small`: the curves are smooth, injective
  and immersed.
-/

open Set Module Function Metric
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open SeifertSurface.Hemisphere SeifertSurface.GreatCircleDisc
open Manifold.SaddleFlow (coord)

noncomputable section

namespace TrefoilFibre

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-! ### Displacement -/

/-- The rotations by positive angles at most `π / 6` displace the interior of the surface off
it. -/
theorem turn_notMem {p : ℂ × ℂ} (him : (poly p).im = 0) (hre : 0 < (poly p).re) {t : ℝ}
    (ht : t ∈ Ioc 0 (Real.pi / 6)) : turn t p ∉ fibre := by
  intro h
  have hp : poly p = ((poly p).re : ℂ) := Complex.ext rfl (by simp [him])
  have h1 := h.2.1
  have h2 := h.2.2
  rw [poly_turn, hp, mul_comm, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  rw [poly_turn, hp, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
  have h3 := (mul_eq_zero.1 h1).resolve_left hre.ne'
  rcases ht.2.lt_or_eq with hlt | heq
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith)).ne' h3
  · rw [show 6 * t = Real.pi by rw [heq]; ring, Real.cos_pi] at h2
    linarith

/-- The surface turned by the angle `t π / 6`. -/
def push (x : fibre) (t : ℝ) : S3 := toSphere (turn (t * (Real.pi / 6)) x) (norm_turn _ x.2.1)

theorem push_zero (x : fibre) : push x 0 = embed x :=
  Subtype.ext (congrArg coord (by simp [turn]))

theorem continuous_push (t : ℝ) : Continuous fun x => push x t :=
  (coord.continuous.comp (contDiff_turn.continuous.comp
    (continuous_const.prodMk continuous_subtype_val))).subtype_mk _

theorem push_notMem {x : fibre} (hx : 0 < (poly x).re) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    push x t ∉ range embed := by
  rintro ⟨y, hy⟩
  have hy' : (y : ℂ × ℂ) = turn (t * (Real.pi / 6)) x := coord.injective (congrArg Subtype.val hy)
  refine turn_notMem x.2.2.1 hx ⟨by have := ht.1; positivity, ?_⟩ (hy' ▸ y.2)
  nlinarith [ht.2, Real.pi_pos]

/-- A curve of the surface that is smooth in `ℂ²` is displaced smoothly. -/
theorem contMDiff_push {C : Circle → fibre}
    (hC : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℂ) ∞ fun z => (C z : ℂ × ℂ)) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun a : Circle × ℝ => push (C a.1) a.2 := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun a : Circle × ℝ =>
      a.2 * (Real.pi / 6) :=
    (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_snd
  have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × (ℂ × ℂ)) ∞ fun a : Circle × ℝ =>
      (a.2 * (Real.pi / 6), (C a.1 : ℂ × ℂ)) := h1.prodMk_space (hC.comp contMDiff_fst)
  exact ((coord.contDiff.comp contDiff_turn).contMDiff.comp h2).codRestrict_sphere _

/-- The displaced points leave the surface transversally. -/
theorem velocity_push_notMem {x : fibre} (hx : 0 < (poly x).re) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push x t) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∉
      range fun v => (mfderiv (𝓡∂ 2) (𝓡 3) embed x v : EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨v, hv⟩
  have hd : HasDerivAt (fun t : ℝ => turn (t * (Real.pi / 6)) x)
      ((Real.pi / 6) • (Complex.I • euler x)) 0 := by
    have h := (hasDerivAt_turn x (0 * (Real.pi / 6))).scomp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const (Real.pi / 6))
    simpa [turn, Function.comp_def] using h
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push x t) 0 :=
    (((coord.contDiff.comp ((contDiff_turn_left (x : ℂ × ℂ)).comp
      (contDiff_id.mul contDiff_const))).contMDiff.codRestrict_sphere _)
        0).mdifferentiableAt (by simp)
  have h1 := (mfderiv_coe_comp_curve (fun t => push x t) 0 hs).trans
    (coord.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
  have h2 : coord (dVal x v) = coord ((Real.pi / 6) • (Complex.I • euler x)) := by
    refine (mfderiv_coe_embed x v).symm.trans (Eq.trans ?_ h1)
    exact (congrArg (fun p : S3 => (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) p
      (mfderiv (𝓡∂ 2) (𝓡 3) embed x v) : E4)) (push_zero x)).symm.trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
        (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (push x 0) w : E4)) hv)
  have h3 : dVal x v ∈ LinearMap.ker (fderiv ℝ equations x : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ) := by
    rw [← range_dVal]
    exact ⟨_, rfl⟩
  rw [coord.injective h2, LinearMap.mem_ker, (hasFDerivAt_equations (x : ℂ × ℂ)).fderiv] at h3
  have h4 : (dPoly x ((Real.pi / 6) • (Complex.I • euler x))).im = 0 := congrArg Prod.snd h3
  rw [map_smul, dPoly_I_smul, dPoly_euler] at h4
  simp [Real.pi_ne_zero] at h4
  exact hx.ne' h4

/-! ### Embedded curves -/

/-- A curve of the surface that is smooth in `ℂ²` and has a differentiable left inverse there is
an embedded curve. -/
theorem isEmbedded_of_leftInverse {C : Circle → fibre}
    (hC : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℂ) ∞ fun z => (C z : ℂ × ℂ)) {Q : ℂ × ℂ → ℂ}
    (hQ : ∀ z, DifferentiableAt ℝ Q (C z)) (h : ∀ z, Q (C z) = z) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C ∧ Injective C ∧
      ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 2) C z) := by
  have hs : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C := fun z =>
    Manifold.DomainChart.contMDiffAt_of_comp_val charts (𝓡 1) C z (hC z)
  refine ⟨hs, fun z w hzw => Circle.ext (by rw [← h z, ← h w, hzw]), fun z u v huv => ?_⟩
  have h1 := ((hQ z).hasFDerivAt.hasMFDerivAt.comp (C z)
    ((Manifold.DomainChart.contMDiff_val charts (C z)).mdifferentiableAt
      (by simp)).hasMFDerivAt).comp z ((hs z).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show (Q ∘ Subtype.val) ∘ C = fun w : Circle => (w : ℂ) from funext h] at h1
  refine injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z ?_
  show mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) z u =
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) z v
  rw [h1.mfderiv]
  exact congrArg ((fderiv ℝ Q (C z)).comp (dVal (C z))) huv

/-! ### Square roots of unit numbers -/

/-- The square root with positive real part of the number `√(1 - y²) - i y`. -/
def halfAngle (y : ℝ) : ℂ := Complex.exp ((-(Real.arcsin y / 2) : ℝ) * Complex.I)

theorem norm_halfAngle (y : ℝ) : ‖halfAngle y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem halfAngle_sq {y : ℝ} (h : |y| ≤ 1) :
    halfAngle y ^ 2 = (Real.sqrt (1 - y ^ 2) : ℂ) - y * Complex.I := by
  rw [halfAngle, ← Complex.exp_nat_mul]
  have h1 : ((2 : ℕ) : ℂ) * ((-(Real.arcsin y / 2) : ℝ) * Complex.I) =
      (-Real.arcsin y : ℝ) * Complex.I := by push_cast; ring
  rw [h1]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arcsin]
    simp
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arcsin (abs_le.1 h).1 (abs_le.1 h).2]
    simp

theorem continuous_halfAngle : Continuous halfAngle := by
  have := Real.continuous_arcsin
  unfold halfAngle
  fun_prop

theorem contDiffAt_halfAngle {y : ℝ} (h : |y| < 1) : ContDiffAt ℝ ∞ halfAngle y := by
  have h1 : ContDiffAt ℝ ∞ Real.arcsin y :=
    Real.contDiffAt_arcsin (by linarith [(abs_lt.1 h).1]) (by linarith [(abs_lt.1 h).2])
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (h1.div_const 2).neg).mul
    contDiffAt_const).cexp

/-- The product of the square root for `y` with the conjugate of that for `y'` has positive real
part. -/
theorem re_halfAngle_mul_conj_pos {y y' : ℝ} (h : |y| < 1) :
    0 < (halfAngle y * conj (halfAngle y')).re := by
  have h1 : halfAngle y * conj (halfAngle y') =
      Complex.exp (((Real.arcsin y' - Real.arcsin y) / 2 : ℝ) * Complex.I) := by
    rw [halfAngle, halfAngle, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    push_cast
    ring
  rw [h1, Complex.exp_ofReal_mul_I_re]
  have h2 := Real.arcsin_lt_pi_div_two.2 (abs_lt.1 h).2
  have h3 := Real.neg_pi_div_two_lt_arcsin.2 (abs_lt.1 h).1
  have h4 := Real.arcsin_mem_Icc y'
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h4.1], by linarith [h4.2]⟩

theorem one_sub_sq_le_sqrt {y : ℝ} (h : |y| ≤ 1) : 1 - y ^ 2 ≤ Real.sqrt (1 - y ^ 2) := by
  have := (sq_le_one_iff_abs_le_one y).2 h
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])

/-! ### Points of the surface -/

/-- The point `(r σ, w)` with `σ² = √(1 - y²) - i y` lies in the interior of the surface. -/
theorem mem_fibre_of_eq {r y : ℝ} {w : ℂ} (hn : r ^ 2 + ‖w‖ ^ 2 = 1) (hy : |y| ≤ 1)
    (him : r ^ 2 * y = (w ^ 3).im) (hre : 0 < r ^ 2 * Real.sqrt (1 - y ^ 2) + (w ^ 3).re) :
    (r * halfAngle y, w) ∈ fibre ∧ 0 < (poly (r * halfAngle y, w)).re := by
  have hp : poly (r * halfAngle y, w) = (r ^ 2 * Real.sqrt (1 - y ^ 2) + (w ^ 3).re : ℝ) := by
    rw [poly, mul_pow, halfAngle_sq hy]
    apply Complex.ext
    · simp [← Complex.ofReal_pow]
    · simp [← Complex.ofReal_pow, him]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [norm_halfAngle] using hn
  · rw [hp, Complex.ofReal_im]
  · rw [hp, Complex.ofReal_re]
    exact hre.le
  · rwa [hp, Complex.ofReal_re]

/-! ### The cycles -/

/-- Half the square root of three. -/
def κ : ℝ := Real.sqrt 3 / 2

theorem κ_sq : κ ^ 2 = 3 / 4 := by
  rw [κ, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem κ_pos : 0 < κ := by unfold κ; positivity

theorem abs_κ_mul_im_lt (z : Circle) : |κ * (z : ℂ).im| < 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [← sq_lt_one_iff_abs_lt_one, mul_pow, κ_sq]
  nlinarith [sq_nonneg (z : ℂ).re]

/-- The cycle of the surface that avoids the direction `c`, a cube root of unity, of the second
coordinate, as a map of the plane. -/
def cycleMap (c v : ℂ) : ℂ × ℂ :=
  ((κ * v.re : ℝ) * halfAngle (κ * v.im), c * (-(1 / 2) + (κ * v.im : ℝ) * Complex.I))

theorem cycleMap_mem {c : ℂ} (hc : c ^ 3 = 1) (z : Circle) :
    cycleMap c z ∈ fibre ∧ 0 < (poly (cycleMap c z)).re := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  have hy := abs_κ_mul_im_lt z
  set y := κ * (z : ℂ).im with hy'
  have hr : (κ * (z : ℂ).re) ^ 2 = 3 / 4 - y ^ 2 := by
    rw [hy', mul_pow, mul_pow, κ_sq]
    linear_combination 3 / 4 * hz
  have hcn : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc three_ne_zero
  have hw : (c * (-(1 / 2) + (y : ℝ) * Complex.I)) ^ 3 =
      ⟨-(1 / 8) + 3 / 2 * y ^ 2, 3 / 4 * y - y ^ 3⟩ := by
    rw [mul_pow, hc, one_mul, Complex.mk_eq_add_mul_I]
    push_cast
    linear_combination (-(3 / 2) * (y : ℂ) ^ 2 + y ^ 3 * Complex.I) * Complex.I_sq
  refine mem_fibre_of_eq (y := y) (w := c * (-(1 / 2) + (y : ℝ) * Complex.I)) ?_ hy.le ?_ ?_
  · rw [hr, norm_mul, hcn, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  · rw [hr, hw]
    ring
  · rw [hr, hw]
    have h1 := one_sub_sq_le_sqrt hy.le
    have h2 : 0 ≤ 3 / 4 - y ^ 2 := hr ▸ sq_nonneg _
    show 0 < (3 / 4 - y ^ 2) * Real.sqrt (1 - y ^ 2) + (-(1 / 8) + 3 / 2 * y ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, sq_nonneg (y ^ 2 - 1 / 8)]

theorem contMDiff_cycleMap (c : ℂ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℂ) ∞ fun z : Circle => cycleMap c z := by
  intro z
  have hi : ContDiffAt ℝ ∞ (fun v : ℂ => κ * v.im) (z : ℂ) :=
    contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun v : ℂ => halfAngle (κ * v.im)) (z : ℂ) :=
    ContDiffAt.comp (g := halfAngle) (z : ℂ) (contDiffAt_halfAngle (abs_κ_mul_im_lt z)) hi
  have h2 : ContDiffAt ℝ ∞ (fun v : ℂ => ((κ * v.re : ℝ) : ℂ)) (z : ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ)
      (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt)
  have h3 : ContDiffAt ℝ ∞ (fun v : ℂ => c * (-(1 / 2) + (κ * v.im : ℝ) * Complex.I)) (z : ℂ) :=
    contDiffAt_const.mul (contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ) hi).mul contDiffAt_const))
  exact ContMDiffAt.comp (g := cycleMap c) (f := fun z : Circle => (z : ℂ)) z
    ((h2.mul h1).prodMk h3).contMDiffAt (contMDiff_coe_sphere (E := ℂ) (n := 1) z)

/-- The cycle of the surface that avoids the direction `c`, a cube root of unity, of the second
coordinate. -/
def cycle (c : ℂ) (hc : c ^ 3 = 1) : C(Circle, fibre) :=
  ⟨fun z => ⟨cycleMap c z, (cycleMap_mem hc z).1⟩, (contMDiff_cycleMap c).continuous.subtype_mk _⟩

theorem conj_mul_self_of_pow {c : ℂ} (hc : c ^ 3 = 1) : conj c * c = 1 := by
  rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hc three_ne_zero]
  norm_num

/-- The cycle is an embedded curve. -/
theorem isEmbedded_cycle (c : ℂ) (hc : c ^ 3 = 1) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (cycle c hc) ∧ Injective (cycle c hc) ∧
      ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 2) (cycle c hc) z) := by
  have hcc := conj_mul_self_of_pow hc
  have him : ∀ z : Circle, (conj c * (cycleMap c z).2).im = κ * (z : ℂ).im := fun z => by
    show (conj c * (c * (-(1 / 2) + (κ * (z : ℂ).im : ℝ) * Complex.I))).im = _
    rw [← mul_assoc, hcc, one_mul]
    simp
  refine isEmbedded_of_leftInverse (contMDiff_cycleMap c)
    (Q := fun p => (κ : ℂ)⁻¹ * ((p.1 * conj (halfAngle (conj c * p.2).im)).re +
      (conj c * p.2).im * Complex.I)) (fun z => ?_) fun z => ?_
  · have h0 : DifferentiableAt ℝ (fun p : ℂ × ℂ => (conj c * p.2).im) (cycleMap c z) :=
      Complex.imCLM.differentiableAt.comp _ (differentiableAt_snd.const_mul _)
    have h1 : DifferentiableAt ℝ (fun p : ℂ × ℂ => halfAngle (conj c * p.2).im) (cycleMap c z) :=
      DifferentiableAt.comp (g := halfAngle) _ ((contDiffAt_halfAngle
        (by rw [him]; exact abs_κ_mul_im_lt z)).differentiableAt (by simp)) h0
    have h2 : DifferentiableAt ℝ (fun p : ℂ × ℂ =>
        (p.1 * conj (halfAngle (conj c * p.2).im)).re) (cycleMap c z) :=
      Complex.reCLM.differentiableAt.comp _ (differentiableAt_fst.mul
        (Complex.conjCLE.differentiableAt.comp _ h1))
    exact ((Complex.ofRealCLM.differentiableAt.comp _ h2).add
      ((Complex.ofRealCLM.differentiableAt.comp _ h0).mul_const _)).const_mul _
  · have h1 : (cycleMap c z).1 * conj (halfAngle (κ * (z : ℂ).im)) = (κ * (z : ℂ).re : ℝ) := by
      show ((κ * (z : ℂ).re : ℝ) : ℂ) * halfAngle (κ * (z : ℂ).im) * _ = _
      rw [mul_assoc, Complex.mul_conj', norm_halfAngle]
      norm_num
    have hκ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 κ_pos.ne'
    show (κ : ℂ)⁻¹ * (((cycleMap c z).1 * conj (halfAngle (conj c * (cycleMap c z).2).im)).re +
      (conj c * (cycleMap c z).2).im * Complex.I) = z
    rw [him, h1, Complex.ofReal_re, inv_mul_eq_iff_eq_mul₀ hκ]
    conv_rhs => rw [← Complex.re_add_im (z : ℂ)]
    push_cast
    ring

/-! ### A small disc -/

/-- The squared absolute value of the first coordinate over the second coordinate `v / 2`. -/
def height (v : ℂ) : ℝ := 1 - ‖v / 2‖ ^ 2

/-- A disc in the surface, as a map of the plane: the part where the second coordinate has absolute
value at most `1 / 2` and the first has positive real part. -/
def discMap (v : ℂ) : ℂ × ℂ :=
  (Real.sqrt (height v) * halfAngle (((v / 2) ^ 3).im / height v), v / 2)

theorem le_height {v : ℂ} (hv : ‖v‖ ≤ 1) : 3 / 4 ≤ height v := by
  rw [height, norm_div, Complex.norm_ofNat]
  nlinarith [norm_nonneg v]

theorem norm_half_pow_le {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖(v / 2) ^ 3‖ ≤ 1 / 8 := by
  rw [norm_pow, norm_div, Complex.norm_ofNat, div_pow]
  have := pow_le_one₀ (n := 3) (norm_nonneg v) hv
  norm_num
  linarith

theorem abs_im_div_height_le {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |((v / 2) ^ 3).im / height v| ≤ 1 / 6 := by
  have h2 := (Complex.abs_im_le_norm ((v / 2) ^ 3)).trans (norm_half_pow_le hv)
  have h3 := le_height hv
  rw [abs_div, abs_of_pos (by linarith : 0 < height v), div_le_iff₀ (by linarith)]
  linarith

theorem discMap_mem {v : ℂ} (hv : ‖v‖ ≤ 1) :
    discMap v ∈ fibre ∧ 0 < (poly (discMap v)).re := by
  have h3 := le_height hv
  have hy := abs_im_div_height_le hv
  have hs : Real.sqrt (height v) ^ 2 = height v := Real.sq_sqrt (by linarith)
  refine mem_fibre_of_eq ?_ (hy.trans (by norm_num)) ?_ ?_
  · rw [hs, height]
    ring
  · rw [hs, mul_div_cancel₀ _ (by linarith : height v ≠ 0)]
  · rw [hs]
    set y := ((v / 2) ^ 3).im / height v
    have h4 := one_sub_sq_le_sqrt (hy.trans (by norm_num))
    have h5 : y ^ 2 ≤ (1 / 6) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    have h6 := (Complex.abs_re_le_norm ((v / 2) ^ 3)).trans (norm_half_pow_le hv)
    have h7 := (abs_le.1 h6).1
    nlinarith [mul_le_mul h3 (show 35 / 36 ≤ Real.sqrt (1 - y ^ 2) by linarith) (by norm_num)
      (by linarith)]

theorem contMDiff_discMap : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℂ) ∞ fun z : Circle => discMap z := by
  intro z
  have hz : ‖(z : ℂ)‖ ≤ 1 := (Circle.norm_coe z).le
  have h0 : height z ≠ 0 := by linarith [le_height hz]
  have hv : ContDiffAt ℝ ∞ (fun v : ℂ => v / 2) (z : ℂ) := contDiffAt_id.div_const 2
  have hh : ContDiffAt ℝ ∞ height (z : ℂ) := contDiffAt_const.sub (hv.norm_sq ℝ)
  have hy : ContDiffAt ℝ ∞ (fun v : ℂ => ((v / 2) ^ 3).im / height v) (z : ℂ) :=
    (Complex.imCLM.contDiff.contDiffAt.comp (z : ℂ) (hv.pow 3)).div hh h0
  have h1 : ContDiffAt ℝ ∞ (fun v : ℂ => halfAngle (((v / 2) ^ 3).im / height v)) (z : ℂ) :=
    ContDiffAt.comp (g := halfAngle) (z : ℂ)
      (contDiffAt_halfAngle ((abs_im_div_height_le hz).trans_lt (by norm_num))) hy
  have h2 : ContDiffAt ℝ ∞ (fun v : ℂ => (Real.sqrt (height v) : ℂ)) (z : ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ) (hh.sqrt h0)
  exact ContMDiffAt.comp (g := discMap) (f := fun z : Circle => (z : ℂ)) z
    ((h2.mul h1).prodMk hv).contMDiffAt (contMDiff_coe_sphere (E := ℂ) (n := 1) z)

/-- The disc in the surface. -/
def disc : C(closedBall (0 : ℂ) 1, fibre) :=
  ⟨fun v => ⟨discMap v, (discMap_mem (mem_closedBall_zero_iff.1 v.2)).1⟩, by
    have h0 : ∀ v : closedBall (0 : ℂ) 1, height v ≠ 0 := fun v => by
      linarith [le_height (mem_closedBall_zero_iff.1 v.2)]
    have h1 : Continuous fun v : closedBall (0 : ℂ) 1 => height v := by
      unfold height
      fun_prop
    have h2 := continuous_halfAngle
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact (Complex.continuous_ofReal.comp h1.sqrt).mul
      (h2.comp (Continuous.div (by fun_prop) h1 h0))⟩

/-- The boundary circle of the disc. -/
def small : C(Circle, fibre) :=
  disc.comp ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩

/-- The boundary circle of the disc is an embedded curve. -/
theorem isEmbedded_small : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ small ∧ Injective small ∧
    ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 2) small z) :=
  isEmbedded_of_leftInverse contMDiff_discMap (Q := fun p => 2 * p.2)
    (fun _ => differentiableAt_snd.const_mul 2) fun z => mul_div_cancel₀ (z : ℂ) two_ne_zero

end TrefoilFibre

end
