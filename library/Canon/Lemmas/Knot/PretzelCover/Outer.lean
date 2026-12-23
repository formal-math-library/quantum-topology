/-
The outer piece of the double cover of a pretzel knot.
-/
import Canon.Lemmas.Knot.PretzelCover.Band
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The product of the 2-sphere and the circle over the 3-sphere

The map `((ζ, s), (a, b)) ↦ outerPoint ζ s a b` is onto the 3-sphere and identifies exactly the
pairs exchanged by `(ζ, s, a, b) ↦ (ζ, -s, a, -b)`.  On the 2-sphere three discs lie about
equatorial points, with coordinates the longitude and the rescaled third coordinate.

## Main results

* `Knot.PretzelCover.outerMap_eq_iff`, `Knot.PretzelCover.exists_outerMap_eq`.
* `Knot.PretzelCover.discRadius_disc`, `Knot.PretzelCover.disc_discCoord`: the discs.
* `Knot.PretzelCover.discRadius_eq_one_of_lt`: they are disjoint.
-/

open Real Metric Set
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

/-- The 2-sphere, as pairs of a complex and a real coordinate. -/
def sphereTwo : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}

theorem isCompact_sphereTwo : IsCompact sphereTwo := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1)).subset fun q hq => ?_
  have h : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨by nlinarith [norm_nonneg q.1], (sq_le_one_iff_abs_le_one _).1 (by nlinarith)⟩

instance : CompactSpace sphereTwo := isCompact_iff_compactSpace.1 isCompact_sphereTwo

theorem circle_re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  linarith

/-- The covering map of the 3-sphere by the product. -/
def outerMap (x : sphereTwo × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨outerPoint x.1.1.1 x.1.1.2 (x.2 : ℂ).re (x.2 : ℂ).im,
    mem_sphere_zero_iff_norm.2 (norm_outerPoint x.1.2 (circle_re_sq_add_im_sq x.2))⟩

theorem continuous_outerPoint :
    Continuous fun x : ℂ × ℝ × ℝ × ℝ => outerPoint x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

theorem continuous_outerMap : Continuous outerMap := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_outerPoint.comp (f := fun x : sphereTwo × Circle =>
    (x.1.1.1, x.1.1.2, (x.2 : ℂ).re, (x.2 : ℂ).im)) (by fun_prop)

theorem outerPoint_eq_iff {ζ ζ' : ℂ} {s s' a a' b b' : ℝ} :
    outerPoint ζ s a b = outerPoint ζ' s' a' b' ↔
      ζ.re * √(1 - a ^ 2 / 4) = ζ'.re * √(1 - a' ^ 2 / 4) ∧
      ζ.im * √(1 - a ^ 2 / 4) = ζ'.im * √(1 - a' ^ 2 / 4) ∧ s * b = s' * b' ∧
      √(1 + 3 * s ^ 2) * a / 2 = √(1 + 3 * s' ^ 2) * a' / 2 := by
  refine ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h1, h2, h3⟩ => ?_⟩
  · simpa [outerPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  · simpa [outerPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  · simpa [outerPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  · simpa [outerPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  · simp [outerPoint, h0, h1, h2, h3]

/-- Two points have the same image exactly when they are equal or exchanged by the involution. -/
theorem outerPoint_eq_outerPoint {ζ ζ' : ℂ} {s s' a a' b b' : ℝ}
    (h : ‖ζ‖ ^ 2 + s ^ 2 = 1) (h' : ‖ζ'‖ ^ 2 + s' ^ 2 = 1) (hab : a ^ 2 + b ^ 2 = 1)
    (hab' : a' ^ 2 + b' ^ 2 = 1) :
    outerPoint ζ s a b = outerPoint ζ' s' a' b' ↔
      ζ = ζ' ∧ a = a' ∧ ((s = s' ∧ b = b') ∨ (s = -s' ∧ b = -b')) := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := outerPoint_eq_iff.1 e
    have hd : a ^ 2 * (1 + 3 * s ^ 2) = a' ^ 2 * (1 + 3 * s' ^ 2) := by
      have e3' : (√(1 + 3 * s ^ 2) * a) ^ 2 = (√(1 + 3 * s' ^ 2) * a') ^ 2 := by
        rw [show √(1 + 3 * s ^ 2) * a = √(1 + 3 * s' ^ 2) * a' by linarith]
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)] at e3'
      linarith
    have hm : s ^ 2 * (1 - a ^ 2) = s' ^ 2 * (1 - a' ^ 2) := by
      rw [show 1 - a ^ 2 = b ^ 2 by linarith, show 1 - a' ^ 2 = b' ^ 2 by linarith, ← mul_pow,
        ← mul_pow, e2]
    have key : ∀ S S' A A' : ℝ, 0 ≤ S → 0 ≤ A' → A' ≤ 1 → A ≤ 1 →
        A * (1 + 3 * S) = A' * (1 + 3 * S') → S * (1 - A) = S' * (1 - A') → ¬ S < S' := by
      intro S S' A A' hS hA' hA'1 hA1 hd hm hlt
      have hA : 0 ≤ A := by nlinarith
      rcases eq_or_lt_of_le hA with rfl | hApos
      · have : A' = 0 := by nlinarith
        subst this
        linarith
      have hlt' : A' < A := by nlinarith
      have : S * (1 - A) ≤ S * (1 - A') := mul_le_mul_of_nonneg_left (by linarith) hS
      have : S * (1 - A') < S' * (1 - A') ∨ A' = 1 := by
        rcases eq_or_lt_of_le hA'1 with h1 | h1
        · exact Or.inr h1
        · exact Or.inl (mul_lt_mul_of_pos_right hlt (by linarith))
      rcases this with h2 | h2
      · linarith
      · linarith
    have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    have ha' : a' ^ 2 ≤ 1 := by nlinarith [sq_nonneg b']
    have hS : s ^ 2 = s' ^ 2 := le_antisymm
      (not_lt.1 (key _ _ _ _ (sq_nonneg s') (sq_nonneg a) ha ha' hd.symm hm.symm))
      (not_lt.1 (key _ _ _ _ (sq_nonneg s) (sq_nonneg a') ha' ha hd hm))
    have hA : a = a' := by
      rw [hS] at e3
      exact mul_left_cancel₀ (ne_of_gt (sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + 3 * s' ^ 2)))
        (by linarith)
    subst hA
    have hq : √(1 - a ^ 2 / 4) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
    refine ⟨Complex.ext (mul_right_cancel₀ hq e0) (mul_right_cancel₀ hq e1), rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hS with rfl | rfl
    · rcases eq_or_ne s 0 with rfl | hs
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show b ^ 2 = b' ^ 2 by linarith) with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨neg_zero.symm, rfl⟩
      · exact Or.inl ⟨rfl, mul_left_cancel₀ hs e2⟩
    · rcases eq_or_ne s' 0 with rfl | hs
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show b ^ 2 = b' ^ 2 by linarith) with rfl | rfl
        · exact Or.inl ⟨neg_zero, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, by linarith [mul_left_cancel₀ hs (show s' * (-b) = s' * b' by linarith)]⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · exact outerPoint_eq_iff.2 ⟨rfl, rfl, by ring, by rw [neg_sq]⟩

/-- The involution of the product. -/
def outerFlip (x : sphereTwo × Circle) : sphereTwo × Circle :=
  (⟨(x.1.1.1, -x.1.1.2), by
    show ‖x.1.1.1‖ ^ 2 + (-x.1.1.2) ^ 2 = 1
    rw [neg_sq]
    exact x.1.2⟩, x.2⁻¹)

theorem outerMap_eq_iff (x y : sphereTwo × Circle) :
    outerMap x = outerMap y ↔ y = x ∨ y = outerFlip x := by
  rw [Subtype.ext_iff]
  refine (outerPoint_eq_outerPoint x.1.2 y.1.2 (circle_re_sq_add_im_sq _)
    (circle_re_sq_add_im_sq _)).trans ?_
  have hu : ∀ u v : Circle, u = v ↔ (u : ℂ).re = (v : ℂ).re ∧ (u : ℂ).im = (v : ℂ).im :=
    fun u v => Circle.ext_iff.trans Complex.ext_iff
  simp only [Prod.ext_iff, Subtype.ext_iff (p := (· ∈ sphereTwo)), outerFlip, hu, Circle.coe_inv_eq_conj,
    Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨hζ, ha, ⟨hs, hb⟩ | ⟨hs, hb⟩⟩
    · exact Or.inl ⟨⟨hζ.symm, hs.symm⟩, ha.symm, hb.symm⟩
    · exact Or.inr ⟨⟨hζ.symm, by linarith⟩, ha.symm, by linarith⟩
  · rintro (⟨⟨hζ, hs⟩, ha, hb⟩ | ⟨⟨hζ, hs⟩, ha, hb⟩)
    · exact ⟨hζ.symm, ha.symm, Or.inl ⟨hs.symm, hb.symm⟩⟩
    · exact ⟨hζ.symm, ha.symm, Or.inr ⟨by linarith, by linarith⟩⟩

/-- The product covers the whole 3-sphere. -/
theorem exists_outerMap_eq (X : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ x, outerMap x = X := by
  obtain ⟨v, hv⟩ := X
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hv, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] using h
  set D := v 3 ^ 2
  set M := v 2 ^ 2
  set B := 1 - 4 * D - 3 * M with hB
  set Q := √(B ^ 2 + 12 * M) with hQ
  have hQ2 : Q ^ 2 = B ^ 2 + 12 * M := sq_sqrt (by positivity)
  have hQB : |B| ≤ Q := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (v 2)])
  set S := (Q - B) / 6 with hS
  have hSeq : 3 * S ^ 2 + B * S - M = 0 := by
    rw [hS]
    linear_combination hQ2 / 12
  have hS0 : 0 ≤ S := by linarith [le_abs_self B]
  have hS1 : S ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hDM : D + M ≤ 1 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hD0 : 0 ≤ D := sq_nonneg _
    have hM0 : 0 ≤ M := sq_nonneg _
    nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < 3 * S + 3 + B by linarith)]
  set s := √S with hs
  have hs2 : s ^ 2 = S := sq_sqrt hS0
  set c := √(1 + 3 * S) with hc
  have hc2 : c ^ 2 = 1 + 3 * S := sq_sqrt (by linarith)
  have hc0 : 0 < c := sqrt_pos.2 (by linarith)
  set a := 2 * v 3 / c with ha
  have ha2 : a ^ 2 * (1 + 3 * S) = 4 * D := by
    rw [ha, div_pow, hc2, div_mul_cancel₀ _ (by linarith)]
    ring
  have hrel : S * (1 - a ^ 2) = M := by
    have h13 : (1 + 3 * S) ≠ 0 := by linarith
    apply mul_left_cancel₀ h13
    linear_combination hSeq - S * ha2 + S * hB
  obtain ⟨b, hb, hab⟩ : ∃ b, s * b = v 2 ∧ a ^ 2 + b ^ 2 = 1 := by
    rcases eq_or_ne S 0 with h0 | h0
    · have hM : v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
        show M = 0
        rw [← hrel, h0, zero_mul])
      have : a ^ 2 ≤ 1 := by
        rw [h0] at ha2
        have hB0 : 0 ≤ B := by
          by_contra hneg
          rw [abs_of_neg (not_le.1 hneg)] at hQB
          linarith
        have : M = 0 := by simp [M, hM]
        linarith
      exact ⟨√(1 - a ^ 2), by rw [hs, h0, sqrt_zero, zero_mul, hM],
        by rw [sq_sqrt (by linarith)]; ring⟩
    · have hspos : s ≠ 0 := fun h => h0 (by rw [← hs2, h]; ring)
      refine ⟨v 2 / s, mul_div_cancel₀ _ hspos, ?_⟩
      rw [show (v 2 / s) ^ 2 = 1 - a ^ 2 by
        rw [div_pow, hs2, div_eq_iff h0]
        show M = _
        linarith]
      ring
  set q := √(1 - a ^ 2 / 4) with hq
  have hqpos : 0 < q := sqrt_pos.2 (by nlinarith [sq_nonneg b])
  have hq2 : q ^ 2 = 1 - a ^ 2 / 4 := sq_sqrt (by nlinarith [sq_nonneg b])
  have hζ : ‖(⟨v 0 / q, v 1 / q⟩ : ℂ)‖ ^ 2 + s ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_mk, hs2]
    have hq0 : q ^ 2 ≠ 0 := pow_ne_zero _ hqpos.ne'
    have e1 : v 0 / q * (v 0 / q) + v 1 / q * (v 1 / q) = (v 0 ^ 2 + v 1 ^ 2) / q ^ 2 := by ring
    rw [e1, div_add' _ _ _ hq0, div_eq_iff hq0, one_mul, hq2]
    linear_combination hn + hrel + ha2 / 4
  refine ⟨(⟨(⟨v 0 / q, v 1 / q⟩, s), hζ⟩, ⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 ?_⟩), ?_⟩
  · rw [Complex.norm_eq_sqrt_sq_add_sq, hab, sqrt_one]
  · refine Subtype.ext ?_
    show outerPoint ⟨v 0 / q, v 1 / q⟩ s a b = v
    ext j
    fin_cases j
    · simp [outerPoint, ← hq, hqpos.ne']
    · simp [outerPoint, ← hq, hqpos.ne']
    · simp [outerPoint, hb]
    · simp [outerPoint, hs2, ← hc, ha]
      field_simp

/-! ### The three discs -/

/-- The centre of a disc, as a point of the circle. -/
def bandDirection (i : Fin 3) : Circle := Circle.exp (bandAngle i)

/-- The coordinate of the `i`-th disc. -/
def discCoord (σ : ℝ) (i : Fin 3) (q : ℂ × ℝ) : ℂ :=
  ⟨Complex.arg (q.1 * conj (bandDirection i : ℂ)), q.2 / σ⟩

/-- The norm of the coordinate of the `i`-th disc, cut off at one. -/
def discRadius (σ : ℝ) (i : Fin 3) (q : ℂ × ℝ) : ℝ :=
  min 1 √(arccos ((q.1 * conj (bandDirection i : ℂ)).re / ‖q.1‖) ^ 2 + (q.2 / σ) ^ 2)

/-- The point with a given coordinate in the `i`-th disc. -/
def disc (σ : ℝ) (i : Fin 3) (w : ℂ) : ℂ × ℝ := (discLongitude σ i w, σ * w.im)

theorem discRadius_nonneg (σ : ℝ) (i : Fin 3) (q : ℂ × ℝ) : 0 ≤ discRadius σ i q :=
  le_min one_pos.le (sqrt_nonneg _)

theorem discRadius_le_one (σ : ℝ) (i : Fin 3) (q : ℂ × ℝ) : discRadius σ i q ≤ 1 := min_le_left _ _

theorem norm_mul_conj_bandDirection (i : Fin 3) (z : ℂ) :
    ‖z * conj (bandDirection i : ℂ)‖ = ‖z‖ := by
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

theorem abs_arg_eq_arccos {z : ℂ} (hz : z ≠ 0) : arccos (z.re / ‖z‖) = |Complex.arg z| := by
  rw [← Complex.cos_arg hz, ← cos_abs, arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

theorem discRadius_eq_min {σ : ℝ} {i : Fin 3} {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    discRadius σ i q = min 1 ‖discCoord σ i q‖ := by
  have hne : q.1 * conj (bandDirection i : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul_conj_bandDirection, norm_ne_zero_iff]
    exact hq
  rw [discRadius, ← norm_mul_conj_bandDirection i q.1, abs_arg_eq_arccos hne, sq_abs,
    Complex.norm_eq_sqrt_sq_add_sq]
  rfl

section

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem discRadius_eq_one_of_fst_eq_zero {i : Fin 3} {q : ℂ × ℝ} (hq : q ∈ sphereTwo)
    (h : q.1 = 0) : discRadius σ i q = 1 := by
  have h1 : q.2 ^ 2 = 1 := by simpa [sphereTwo, h] using hq
  refine min_eq_left (one_le_sqrt.2 ?_)
  have : 1 ≤ (q.2 / σ) ^ 2 := by
    rw [div_pow, h1, one_le_div (by positivity)]
    nlinarith
  nlinarith [sq_nonneg (arccos ((q.1 * conj (bandDirection i : ℂ)).re / ‖q.1‖))]

theorem ne_zero_of_discRadius_lt_one {i : Fin 3} {q : ℂ × ℝ} (hq : q ∈ sphereTwo)
    (h : discRadius σ i q < 1) : q.1 ≠ 0 :=
  fun h0 => h.ne (discRadius_eq_one_of_fst_eq_zero hσ hσ1 hq h0)

theorem continuous_discRadius (i : Fin 3) :
    Continuous fun q : sphereTwo => discRadius σ i q := by
  rw [continuous_iff_continuousAt]
  intro q
  rcases eq_or_ne q.1.1 0 with h | h
  · have hσq : σ ^ 2 < q.1.2 ^ 2 := by
      have h1 : q.1.2 ^ 2 = 1 := by simpa [sphereTwo, h] using q.2
      nlinarith
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    have ho : IsOpen {x : sphereTwo | σ ^ 2 < x.1.2 ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hσq] with x hx
    refine (min_eq_left (one_le_sqrt.2 ?_)).symm
    have : 1 ≤ (x.1.2 / σ) ^ 2 := by
      rw [div_pow, one_le_div (by positivity)]
      exact le_of_lt hx
    nlinarith [sq_nonneg (arccos ((x.1.1 * conj (bandDirection i : ℂ)).re / ‖x.1.1‖))]
  · refine continuousAt_const.inf (ContinuousAt.sqrt (ContinuousAt.add ?_ ?_))
    · refine (continuous_arccos.continuousAt.comp (f := fun x : sphereTwo =>
        (x.1.1 * conj (bandDirection i : ℂ)).re / ‖x.1.1‖) ?_).pow 2
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (norm_ne_zero_iff.2 h)
    · fun_prop

theorem norm_discCoord {i : Fin 3} {q : ℂ × ℝ} (hq : q ∈ sphereTwo) (h : discRadius σ i q < 1) :
    ‖discCoord σ i q‖ = discRadius σ i q := by
  have hne := ne_zero_of_discRadius_lt_one hσ hσ1 hq h
  rw [discRadius_eq_min hne] at h ⊢
  exact (min_eq_right (le_of_lt ((min_lt_iff.1 h).resolve_left (lt_irrefl _)))).symm

omit hσ1 in
theorem disc_discCoord {i : Fin 3} {q : ℂ × ℝ} (hq : q ∈ sphereTwo) : disc σ i (discCoord σ i q) = q := by
  refine Prod.ext ?_ (by simp [disc, discCoord, mul_div_cancel₀ _ hσ.ne'])
  have hsq : √(1 - (σ * (discCoord σ i q).im) ^ 2) = ‖q.1‖ := by
    rw [show σ * (discCoord σ i q).im = q.2 from mul_div_cancel₀ _ hσ.ne',
      show 1 - q.2 ^ 2 = ‖q.1‖ ^ 2 by have h' : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq; linarith,
      sqrt_sq (norm_nonneg _)]
  show (√(1 - (σ * (discCoord σ i q).im) ^ 2) : ℂ) *
    Circle.exp (bandAngle i + (discCoord σ i q).re) = q.1
  rw [hsq, Circle.exp_add, Circle.coe_mul, show (discCoord σ i q).re =
    Complex.arg (q.1 * conj (bandDirection i : ℂ)) from rfl, ← bandDirection,
    ← norm_mul_conj_bandDirection i q.1,
    Circle.coe_exp (Complex.arg (q.1 * conj (bandDirection i : ℂ))), mul_left_comm,
    Complex.norm_mul_exp_arg_mul_I, ← Circle.coe_inv_eq_conj, mul_left_comm, ← Circle.coe_mul,
    mul_inv_cancel, Circle.coe_one, mul_one]

theorem abs_mul_im_lt_one {w : ℂ} (hw : ‖w‖ ≤ 1) : |σ * w.im| < 1 := by
  rw [abs_mul, abs_of_pos hσ]
  calc σ * |w.im| ≤ σ * 1 :=
        mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm w).trans hw) hσ.le
    _ < 1 := by linarith

theorem disc_mem_sphereTwo (i : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) : disc σ i w ∈ sphereTwo :=
  sq_discLongitude ((sq_le_one_iff_abs_le_one _).2 (abs_mul_im_lt_one hσ hσ1 hw).le)

theorem fst_disc_ne_zero (i : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) : (disc σ i w).1 ≠ 0 := by
  have h := abs_mul_im_lt_one hσ hσ1 hw
  have h' : (σ * w.im) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_pos.2 (by linarith)).ne') (Circle.coe_ne_zero _)

theorem discCoord_disc (i : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) : discCoord σ i (disc σ i w) = w := by
  have h' : (σ * w.im) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_mul_im_lt_one hσ hσ1 hw)
  have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
  refine Complex.ext ?_ (by simp [discCoord, disc, hσ.ne'])
  show Complex.arg ((√(1 - (σ * w.im) ^ 2) : ℂ) * (Circle.exp (bandAngle i + w.re) : ℂ) *
    conj (bandDirection i : ℂ)) = w.re
  rw [mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, bandDirection, ← Circle.exp_neg,
    ← Circle.exp_add, Complex.arg_real_mul _ (sqrt_pos.2 (by linarith)),
    show bandAngle i + w.re + -bandAngle i = w.re by ring]
  refine Circle.arg_exp ?_ ?_
  · linarith [(abs_le.1 hre).1, pi_gt_three]
  · linarith [(abs_le.1 hre).2, pi_gt_three]

theorem discRadius_disc (i : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    discRadius σ i (disc σ i w) = ‖w‖ := by
  rw [discRadius_eq_min (fst_disc_ne_zero hσ hσ1 i hw), discCoord_disc hσ hσ1 i hw,
    min_eq_right hw]

theorem disc_injective (i : Fin 3) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : disc σ i w = disc σ i w') : w = w' := by
  rw [← discCoord_disc hσ hσ1 i hw, h, discCoord_disc hσ hσ1 i hw']

/-- The discs are disjoint. -/
theorem discRadius_eq_one_of_lt {i j : Fin 3} (hij : i ≠ j) {q : ℂ × ℝ} (hq : q ∈ sphereTwo)
    (h : discRadius σ i q < 1) : discRadius σ j q = 1 := by
  by_contra hne
  have hj : discRadius σ j q < 1 := lt_of_le_of_ne (discRadius_le_one _ _ _) hne
  have hq0 := ne_zero_of_discRadius_lt_one hσ hσ1 hq h
  set x := discCoord σ i q
  set y := discCoord σ j q
  have hx : |x.re| < 1 := (Complex.abs_re_le_norm x).trans_lt (norm_discCoord hσ hσ1 hq h ▸ h)
  have hy : |y.re| < 1 := (Complex.abs_re_le_norm y).trans_lt (norm_discCoord hσ hσ1 hq hj ▸ hj)
  have him : x.im = y.im := rfl
  have e : disc σ i x = disc σ j y :=
    (disc_discCoord hσ hq).trans (disc_discCoord hσ hq).symm
  have e1 : discLongitude σ i x = discLongitude σ j y := congrArg Prod.fst e
  have hne0 : (√(1 - (σ * x.im) ^ 2) : ℂ) ≠ 0 := by
    intro h0
    refine fst_disc_ne_zero hσ hσ1 i (norm_discCoord hσ hσ1 hq h ▸ h.le) ?_
    show discLongitude σ i x = 0
    rw [discLongitude, h0, zero_mul]
  simp only [discLongitude, ← him] at e1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (mul_left_cancel₀ hne0 e1))
  have hd : x.re - y.re = 2 * π / 3 * ((3 * m : ℤ) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) := by
    simp only [bandAngle] at hm
    push_cast
    linarith
  set n : ℤ := (3 * m : ℤ) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)
  have hn : n ≠ 0 := by
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    omega
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : |x.re - y.re| < 2 := (abs_sub _ _).trans_lt (by linarith)
  rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 3)] at h2
  nlinarith [pi_gt_three]

theorem discRadius_eq_zero_iff (i : Fin 3) {q : ℂ × ℝ} (hq : q ∈ sphereTwo) :
    discRadius σ i q = 0 ↔ q = disc σ i 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, discRadius_disc hσ hσ1 i (by simp), norm_zero]⟩
  have h1 : discRadius σ i q < 1 := h.trans_lt one_pos
  have h0 : discCoord σ i q = 0 := norm_eq_zero.1 ((norm_discCoord hσ hσ1 hq h1).trans h)
  rw [← h0, disc_discCoord hσ hq]

theorem continuousAt_discCoord (i : Fin 3) {q : sphereTwo} (h : discRadius σ i q < 1) :
    ContinuousAt (fun x : sphereTwo => discCoord σ i x) q := by
  have hq0 := ne_zero_of_discRadius_lt_one hσ hσ1 q.2 h
  have hre : |(discCoord σ i q).re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt (norm_discCoord hσ hσ1 q.2 h ▸ h)
  have hslit : q.1.1 * conj (bandDirection i : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun hpi => ?_, mul_ne_zero hq0 ?_⟩
    · have : |Complex.arg (q.1.1 * conj (bandDirection i : ℂ))| < 1 := hre
      rw [hpi, abs_of_pos pi_pos] at this
      linarith [pi_gt_three]
    · simp
  refine (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (f := fun x : sphereTwo =>
    (Complex.arg (x.1.1 * conj (bandDirection i : ℂ)), x.1.2 / σ)) ?_).congr
    (Filter.Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuousAt_arg hslit).comp (f := fun x : sphereTwo =>
      x.1.1 * conj (bandDirection i : ℂ)) (by fun_prop)).prodMk (by fun_prop)
  · rfl

theorem continuous_disc_subtype (i : Fin 3) :
    Continuous fun w : closedBall (0 : ℂ) 1 =>
      (⟨disc σ i w, disc_mem_sphereTwo hσ hσ1 i (mem_closedBall_zero_iff.1 w.2)⟩ : sphereTwo) := by
  refine Continuous.subtype_mk ?_ _
  unfold disc discLongitude
  fun_prop

end

theorem discRadius_conj (σ : ℝ) (i : Fin 3) (q : ℂ × ℝ) :
    discRadius σ i (q.1, -q.2) = discRadius σ i q := by
  simp [discRadius, neg_div]

theorem discCoord_conj (σ : ℝ) (i : Fin 3) (q : ℂ × ℝ) :
    discCoord σ i (q.1, -q.2) = conj (discCoord σ i q) := by
  simp [discCoord, neg_div, Complex.ext_iff]

theorem disc_conj (σ : ℝ) (i : Fin 3) (w : ℂ) :
    disc σ i (conj w) = ((disc σ i w).1, -(disc σ i w).2) := by
  simp [disc, discLongitude]

end Knot.PretzelCover
