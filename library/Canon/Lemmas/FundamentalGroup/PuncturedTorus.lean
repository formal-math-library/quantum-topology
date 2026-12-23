/-
The fundamental group of the punctured torus: free on the two coordinate circles, with the
boundary circle as their commutator.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.HoledTorus
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Canon.Lemmas.FundamentalGroup.PuncturedTorus.Basic

/-!
# The fundamental group of the punctured torus

On the torus `Circle × Circle` use the coordinates `x`, `y`, the tangents of the half angles of
the two factors (`Circle.ofTan`, `Circle.tanHalf`); they are defined off the two coordinate
circles through `(-1, -1)` and centred at the point `(1, 1)`.  The punctured torus
`FundamentalGroup.puncturedTorus` is the torus minus the open disc `x² + y² < 1`.

Its fundamental group is free on the classes of the two coordinate circles through `(-1, -1)`,
and the boundary circle `x² + y² = 1` is, up to conjugation, a commutator of the two generators:
with `c 0` the inverse of the class of the second coordinate circle and `c 1` the class of the
first one, the element `c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹` represents the boundary circle run
clockwise in the coordinates `(x, y)`, that is, with the punctured torus on its left.

The proof cuts the punctured torus along the two coordinate circles through `(1, 1)`.  The rest
is simply connected (it is pushed to the point `(-1, -1)` by `Circle.straighten`), the two
circles have simply connected neighbourhoods (the parts where the real part of one coordinate is
larger than `1/3`), and `FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ` gives an
isomorphism to the free group together with the function that counts the crossings of a path
with the two circles.  The crossings of the coordinate circles and of the boundary circle are
then read off from explicit subdivisions.

## Main definitions and results

* `Circle.ofTan`, `Circle.tanHalf`: the point of the circle with a given tangent of the half
  angle, and back.
* `FundamentalGroup.puncturedTorus`: the torus minus the open disc `x² + y² < 1`.
* `FundamentalGroup.puncturedTorusBoundary`: its boundary circle, run clockwise.
* `FundamentalGroup.exists_cocycle_puncturedTorus`: the isomorphism of the fundamental group with
  the free group on two generators, and its crossing function.
* `FundamentalGroup.exists_freeGroupBasis_puncturedTorus`: the free basis and the commutator.
-/

open Set MulOpposite unitInterval

namespace Circle

/-- The point of the unit circle whose half angle has tangent `x`:
`((1 - x²) + 2 x i) / (1 + x²)`. -/
noncomputable def ofTan (x : ℝ) : Circle :=
  ⟨⟨(1 - x ^ 2) / (1 + x ^ 2), 2 * x / (1 + x ^ 2)⟩, by
    have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    field_simp
    ring⟩

/-- The real part of `ofTan x` is `(1 - x ^ 2) / (1 + x ^ 2)`. -/
theorem re_ofTan (x : ℝ) : ((ofTan x : Circle) : ℂ).re = (1 - x ^ 2) / (1 + x ^ 2) := rfl

/-- The imaginary part of `ofTan x` is `2 * x / (1 + x ^ 2)`. -/
theorem im_ofTan (x : ℝ) : ((ofTan x : Circle) : ℂ).im = 2 * x / (1 + x ^ 2) := rfl

/-- The map `ofTan` from the real line to the circle is continuous. -/
theorem continuous_ofTan : Continuous ofTan := by
  refine Continuous.subtype_mk ?_ _
  have h : ∀ x : ℝ, (1 + x ^ 2) ≠ 0 := fun x => by positivity
  have hf : Continuous fun x : ℝ => (1 - x ^ 2) / (1 + x ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2).div (by fun_prop) h
  have hg : Continuous fun x : ℝ => 2 * x / (1 + x ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ => 2 * x).div (by fun_prop) h
  have h2 : Continuous fun x : ℝ =>
      (((1 - x ^ 2) / (1 + x ^ 2) : ℝ) : ℂ) + ((2 * x / (1 + x ^ 2) : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  refine h2.congr fun x => ?_
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- The tangent of the half angle of a point of the circle other than `-1`:
`Im a / (1 + Re a)`. -/
noncomputable def tanHalf (a : Circle) : ℝ := (a : ℂ).im / (1 + (a : ℂ).re)

/-- The squares of the real part and of the imaginary part of a point of the unit circle add up to
`1`. -/
theorem re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  nlinarith

/-- A point `a` of the circle with real part larger than `-1` is the point `ofTan (tanHalf a)`. -/
theorem ofTan_tanHalf {a : Circle} (ha : -1 < (a : ℂ).re) : ofTan (tanHalf a) = a := by
  have h := re_sq_add_im_sq a
  have h1 : (0 : ℝ) < 1 + (a : ℂ).re := by linarith
  apply Circle.ext
  apply Complex.ext
  · rw [re_ofTan, tanHalf]
    field_simp
    nlinarith
  · rw [im_ofTan, tanHalf]
    field_simp
    rw [show (1 + (a : ℂ).re) ^ 2 + (a : ℂ).im ^ 2 = 2 * (1 + (a : ℂ).re) by nlinarith]
    ring

/-- The function `tanHalf` is continuous on the set of the points of the circle with real part
larger than `-1`. -/
theorem continuousOn_tanHalf : ContinuousOn tanHalf {a | -1 < (a : ℂ).re} := by
  intro a ha
  have h1 : (1 + (a : ℂ).re) ≠ 0 := by
    have : -1 < (a : ℂ).re := ha
    linarith
  have h2 : ContinuousAt (fun a : Circle => (a : ℂ).im) a := by fun_prop
  have h3 : ContinuousAt (fun a : Circle => 1 + (a : ℂ).re) a := by fun_prop
  exact (h2.div h3 h1).continuousWithinAt

/-- The square of the tangent of the half angle, in terms of the real part. -/
theorem tanHalf_sq {a : Circle} (ha : -1 < (a : ℂ).re) :
    tanHalf a ^ 2 = (1 - (a : ℂ).re) / (1 + (a : ℂ).re) := by
  have h := re_sq_add_im_sq a
  have h1 : (0 : ℝ) < 1 + (a : ℂ).re := by linarith
  rw [tanHalf]
  field_simp
  nlinarith

/-- The real part of a point of the unit circle lies between `-1` and `1`. -/
theorem re_mem_Icc (a : Circle) : (a : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
  have h := re_sq_add_im_sq a
  constructor <;> nlinarith [sq_nonneg (a : ℂ).im]

end Circle

namespace FundamentalGroup

/-- The torus `Circle × Circle` minus the open disc `x² + y² < 1` around `(1, 1)`, in the
coordinates `x`, `y` given by the tangents of the half angles of the two factors: the points
`(a, b)` with `(1 + 3 Re a) (1 + 3 Re b) ≤ 4`. -/
def puncturedTorus : Set (Circle × Circle) :=
  {p | (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4}

/-- The point `(ofTan x, ofTan y)` of the torus lies in the punctured torus exactly when `1 ≤ x ^ 2
+ y ^ 2`. -/
theorem ofTan_mem_puncturedTorus_iff (x y : ℝ) :
    (Circle.ofTan x, Circle.ofTan y) ∈ puncturedTorus ↔ 1 ≤ x ^ 2 + y ^ 2 := by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hy : (0 : ℝ) < 1 + y ^ 2 := by positivity
  show (1 + 3 * ((1 - x ^ 2) / (1 + x ^ 2))) * (1 + 3 * ((1 - y ^ 2) / (1 + y ^ 2))) ≤ 4 ↔ _
  have h : (1 + 3 * ((1 - x ^ 2) / (1 + x ^ 2))) * (1 + 3 * ((1 - y ^ 2) / (1 + y ^ 2))) - 4 =
      12 * (1 - (x ^ 2 + y ^ 2)) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  constructor
  · intro h1
    have h2 : 12 * (1 - (x ^ 2 + y ^ 2)) / ((1 + x ^ 2) * (1 + y ^ 2)) ≤ 0 := by linarith
    rw [div_le_iff₀ hpos] at h2
    linarith
  · intro h1
    have h2 : 12 * (1 - (x ^ 2 + y ^ 2)) / ((1 + x ^ 2) * (1 + y ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    linarith

/-- The punctured torus contains with each point the points whose two coordinates have smaller
real parts. -/
theorem mem_puncturedTorus_of_le {p q : Circle × Circle} (hp : p ∈ puncturedTorus)
    (h1 : (q.1 : ℂ).re ≤ (p.1 : ℂ).re) (h2 : (q.2 : ℂ).re ≤ (p.2 : ℂ).re) :
    q ∈ puncturedTorus := by
  have hp' : (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4 := hp
  show (1 + 3 * (q.1 : ℂ).re) * (1 + 3 * (q.2 : ℂ).re) ≤ 4
  have a1 := Circle.re_mem_Icc q.1
  have a2 := Circle.re_mem_Icc q.2
  have b1 := Circle.re_mem_Icc p.1
  have b2 := Circle.re_mem_Icc p.2
  rcases le_or_gt 0 (1 + 3 * (q.1 : ℂ).re) with c1 | c1
  · rcases le_or_gt 0 (1 + 3 * (q.2 : ℂ).re) with c2 | c2
    · nlinarith [mul_le_mul (show 1 + 3 * (q.1 : ℂ).re ≤ 1 + 3 * (p.1 : ℂ).re by linarith)
        (show 1 + 3 * (q.2 : ℂ).re ≤ 1 + 3 * (p.2 : ℂ).re by linarith) c2 (by linarith)]
    · nlinarith [mul_nonneg c1 (show (0 : ℝ) ≤ -(1 + 3 * (q.2 : ℂ).re) by linarith)]
  · rcases le_or_gt 0 (1 + 3 * (q.2 : ℂ).re) with c2 | c2
    · nlinarith [mul_nonneg c2 (show (0 : ℝ) ≤ -(1 + 3 * (q.1 : ℂ).re) by linarith)]
    · nlinarith [a1.1, a2.1, mul_nonneg (show (0 : ℝ) ≤ (q.1 : ℂ).re + 1 by linarith [a1.1])
        (show (0 : ℝ) ≤ (q.2 : ℂ).re + 1 by linarith [a2.1])]

namespace PuncturedTorus

/-- The punctured torus cut along the two coordinate circles through `(1, 1)`. -/
def cutRegion : Set (Circle × Circle) :=
  {p | p ∈ puncturedTorus ∧ p.1 ≠ 1 ∧ p.2 ≠ 1}

/-- The part of the punctured torus near the coordinate circle `a = 1`: the points `(a, b)` with
`Re a > 1/3`, and with `Im a` in the set `s`. -/
def sheetFst (s : Set ℝ) : Set (Circle × Circle) :=
  {p | p ∈ puncturedTorus ∧ 1 / 3 < (p.1 : ℂ).re ∧ (p.1 : ℂ).im ∈ s}

/-- The part of the punctured torus near the coordinate circle `b = 1`. -/
def sheetSnd (s : Set ℝ) : Set (Circle × Circle) :=
  {p | p ∈ puncturedTorus ∧ 1 / 3 < (p.2 : ℂ).re ∧ (p.2 : ℂ).im ∈ s}

/-- The exchange of the two factors of the torus preserves the punctured torus. -/
theorem swap_mem_puncturedTorus_iff (p : Circle × Circle) :
    p.swap ∈ puncturedTorus ↔ p ∈ puncturedTorus := by
  show (1 + 3 * (p.2 : ℂ).re) * (1 + 3 * (p.1 : ℂ).re) ≤ 4 ↔
    (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4
  rw [mul_comm]

/-- The set `sheetSnd s` is the preimage of `sheetFst s` under the exchange of the two factors of
the torus. -/
theorem sheetSnd_eq (s : Set ℝ) :
    sheetSnd s = (Homeomorph.prodComm Circle Circle) ⁻¹' sheetFst s := by
  ext p
  show _ ↔ p.swap ∈ puncturedTorus ∧ _
  rw [swap_mem_puncturedTorus_iff]
  rfl

/-- The real part of the point `Circle.exp Real.pi` is `-1`. -/
theorem re_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ).re = -1 := by
  rw [Circle.re_exp, Real.cos_pi]

/-- The second coordinate of a point of `sheetFst s` has real part smaller than `1/3`. -/
theorem snd_ne_one_of_mem_sheetFst {s : Set ℝ} {p : Circle × Circle} (hp : p ∈ sheetFst s) :
    (p.2 : ℂ).re < 1 / 3 := by
  obtain ⟨h1, h2, -⟩ := hp
  have h1' : (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4 := h1
  by_contra h
  have h3 := not_lt.1 h
  nlinarith

/-- The set `cutRegion` is simply connected. -/
theorem isSimplyConnected_cutRegion : IsSimplyConnected cutRegion := by
  refine isSimplyConnected_of_deformation
    (fun q => (Circle.straighten (1 - q.1) q.2.1, Circle.straighten (1 - q.1) q.2.2)) ?_ ?_ ?_
    (x₀ := (Circle.exp Real.pi, Circle.exp Real.pi)) ?_ ?_
  · refine ContinuousOn.prodMk ?_ ?_
    · refine Circle.continuousOn_straighten.comp
        (f := fun q : ℝ × Circle × Circle => (1 - q.1, q.2.1)) (by fun_prop) ?_
      rintro ⟨t, p⟩ ⟨-, hp⟩
      exact hp.2.1
    · refine Circle.continuousOn_straighten.comp
        (f := fun q : ℝ × Circle × Circle => (1 - q.1, q.2.2)) (by fun_prop) ?_
      rintro ⟨t, p⟩ ⟨-, hp⟩
      exact hp.2.2
  · rintro t ⟨ht0, ht1⟩ p ⟨hp, h1, h2⟩
    have a0 : (0 : ℝ) ≤ 1 - t := by linarith
    have a1 : (1 : ℝ) - t ≤ 1 := by linarith
    exact ⟨mem_puncturedTorus_of_le hp (Circle.re_straighten_le a0 a1 _)
      (Circle.re_straighten_le a0 a1 _), Circle.straighten_ne_one a0 a1 h1,
      Circle.straighten_ne_one a0 a1 h2⟩
  · rintro p -
    simp [Circle.straighten_one]
  · refine ⟨?_, Circle.exp_pi_ne_one, Circle.exp_pi_ne_one⟩
    show (1 + 3 * ((Circle.exp Real.pi : Circle) : ℂ).re) *
      (1 + 3 * ((Circle.exp Real.pi : Circle) : ℂ).re) ≤ 4
    rw [re_exp_pi]
    norm_num
  · rintro p -
    simp [Circle.straighten_zero]

/-- The square of the tangent of the half angle of a point of the circle with real part larger than
`1/3` is smaller than `1/2`. -/
theorem tanHalf_sq_lt {a : Circle} (ha : 1 / 3 < (a : ℂ).re) : Circle.tanHalf a ^ 2 < 1 / 2 := by
  rw [Circle.tanHalf_sq (by linarith), div_lt_iff₀ (by linarith)]
  linarith

/-- The real part of `ofTan x` is larger than `1/3` when `x ^ 2 < 1/2`. -/
theorem re_ofTan_gt {x : ℝ} (hx : x ^ 2 < 1 / 2) : 1 / 3 < ((Circle.ofTan x : Circle) : ℂ).re := by
  rw [Circle.re_ofTan, lt_div_iff₀ (by positivity)]
  linarith

/-- The part `Re a > 1/3`, `Im a ∈ s` of the punctured torus is simply connected, when the set of
the points of the arc `Re a > 1/3` with imaginary part in `s` is star-shaped about a point
`ofTan x₀` in the coordinate given by the tangent of the half angle. -/
theorem isSimplyConnected_sheetFst {s : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ^ 2 < 1 / 2)
    (hx₀s : ((Circle.ofTan x₀ : Circle) : ℂ).im ∈ s)
    (hs : ∀ x τ : ℝ, 0 ≤ τ → τ ≤ 1 → ((Circle.ofTan x : Circle) : ℂ).im ∈ s →
      ((Circle.ofTan ((1 - τ) * x + τ * x₀) : Circle) : ℂ).im ∈ s) :
    IsSimplyConnected (sheetFst s) := by
  refine isSimplyConnected_of_deformation
    (fun q => (Circle.ofTan ((1 - max 0 (2 * q.1 - 1)) * Circle.tanHalf q.2.1 +
        max 0 (2 * q.1 - 1) * x₀),
      Circle.straighten (1 - min 1 (2 * q.1)) q.2.2)) ?_ ?_ ?_
    (x₀ := (Circle.ofTan x₀, Circle.exp Real.pi)) ?_ ?_
  · refine ContinuousOn.prodMk ?_ ?_
    · refine Circle.continuous_ofTan.comp_continuousOn ?_
      have h1 : ContinuousOn (fun q : ℝ × Circle × Circle => Circle.tanHalf q.2.1)
          (Icc (0 : ℝ) 1 ×ˢ sheetFst s) := by
        refine Circle.continuousOn_tanHalf.comp (by fun_prop) ?_
        rintro ⟨t, p⟩ ⟨-, hp⟩
        have := hp.2.1
        show -1 < (p.1 : ℂ).re
        linarith
      exact ((by fun_prop : Continuous fun q : ℝ × Circle × Circle =>
          1 - max 0 (2 * q.1 - 1)).continuousOn.mul h1).add
        (by fun_prop : Continuous fun q : ℝ × Circle × Circle =>
          max 0 (2 * q.1 - 1) * x₀).continuousOn
    · refine Circle.continuousOn_straighten.comp
        (f := fun q : ℝ × Circle × Circle => (1 - min 1 (2 * q.1), q.2.2)) (by fun_prop) ?_
      rintro ⟨t, p⟩ ⟨-, hp⟩
      show p.2 ≠ 1
      intro h
      have h2 := snd_ne_one_of_mem_sheetFst hp
      rw [h] at h2
      norm_num at h2
  · rintro t ⟨ht0, ht1⟩ p hp
    obtain ⟨hpP, hpre, hpim⟩ := hp
    have hm1 : -1 < (p.1 : ℂ).re := by linarith
    have hx := tanHalf_sq_lt hpre
    have hτ0 : 0 ≤ max 0 (2 * t - 1) := le_max_left _ _
    have hτ1 : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith)
    have hσ0 : 0 ≤ 1 - min 1 (2 * t) := by linarith [min_le_left 1 (2 * t)]
    have hσ1 : 1 - min 1 (2 * t) ≤ 1 := by linarith [le_min zero_le_one (by linarith : 0 ≤ 2 * t)]
    have hxτ : ((1 - max 0 (2 * t - 1)) * Circle.tanHalf p.1 + max 0 (2 * t - 1) * x₀) ^ 2 <
        1 / 2 := by
      set τ := max 0 (2 * t - 1)
      set x := Circle.tanHalf p.1
      have key : ((1 - τ) * x + τ * x₀) ^ 2 =
          (1 - τ) * x ^ 2 + τ * x₀ ^ 2 - τ * (1 - τ) * (x - x₀) ^ 2 := by ring
      have h1 : 0 ≤ τ * (1 - τ) * (x - x₀) ^ 2 :=
        mul_nonneg (mul_nonneg hτ0 (by linarith)) (sq_nonneg _)
      have h2 : 0 < (1 - τ) * (1 / 2 - x ^ 2) + τ * (1 / 2 - x₀ ^ 2) := by
        rcases le_total τ (1 / 2) with h | h
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
            (mul_nonneg hτ0 (by linarith))
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
            (mul_pos (by linarith) (by linarith))
      nlinarith
    refine ⟨?_, re_ofTan_gt hxτ, ?_⟩
    · rcases le_total t (1 / 2) with h | h
      · have e : max 0 (2 * t - 1) = 0 := max_eq_left (by linarith)
        refine mem_puncturedTorus_of_le hpP ?_ (Circle.re_straighten_le hσ0 hσ1 _)
        show ((Circle.ofTan ((1 - max 0 (2 * t - 1)) * Circle.tanHalf p.1 +
          max 0 (2 * t - 1) * x₀) : Circle) : ℂ).re ≤ _
        rw [e, sub_zero, one_mul, zero_mul, add_zero, Circle.ofTan_tanHalf hm1]
      · have e : min 1 (2 * t) = 1 := min_eq_left (by linarith)
        show (1 + 3 * _) *
          (1 + 3 * ((Circle.straighten (1 - min 1 (2 * t)) p.2 : Circle) : ℂ).re) ≤ 4
        rw [e, sub_self, Circle.straighten_zero, re_exp_pi]
        have := (Circle.re_mem_Icc (Circle.ofTan ((1 - max 0 (2 * t - 1)) * Circle.tanHalf p.1 +
          max 0 (2 * t - 1) * x₀))).1
        nlinarith
    · refine hs _ _ hτ0 hτ1 ?_
      rw [Circle.ofTan_tanHalf hm1]
      exact hpim
  · rintro p hp
    have hm1 : -1 < (p.1 : ℂ).re := by linarith [hp.2.1]
    simp [Circle.straighten_one, Circle.ofTan_tanHalf hm1]
  · refine ⟨?_, re_ofTan_gt hx₀, hx₀s⟩
    show (1 + 3 * _) * (1 + 3 * ((Circle.exp Real.pi : Circle) : ℂ).re) ≤ 4
    rw [re_exp_pi]
    have := (Circle.re_mem_Icc (Circle.ofTan x₀)).1
    nlinarith
  · rintro p -
    norm_num [Circle.straighten_zero]

/-- The imaginary part of `ofTan x` is positive exactly when `x` is positive. -/
theorem im_ofTan_pos_iff (x : ℝ) : 0 < ((Circle.ofTan x : Circle) : ℂ).im ↔ 0 < x := by
  rw [Circle.im_ofTan, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

/-- The imaginary part of `ofTan x` is negative exactly when `x` is negative. -/
theorem im_ofTan_neg_iff (x : ℝ) : ((Circle.ofTan x : Circle) : ℂ).im < 0 ↔ x < 0 := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Circle.im_ofTan, div_lt_iff₀ h]
  constructor <;> intro h <;> linarith

/-- The set `sheetFst univ` is simply connected. -/
theorem isSimplyConnected_sheetFst_univ : IsSimplyConnected (sheetFst univ) :=
  isSimplyConnected_sheetFst (x₀ := 0) (by norm_num) (mem_univ _) fun _ _ _ _ _ => mem_univ _

/-- The set `sheetFst (Ioi 0)`, on which the first coordinate has positive imaginary part, is simply
connected. -/
theorem isSimplyConnected_sheetFst_Ioi : IsSimplyConnected (sheetFst (Ioi 0)) := by
  refine isSimplyConnected_sheetFst (x₀ := 1 / 2) (by norm_num) ?_ ?_
  · exact (im_ofTan_pos_iff _).2 (by norm_num)
  · intro x τ h0 h1 hx
    have hx' := (im_ofTan_pos_iff x).1 hx
    refine (im_ofTan_pos_iff _).2 ?_
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      norm_num
    · have := mul_pos (by linarith : 0 < 1 - τ) hx'
      nlinarith

/-- The set `sheetFst (Iio 0)`, on which the first coordinate has negative imaginary part, is simply
connected. -/
theorem isSimplyConnected_sheetFst_Iio : IsSimplyConnected (sheetFst (Iio 0)) := by
  refine isSimplyConnected_sheetFst (x₀ := -(1 / 2)) (by norm_num) ?_ ?_
  · exact (im_ofTan_neg_iff _).2 (by norm_num)
  · intro x τ h0 h1 hx
    have hx' := (im_ofTan_neg_iff x).1 hx
    refine (im_ofTan_neg_iff _).2 ?_
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      norm_num
    · have := mul_pos (by linarith : 0 < 1 - τ) (by linarith : 0 < -x)
      nlinarith

/-- The set `sheetSnd s` is simply connected when `sheetFst s` is. -/
theorem isSimplyConnected_sheetSnd {s : Set ℝ} (h : IsSimplyConnected (sheetFst s)) :
    IsSimplyConnected (sheetSnd s) := by
  rw [sheetSnd_eq, Homeomorph.isSimplyConnected_preimage]
  exact h

/-- A simply connected subset of the punctured torus is simply connected as a set of points of the
subtype `puncturedTorus`. -/
theorem isSimplyConnected_preimage_val {S : Set (Circle × Circle)} (hS : S ⊆ puncturedTorus)
    (h : IsSimplyConnected S) :
    IsSimplyConnected ((Subtype.val : puncturedTorus → Circle × Circle) ⁻¹' S) := by
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hS]
  exact h

/-- The two coordinates of a point of the torus. -/
def coord (i : Fin 2) (p : Circle × Circle) : Circle := ![p.1, p.2] i

/-- The coordinate of index `0` of a point of the torus is its first component. -/
@[simp] theorem coord_zero (p : Circle × Circle) : coord 0 p = p.1 := rfl

/-- The coordinate of index `1` of a point of the torus is its second component. -/
@[simp] theorem coord_one (p : Circle × Circle) : coord 1 p = p.2 := rfl

/-- Each of the two coordinates `coord i` is a continuous function on the torus. -/
theorem continuous_coord (i : Fin 2) : Continuous (coord i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The generator `i` at the points whose `i`-th coordinate has positive imaginary part, and `1`
at the other points. -/
noncomputable def side (i : Fin 2) (p : Circle × Circle) : FreeGroup (Fin 2) :=
  if 0 < (coord i p : ℂ).im then FreeGroup.of i else 1

/-- The set of the points of the punctured torus whose `i`-th coordinate has real part larger than
`1/3` and imaginary part in `s` is the preimage of `sheetFst s`, for `i = 0`, or of `sheetSnd s`,
for `i = 1`. -/
theorem sheet_eq (i : Fin 2) (s : Set ℝ) :
    {p : puncturedTorus | 1 / 3 < (coord i p.1 : ℂ).re ∧ (coord i p.1 : ℂ).im ∈ s} =
      (Subtype.val : puncturedTorus → Circle × Circle) ⁻¹' (![sheetFst s, sheetSnd s] i) := by
  fin_cases i
  · ext p
    simp [sheetFst]
  · ext p
    simp [sheetSnd]

/-- The set of the points of the punctured torus whose `i`-th coordinate has real part larger than
`1/3` and imaginary part in `s` is simply connected when `sheetFst s` is. -/
theorem isSimplyConnected_sheet (i : Fin 2) {s : Set ℝ} (h : IsSimplyConnected (sheetFst s)) :
    IsSimplyConnected
      {p : puncturedTorus | 1 / 3 < (coord i p.1 : ℂ).re ∧ (coord i p.1 : ℂ).im ∈ s} := by
  rw [sheet_eq]
  fin_cases i
  · exact isSimplyConnected_preimage_val (fun p hp => hp.1) h
  · exact isSimplyConnected_preimage_val (fun p hp => hp.1) (isSimplyConnected_sheetSnd h)

/-- At most one of the two coordinates of a point of the punctured torus has real part larger than
`1/3`. -/
theorem one_third_lt_re_coord_imp {p : puncturedTorus} {i j : Fin 2}
    (hi : 1 / 3 < (coord i p.1 : ℂ).re) (hj : 1 / 3 < (coord j p.1 : ℂ).re) : i = j := by
  have hp : (1 + 3 * (p.1.1 : ℂ).re) * (1 + 3 * (p.1.2 : ℂ).re) ≤ 4 := p.2
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    simp only [Fin.zero_eta, coord_zero, Fin.mk_one, coord_one] at hi hj
    nlinarith
  · exfalso
    simp only [Fin.zero_eta, coord_zero, Fin.mk_one, coord_one] at hi hj
    nlinarith
  · rfl

/-- A point of the circle with real part larger than `1/3` and imaginary part `0` is the point `1`.
-/
theorem coord_eq_one_of_im_eq_zero {a : Circle} (h1 : 1 / 3 < (a : ℂ).re) (h2 : (a : ℂ).im = 0) :
    a = 1 := by
  have h := Circle.re_sq_add_im_sq a
  rw [h2] at h
  have hre : (a : ℂ).re = 1 := by nlinarith
  apply Circle.ext
  apply Complex.ext
  · simpa using hre
  · simpa using h2

/-- A point of the circle with non-zero imaginary part is not the point `1`. -/
theorem coord_ne_one_of_im_ne_zero {a : Circle} (h : (a : ℂ).im ≠ 0) : a ≠ 1 := by
  rintro rfl
  simp at h

end PuncturedTorus

open PuncturedTorus

/-- **The fundamental group of the punctured torus is free on the two coordinate circles, with
its crossing function.**  There are an isomorphism `ψ` from the fundamental group of the
punctured torus, at a point `y₀` off the two coordinate circles through `(1, 1)`, to the free
group on two generators, and a function `Ψ` on all paths, with values in the opposite group,
that is multiplicative on composable paths and invariant under homotopy, is `1` on the paths that
do not meet the two coordinate circles through `(1, 1)`, is given by the sides of the two end
points on the paths that stay near one of these circles (where the real part of the `i`-th
coordinate is larger than `1/3`), and computes `ψ` on loops. -/
theorem exists_cocycle_puncturedTorus (y₀ : puncturedTorus) (hy₀ : ∀ k, coord k y₀.1 ≠ 1) :
    ∃ (ψ : FundamentalGroup puncturedTorus y₀ ≃* FreeGroup (Fin 2))
      (Ψ : ∀ a b : puncturedTorus, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ),
      (∀ {a b c : puncturedTorus} (p : Path a b) (q : Path b c),
        Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      (∀ {a b : puncturedTorus} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) ∧
      (∀ {a b : puncturedTorus} (p : Path a b), (∀ t k, coord k (p t).1 ≠ 1) → Ψ _ _ p = 1) ∧
      (∀ (i : Fin 2) {a b : puncturedTorus} (p : Path a b),
        (∀ t, 1 / 3 < (coord i (p t).1 : ℂ).re) →
        Ψ _ _ p = op (side i b.1 * (side i a.1)⁻¹)) ∧
      ∀ l : Path y₀ y₀,
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop := by
  have hc : ∀ i : Fin 2, Continuous fun p : puncturedTorus => coord i p.1 := fun i =>
    (continuous_coord i).comp continuous_subtype_val
  have hre : ∀ i : Fin 2, Continuous fun p : puncturedTorus => (coord i p.1 : ℂ).re := fun i =>
    Complex.continuous_re.comp (continuous_subtype_val.comp (hc i))
  have him : ∀ i : Fin 2, Continuous fun p : puncturedTorus => (coord i p.1 : ℂ).im := fun i =>
    Complex.continuous_im.comp (continuous_subtype_val.comp (hc i))
  let Y₀ : Set puncturedTorus := {p | ∀ k, coord k p.1 ≠ 1}
  let O : Fin 2 → Set puncturedTorus := fun i => {p | 1 / 3 < (coord i p.1 : ℂ).re}
  let Sm : Fin 2 → Set puncturedTorus := fun i =>
    {p | 1 / 3 < (coord i p.1 : ℂ).re ∧ (coord i p.1 : ℂ).im ∈ Iio 0}
  let Sp : Fin 2 → Set puncturedTorus := fun i =>
    {p | 1 / 3 < (coord i p.1 : ℂ).re ∧ (coord i p.1 : ℂ).im ∈ Ioi 0}
  have hY₀ : IsOpen Y₀ := by
    have : Y₀ = ⋂ k, {p : puncturedTorus | coord k p.1 ≠ 1} := by
      ext p
      simp [Y₀]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_ne_fun (hc k) continuous_const
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_lt continuous_const (hre i)
  have hcov : Y₀ ∪ ⋃ i, O i = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : ∀ k, coord k p.1 ≠ 1
    · exact Or.inl h
    · push Not at h
      obtain ⟨k, hk⟩ := h
      refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
      show 1 / 3 < (coord k p.1 : ℂ).re
      rw [hk]
      norm_num
  have hY₀sc : IsSimplyConnected Y₀ := by
    have : Y₀ = (Subtype.val : puncturedTorus → Circle × Circle) ⁻¹' cutRegion := by
      ext p
      simp [Y₀, cutRegion, Fin.forall_fin_two]
    rw [this]
    exact isSimplyConnected_preimage_val (fun p hp => hp.1) isSimplyConnected_cutRegion
  have hOsc : ∀ i, IsSimplyConnected (O i) := fun i => by
    have : O i = {p : puncturedTorus | 1 / 3 < (coord i p.1 : ℂ).re ∧
        (coord i p.1 : ℂ).im ∈ (univ : Set ℝ)} := by
      ext p
      simp [O]
    rw [this]
    exact isSimplyConnected_sheet i isSimplyConnected_sheetFst_univ
  have hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    Set.disjoint_left.2 fun p hi hj => hij (one_third_lt_re_coord_imp hi hj)
  have hSm : ∀ i, IsOpen (Sm i) := fun i =>
    (isOpen_lt continuous_const (hre i)).inter (isOpen_lt (him i) continuous_const)
  have hSp : ∀ i, IsOpen (Sp i) := fun i =>
    (isOpen_lt continuous_const (hre i)).inter (isOpen_lt continuous_const (him i))
  have hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i := fun i => by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (coord i p.1 : ℂ).im ≠ 0 := fun h => h2 i (coord_eq_one_of_im_eq_zero h1 h)
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · intro h
      have h1 : 1 / 3 < (coord i p.1 : ℂ).re := by
        rcases h with h | h <;> exact h.1
      have h3 : (coord i p.1 : ℂ).im ≠ 0 := by
        rcases h with h | h
        · exact ne_of_lt h.2
        · exact ne_of_gt h.2
      refine ⟨h1, fun k hk => ?_⟩
      have hk' : 1 / 3 < (coord k p.1 : ℂ).re := by
        rw [hk]
        norm_num
      have hki := one_third_lt_re_coord_imp hk' h1
      subst hki
      exact coord_ne_one_of_im_ne_zero h3 hk
  have hSdisj : ∀ i, Disjoint (Sm i) (Sp i) := fun i =>
    Set.disjoint_left.2 fun p hm hp => lt_asymm (mem_Iio.1 hm.2) (mem_Ioi.1 hp.2)
  have hSmc : ∀ i, IsPathConnected (Sm i) := fun i =>
    (isSimplyConnected_sheet i isSimplyConnected_sheetFst_Iio).isPathConnected
  have hSpc : ∀ i, IsPathConnected (Sp i) := fun i =>
    (isSimplyConnected_sheet i isSimplyConnected_sheetFst_Ioi).isPathConnected
  obtain ⟨ψ, Ψ, hmul, hhom, hY, hOv, hloop, -⟩ :=
    exists_mulEquiv_cocycle_of_sheets_univ hY₀ hO hcov hY₀sc hOsc hdisj hSm hSp hside hSdisj
      hSmc hSpc (y₀ := y₀) hy₀
  have hSpd : ∀ i j (x : puncturedTorus), x ∈ Sp i → x ∈ Sp j → i = j := fun i j x hi hj =>
    one_third_lt_re_coord_imp hi.1 hj.1
  have hval : ∀ (i : Fin 2) (x : puncturedTorus), 1 / 3 < (coord i x.1 : ℂ).re →
      sideValue Sp x = side i x.1 := by
    intro i x hx
    unfold side
    split_ifs with h
    · exact sideValue_of_mem hSpd (show x ∈ Sp i from ⟨hx, h⟩)
    · refine sideValue_of_forall_notMem fun j hj => ?_
      have hji := one_third_lt_re_coord_imp hj.1 hx
      subst hji
      exact h hj.2
  refine ⟨ψ, Ψ, hmul, hhom, fun p hp => hY p hp, fun i a b p hp => ?_, hloop⟩
  rw [hOv i p hp, hval i b (by simpa using hp 1), hval i a (by simpa using hp 0)]

namespace PuncturedTorus

section Cocycle

variable {X : Type*} [TopologicalSpace X] {M : Type*}

/-- The value of a function `Ψ` of paths on a path does not change when the end points of the path
are replaced by equal ones. -/
theorem cocycle_cast (Ψ : ∀ a b : X, Path a b → M) {a b a' b' : X} (γ : Path a b) (ha : a' = a)
    (hb : b' = b) : Ψ a' b' (γ.cast ha hb) = Ψ a b γ := by
  subst ha hb
  rfl

/-- The value of a function `Ψ` of paths on a path `γ` is its value on the subpath of `γ` from `0`
to `1`. -/
theorem cocycle_eq_subpath (Ψ : ∀ a b : X, Path a b → M) {a b : X} (γ : Path a b) :
    Ψ _ _ γ = Ψ _ _ (γ.subpath 0 1) := by
  rw [Path.subpath_zero_one]
  exact (cocycle_cast Ψ γ _ _).symm

/-- The subpath of `γ` from `t₀` to `t₁`, where `t₀ ≤ t₁`, stays in a set `S` that contains the
points `γ t` for `t` between `t₀` and `t₁`. -/
theorem subpath_mem {a b : X} (γ : Path a b) {t₀ t₁ : I} (h : t₀ ≤ t₁) {S : Set X}
    (hS : ∀ t ∈ Icc t₀ t₁, γ t ∈ S) (s : I) : γ.subpath t₀ t₁ s ∈ S := by
  have h1 : γ.subpath t₀ t₁ s ∈ range (γ.subpath t₀ t₁) := mem_range_self s
  rw [Path.range_subpath_of_le γ t₀ t₁ h] at h1
  obtain ⟨t, ht, e⟩ := h1
  rw [← e]
  exact hS t ht

/-- For a function `Ψ` of paths that is multiplicative on composable paths and invariant under
homotopy, the value on the subpath from `t₀` to `t₂` is the product of the values on the subpaths
from `t₀` to `t₁` and from `t₁` to `t₂`. -/
theorem cocycle_subpath_split [Monoid M] {Ψ : ∀ a b : X, Path a b → M}
    (hmul : ∀ {a b c : X} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hhom : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q)
    {a b : X} (γ : Path a b) (t₀ t₁ t₂ : I) :
    Ψ _ _ (γ.subpath t₀ t₂) = Ψ _ _ (γ.subpath t₀ t₁) * Ψ _ _ (γ.subpath t₁ t₂) := by
  rw [← hmul]
  exact (hhom _ _ ⟨Path.Homotopy.subpathTransSubpath γ t₀ t₁ t₂⟩).symm

end Cocycle

/-- The cosine of `u` has absolute value at most `1/2` for `u` between `π / 3` and `2 * π / 3`. -/
theorem abs_cos_le_half {u : ℝ} (h1 : Real.pi / 3 ≤ u) (h2 : u ≤ 2 * Real.pi / 3) :
    |Real.cos u| ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  rw [abs_le]
  constructor
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ u)
      (by linarith : 2 * Real.pi / 3 ≤ Real.pi) h2
    have e : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    linarith
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.pi / 3)
      (by linarith : u ≤ Real.pi) h1
    rw [Real.cos_pi_div_three] at h
    exact h

/-- The sine of `u` has absolute value at most `1/2` for `u` between `-(π / 6)` and `π / 6`. -/
theorem abs_sin_le_half {u : ℝ} (h1 : -(Real.pi / 6) ≤ u) (h2 : u ≤ Real.pi / 6) :
    |Real.sin u| ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  rw [abs_le]
  constructor
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith : -(Real.pi / 2) ≤ -(Real.pi / 6)) (by linarith : u ≤ Real.pi / 2) h1
    rw [Real.sin_neg, Real.sin_pi_div_six] at h
    linarith
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith : -(Real.pi / 2) ≤ u) (by linarith : Real.pi / 6 ≤ Real.pi / 2) h2
    rw [Real.sin_pi_div_six] at h
    exact h

/-- The cosine of `u` is at most `-(1/2)` for `u` between `2 * π / 3` and `4 * π / 3`. -/
theorem cos_le_neg_half {u : ℝ} (h1 : 2 * Real.pi / 3 ≤ u) (h2 : u ≤ 4 * Real.pi / 3) :
    Real.cos u ≤ -(1 / 2) := by
  have hpi := Real.pi_pos
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (u - Real.pi))
    (by linarith : Real.pi / 3 ≤ Real.pi)
    (abs_le.2 ⟨by linarith, by linarith⟩ : |u - Real.pi| ≤ Real.pi / 3)
  rw [Real.cos_abs, Real.cos_pi_div_three, Real.cos_sub_pi] at h
  linarith

/-- The cosine of `u` is at least `-(1/2)` for `u` between `0` and `2 * π / 3`. -/
theorem neg_half_le_cos {u : ℝ} (h1 : 0 ≤ u) (h2 : u ≤ 2 * Real.pi / 3) :
    -(1 / 2) ≤ Real.cos u := by
  have hpi := Real.pi_pos
  have h := Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith : 2 * Real.pi / 3 ≤ Real.pi) h2
  have e : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  linarith

/-- The cosine of `u` is at least `-(1/2)` for `u` between `4 * π / 3` and `2 * π`. -/
theorem neg_half_le_cos' {u : ℝ} (h1 : 4 * Real.pi / 3 ≤ u) (h2 : u ≤ 2 * Real.pi) :
    -(1 / 2) ≤ Real.cos u := by
  have h := neg_half_le_cos (u := 2 * Real.pi - u) (by linarith) (by linarith)
  rwa [Real.cos_two_pi_sub] at h

/-- The point `Circle.exp Real.pi * 1` of the circle is not the point `1`. -/
theorem exp_pi_mul_one_ne_one : Circle.exp Real.pi * 1 ≠ 1 := by
  rw [mul_one]
  exact Circle.exp_pi_ne_one

end PuncturedTorus

/-- The points `(a, Circle.exp Real.pi * 1)`, whose second coordinate is `-1`, lie in the punctured
torus. -/
theorem mem_puncturedTorus_left (a : Circle) : (a, Circle.exp Real.pi * 1) ∈ puncturedTorus := by
  show (1 + 3 * (a : ℂ).re) * (1 + 3 * ((Circle.exp Real.pi * 1 : Circle) : ℂ).re) ≤ 4
  rw [mul_one, re_exp_pi]
  have := (Circle.re_mem_Icc a).1
  nlinarith

/-- The points `(Circle.exp Real.pi * 1, b)`, whose first coordinate is `-1`, lie in the punctured
torus. -/
theorem mem_puncturedTorus_right (b : Circle) : (Circle.exp Real.pi * 1, b) ∈ puncturedTorus := by
  show (1 + 3 * ((Circle.exp Real.pi * 1 : Circle) : ℂ).re) * (1 + 3 * (b : ℂ).re) ≤ 4
  rw [mul_one, re_exp_pi]
  have := (Circle.re_mem_Icc b).1
  nlinarith

/-- The boundary circle of the punctured torus: the point `z` of the unit circle goes to the
point with coordinates `x = Re z`, `y = -Im z`, so the circle `x² + y² = 1` is run clockwise in
the coordinates `(x, y)`. -/
noncomputable def puncturedTorusBoundary : C(Circle, puncturedTorus) :=
  ⟨fun z => ⟨(Circle.ofTan (z : ℂ).re, Circle.ofTan (-(z : ℂ).im)), by
      rw [ofTan_mem_puncturedTorus_iff]
      have := Circle.re_sq_add_im_sq z
      nlinarith⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (Circle.continuous_ofTan.comp (by fun_prop)).prodMk
      (Circle.continuous_ofTan.comp (by fun_prop))⟩

namespace PuncturedTorus

/-- The real part of `Circle.exp Real.pi * Circle.exp x` is `-Real.cos x`. -/
theorem re_exp_pi_mul_exp (x : ℝ) :
    ((Circle.exp Real.pi * Circle.exp x : Circle) : ℂ).re = -Real.cos x := by
  rw [← Circle.exp_add, Circle.re_exp, add_comm, Real.cos_add_pi]

/-- The imaginary part of `Circle.exp Real.pi * Circle.exp x` is `-Real.sin x`. -/
theorem im_exp_pi_mul_exp (x : ℝ) :
    ((Circle.exp Real.pi * Circle.exp x : Circle) : ℂ).im = -Real.sin x := by
  rw [← Circle.exp_add, Circle.im_exp, add_comm, Real.sin_add_pi]

/-- The point `ofTan x` is not the point `1` when `x ≠ 0`. -/
theorem ofTan_ne_one {x : ℝ} (hx : x ≠ 0) : Circle.ofTan x ≠ 1 := by
  refine coord_ne_one_of_im_ne_zero ?_
  rw [Circle.im_ofTan]
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  exact div_ne_zero (mul_ne_zero two_ne_zero hx) h.ne'

/-- The value `side i p` is the generator `i` when the `i`-th coordinate of `p` is `ofTan x` with `0
< x`. -/
theorem side_of_pos (i : Fin 2) {p : Circle × Circle} {x : ℝ} (h : coord i p = Circle.ofTan x)
    (hx : 0 < x) : side i p = FreeGroup.of i := by
  rw [side, h, if_pos ((im_ofTan_pos_iff x).2 hx)]

/-- The value `side i p` is `1` when the `i`-th coordinate of `p` is `ofTan x` with `x ≤ 0`. -/
theorem side_of_nonpos (i : Fin 2) {p : Circle × Circle} {x : ℝ} (h : coord i p = Circle.ofTan x)
    (hx : x ≤ 0) : side i p = 1 := by
  rw [side, h, if_neg fun h2 => absurd ((im_ofTan_pos_iff x).1 h2) (not_lt.2 hx)]

section Crossing

variable {Ψ : ∀ a b : puncturedTorus, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ}

/-- If `Ψ` is `1` on the paths that do not meet the two coordinate circles through `(1, 1)`, then it
is `1` on the subpath of `γ` from `t₀` to `t₁`, where `t₀ ≤ t₁`, when `γ` does not meet these
circles between `t₀` and `t₁`. -/
theorem cocycle_piece_cut
    (hcut : ∀ {a b : puncturedTorus} (p : Path a b), (∀ t k, coord k (p t).1 ≠ 1) → Ψ _ _ p = 1)
    {a b : puncturedTorus} (γ : Path a b) {t₀ t₁ : I} (h : t₀ ≤ t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, ∀ k, coord k (γ t).1 ≠ 1) : Ψ _ _ (γ.subpath t₀ t₁) = 1 :=
  hcut _ fun s => subpath_mem γ h (S := {x | ∀ k, coord k x.1 ≠ 1}) hγ s

/-- If `Ψ` is given by the sides of the two end points on the paths along which the `i`-th
coordinate has real part larger than `1/3`, then on the subpath of `γ` from `t₀` to `t₁`, where `t₀
≤ t₁`, along which this holds, it is `op (side i (γ t₁) * (side i (γ t₀))⁻¹)`. -/
theorem cocycle_piece_sheet
    (hsheet : ∀ (i : Fin 2) {a b : puncturedTorus} (p : Path a b),
      (∀ t, 1 / 3 < (coord i (p t).1 : ℂ).re) → Ψ _ _ p = op (side i b.1 * (side i a.1)⁻¹))
    (i : Fin 2) {a b : puncturedTorus} (γ : Path a b) {t₀ t₁ : I} (h : t₀ ≤ t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, 1 / 3 < (coord i (γ t).1 : ℂ).re) :
    Ψ _ _ (γ.subpath t₀ t₁) = op (side i (γ t₁).1 * (side i (γ t₀).1)⁻¹) :=
  hsheet i _ fun s => subpath_mem γ h (S := {x | 1 / 3 < (coord i x.1 : ℂ).re}) hγ s

variable
  (hmul : ∀ {a b c : puncturedTorus} (p : Path a b) (q : Path b c),
    Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
  (hhom : ∀ {a b : puncturedTorus} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q)
  (hcut : ∀ {a b : puncturedTorus} (p : Path a b), (∀ t k, coord k (p t).1 ≠ 1) → Ψ _ _ p = 1)
  (hsheet : ∀ (i : Fin 2) {a b : puncturedTorus} (p : Path a b),
    (∀ t, 1 / 3 < (coord i (p t).1 : ℂ).re) → Ψ _ _ p = op (side i b.1 * (side i a.1)⁻¹))

include hmul hhom hcut hsheet

/-- The crossing function on a coordinate circle through `(-1, -1)`, run once in the positive
direction, is the generator of that coordinate. -/
theorem cocycle_coordLoop (i : Fin 2) {a b : puncturedTorus} (γ : Path a b)
    (hi : ∀ t : I, coord i (γ t).1 = Circle.exp Real.pi * Circle.exp (2 * Real.pi * t))
    (hj : ∀ (t : I) (k : Fin 2), k ≠ i → coord k (γ t).1 = Circle.exp Real.pi * 1) :
    Ψ _ _ γ = op (FreeGroup.of i) := by
  have hpi := Real.pi_pos
  let t₁ : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let t₂ : I := ⟨2 / 3, by norm_num, by norm_num⟩
  have h01 : (0 : I) ≤ t₁ := t₁.2.1
  have h12 : t₁ ≤ t₂ := Subtype.coe_le_coe.1 (by norm_num [t₁, t₂])
  have h21 : t₂ ≤ (1 : I) := t₂.2.2
  have hne : ∀ t : I, -(1 / 2) ≤ Real.cos (2 * Real.pi * t) → ∀ k, coord k (γ t).1 ≠ 1 := by
    intro t ht k
    by_cases hk : k = i
    · subst hk
      rw [hi]
      intro h
      have h2 := congrArg (fun z : Circle => (z : ℂ).re) h
      simp only [re_exp_pi_mul_exp, Circle.coe_one, Complex.one_re] at h2
      linarith
    · rw [hj t k hk]
      exact exp_pi_mul_one_ne_one
  have e1 : Ψ _ _ (γ.subpath 0 t₁) = 1 := by
    refine cocycle_piece_cut hcut γ h01 fun t ht => hne t (neg_half_le_cos ?_ ?_)
    · have := t.2.1
      positivity
    · have h : (t : ℝ) ≤ 1 / 3 := ht.2
      nlinarith
  have e3 : Ψ _ _ (γ.subpath t₂ 1) = 1 := by
    refine cocycle_piece_cut hcut γ h21 fun t ht => hne t (neg_half_le_cos' ?_ ?_)
    · have h : (2 / 3 : ℝ) ≤ t := ht.1
      nlinarith
    · have := t.2.2
      nlinarith
  have e2 : Ψ _ _ (γ.subpath t₁ t₂) = op (FreeGroup.of i) := by
    rw [cocycle_piece_sheet hsheet i γ h12]
    · have s2 : side i (γ t₂).1 = FreeGroup.of i := by
        rw [side, hi, if_pos]
        rw [im_exp_pi_mul_exp]
        have e : Real.sin (2 * Real.pi * (t₂ : ℝ)) = -Real.sin (Real.pi / 3) := by
          rw [show 2 * Real.pi * (t₂ : ℝ) = Real.pi / 3 + Real.pi by simp only [t₂]; ring,
            Real.sin_add_pi]
        rw [e]
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Real.pi / 3) (by linarith)
        linarith
      have s1 : side i (γ t₁).1 = 1 := by
        rw [side, hi, if_neg]
        rw [im_exp_pi_mul_exp]
        have e : Real.sin (2 * Real.pi * (t₁ : ℝ)) = Real.sin (Real.pi / 3) := by
          rw [show 2 * Real.pi * (t₁ : ℝ) = Real.pi - Real.pi / 3 by simp only [t₁]; ring,
            Real.sin_pi_sub]
        rw [e]
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Real.pi / 3) (by linarith)
        linarith
      rw [s1, s2, inv_one, mul_one]
    · intro t ht
      rw [hi, re_exp_pi_mul_exp]
      have h1 : (1 / 3 : ℝ) ≤ t := ht.1
      have h2 : (t : ℝ) ≤ 2 / 3 := ht.2
      have := cos_le_neg_half (u := 2 * Real.pi * t) (by nlinarith) (by nlinarith)
      linarith
  rw [cocycle_eq_subpath Ψ γ, cocycle_subpath_split hmul hhom γ 0 t₁ 1,
    cocycle_subpath_split hmul hhom γ t₁ t₂ 1, e1, e2, e3, one_mul, mul_one]

end Crossing

section Boundary

variable {Ψ : ∀ a b : puncturedTorus, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ}
  (hmul : ∀ {a b c : puncturedTorus} (p : Path a b) (q : Path b c),
    Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
  (hhom : ∀ {a b : puncturedTorus} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q)
  (hcut : ∀ {a b : puncturedTorus} (p : Path a b), (∀ t k, coord k (p t).1 ≠ 1) → Ψ _ _ p = 1)
  (hsheet : ∀ (i : Fin 2) {a b : puncturedTorus} (p : Path a b),
    (∀ t, 1 / 3 < (coord i (p t).1 : ℂ).re) → Ψ _ _ p = op (side i b.1 * (side i a.1)⁻¹))

include hmul hhom hcut hsheet

/-- The crossing function on the boundary circle `x = cos 2πt`, `y = -sin 2πt` of the punctured
torus: the circle crosses the two coordinate circles through `(1, 1)` four times, and the
crossings spell a commutator. -/
theorem cocycle_boundary {a b : puncturedTorus} (γ : Path a b)
    (h0 : ∀ t : I, coord 0 (γ t).1 = Circle.ofTan (Real.cos (2 * Real.pi * t)))
    (h1 : ∀ t : I, coord 1 (γ t).1 = Circle.ofTan (-Real.sin (2 * Real.pi * t))) :
    Ψ _ _ γ = op ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) := by
  have hpi := Real.pi_pos
  let s₁ : I := ⟨1 / 12, by norm_num, by norm_num⟩
  let s₂ : I := ⟨1 / 6, by norm_num, by norm_num⟩
  let s₃ : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let s₄ : I := ⟨5 / 12, by norm_num, by norm_num⟩
  let s₅ : I := ⟨7 / 12, by norm_num, by norm_num⟩
  let s₆ : I := ⟨2 / 3, by norm_num, by norm_num⟩
  let s₇ : I := ⟨5 / 6, by norm_num, by norm_num⟩
  let s₈ : I := ⟨11 / 12, by norm_num, by norm_num⟩
  have l01 : (0 : I) ≤ s₁ := s₁.2.1
  have l12 : s₁ ≤ s₂ := Subtype.coe_le_coe.1 (by norm_num [s₁, s₂])
  have l23 : s₂ ≤ s₃ := Subtype.coe_le_coe.1 (by norm_num [s₂, s₃])
  have l34 : s₃ ≤ s₄ := Subtype.coe_le_coe.1 (by norm_num [s₃, s₄])
  have l45 : s₄ ≤ s₅ := Subtype.coe_le_coe.1 (by norm_num [s₄, s₅])
  have l56 : s₅ ≤ s₆ := Subtype.coe_le_coe.1 (by norm_num [s₅, s₆])
  have l67 : s₆ ≤ s₇ := Subtype.coe_le_coe.1 (by norm_num [s₆, s₇])
  have l78 : s₇ ≤ s₈ := Subtype.coe_le_coe.1 (by norm_num [s₇, s₈])
  have l81 : s₈ ≤ (1 : I) := s₈.2.2
  -- the points of the circle off the two coordinate circles
  have hne : ∀ t : I, Real.cos (2 * Real.pi * t) ≠ 0 → Real.sin (2 * Real.pi * t) ≠ 0 →
      ∀ k, coord k (γ t).1 ≠ 1 := by
    intro t hc hs k
    fin_cases k
    · show coord 0 (γ t).1 ≠ 1
      rw [h0]
      exact ofTan_ne_one hc
    · show coord 1 (γ t).1 ≠ 1
      rw [h1]
      exact ofTan_ne_one (neg_ne_zero.2 hs)
  have hre0 : ∀ t : I, |Real.cos (2 * Real.pi * t)| ≤ 1 / 2 →
      1 / 3 < (coord 0 (γ t).1 : ℂ).re := by
    intro t ht
    rw [h0]
    refine re_ofTan_gt ?_
    have := abs_le.1 ht
    nlinarith
  have hre1 : ∀ t : I, |Real.sin (2 * Real.pi * t)| ≤ 1 / 2 →
      1 / 3 < (coord 1 (γ t).1 : ℂ).re := by
    intro t ht
    rw [h1]
    refine re_ofTan_gt ?_
    have := abs_le.1 ht
    nlinarith
  -- the values of the angle at the cut points
  have a1 : 2 * Real.pi * (s₁ : ℝ) = Real.pi / 6 := by simp only [s₁]; ring
  have a2 : 2 * Real.pi * (s₂ : ℝ) = Real.pi / 3 := by simp only [s₂]; ring
  have a3 : 2 * Real.pi * (s₃ : ℝ) = Real.pi - Real.pi / 3 := by simp only [s₃]; ring
  have a4 : 2 * Real.pi * (s₄ : ℝ) = Real.pi - Real.pi / 6 := by simp only [s₄]; ring
  have a5 : 2 * Real.pi * (s₅ : ℝ) = Real.pi / 6 + Real.pi := by simp only [s₅]; ring
  have a6 : 2 * Real.pi * (s₆ : ℝ) = Real.pi / 3 + Real.pi := by simp only [s₆]; ring
  have a7 : 2 * Real.pi * (s₇ : ℝ) = 2 * Real.pi - Real.pi / 3 := by simp only [s₇]; ring
  have a8 : 2 * Real.pi * (s₈ : ℝ) = 2 * Real.pi - Real.pi / 6 := by simp only [s₈]; ring
  -- the nine pieces
  have e1 : Ψ _ _ (γ.subpath 0 s₁) = 1 := by
    rw [cocycle_piece_sheet hsheet 1 γ l01]
    · rw [side_of_nonpos 1 (h1 s₁) (by rw [a1, Real.sin_pi_div_six]; norm_num),
        side_of_nonpos 1 (h1 0) (by simp), inv_one, mul_one, op_one]
    · intro t ht
      have h : (t : ℝ) ≤ 1 / 12 := ht.2
      have h' := t.2.1
      exact hre1 t (abs_sin_le_half (by nlinarith) (by nlinarith))
  have e2 : Ψ _ _ (γ.subpath s₁ s₂) = 1 := by
    refine cocycle_piece_cut hcut γ l12 fun t ht => ?_
    have h : (1 / 12 : ℝ) ≤ t := ht.1
    have h' : (t : ℝ) ≤ 1 / 6 := ht.2
    exact hne t (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne'
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
  have e3 : Ψ _ _ (γ.subpath s₂ s₃) = op ((FreeGroup.of 0)⁻¹) := by
    rw [cocycle_piece_sheet hsheet 0 γ l23]
    · rw [side_of_nonpos 0 (h0 s₃) (by rw [a3, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num),
        side_of_pos 0 (h0 s₂) (by rw [a2, Real.cos_pi_div_three]; norm_num), one_mul]
    · intro t ht
      have h : (1 / 6 : ℝ) ≤ t := ht.1
      have h' : (t : ℝ) ≤ 1 / 3 := ht.2
      exact hre0 t (abs_cos_le_half (by nlinarith) (by nlinarith))
  have e4 : Ψ _ _ (γ.subpath s₃ s₄) = 1 := by
    refine cocycle_piece_cut hcut γ l34 fun t ht => ?_
    have h : (1 / 3 : ℝ) ≤ t := ht.1
    have h' : (t : ℝ) ≤ 5 / 12 := ht.2
    exact hne t (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)).ne
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
  have e5 : Ψ _ _ (γ.subpath s₄ s₅) = op (FreeGroup.of 1) := by
    rw [cocycle_piece_sheet hsheet 1 γ l45]
    · rw [side_of_pos 1 (h1 s₅) (by rw [a5, Real.sin_add_pi, Real.sin_pi_div_six]; norm_num),
        side_of_nonpos 1 (h1 s₄) (by rw [a4, Real.sin_pi_sub, Real.sin_pi_div_six]; norm_num),
        inv_one, mul_one]
    · intro t ht
      have h : (5 / 12 : ℝ) ≤ t := ht.1
      have h' : (t : ℝ) ≤ 7 / 12 := ht.2
      refine hre1 t ?_
      have h2 := abs_sin_le_half (u := 2 * Real.pi * t - Real.pi) (by nlinarith) (by nlinarith)
      rwa [Real.sin_sub_pi, abs_neg] at h2
  have e6 : Ψ _ _ (γ.subpath s₅ s₆) = 1 := by
    refine cocycle_piece_cut hcut γ l56 fun t ht => ?_
    have h : (7 / 12 : ℝ) ≤ t := ht.1
    have h' : (t : ℝ) ≤ 2 / 3 := ht.2
    refine hne t (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)).ne ?_
    have h2 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * t - Real.pi) (by nlinarith)
      (by nlinarith)
    rw [Real.sin_sub_pi] at h2
    linarith
  have e7 : Ψ _ _ (γ.subpath s₆ s₇) = op (FreeGroup.of 0) := by
    rw [cocycle_piece_sheet hsheet 0 γ l67]
    · rw [side_of_pos 0 (h0 s₇) (by rw [a7, Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num),
        side_of_nonpos 0 (h0 s₆) (by rw [a6, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num),
        inv_one, mul_one]
    · intro t ht
      have h : (2 / 3 : ℝ) ≤ t := ht.1
      have h' : (t : ℝ) ≤ 5 / 6 := ht.2
      refine hre0 t ?_
      have h2 := abs_cos_le_half (u := 2 * Real.pi * t - Real.pi) (by nlinarith) (by nlinarith)
      rwa [Real.cos_sub_pi, abs_neg] at h2
  have e8 : Ψ _ _ (γ.subpath s₇ s₈) = 1 := by
    refine cocycle_piece_cut hcut γ l78 fun t ht => ?_
    have h : (5 / 6 : ℝ) ≤ t := ht.1
    have h' : (t : ℝ) ≤ 11 / 12 := ht.2
    refine hne t ?_ ?_
    · have h2 := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * t - 2 * Real.pi)
        ⟨by nlinarith, by nlinarith⟩
      rw [Real.cos_sub_two_pi] at h2
      exact h2.ne'
    · have h2 := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * Real.pi * t - 2 * Real.pi)
        (by nlinarith) (by nlinarith)
      rw [Real.sin_sub_two_pi] at h2
      exact h2.ne
  have e9 : Ψ _ _ (γ.subpath s₈ 1) = op ((FreeGroup.of 1)⁻¹) := by
    rw [cocycle_piece_sheet hsheet 1 γ l81]
    · rw [side_of_nonpos 1 (h1 1) (by simp),
        side_of_pos 1 (h1 s₈) (by rw [a8, Real.sin_two_pi_sub, Real.sin_pi_div_six]; norm_num),
        one_mul]
    · intro t ht
      have h : (11 / 12 : ℝ) ≤ t := ht.1
      have h' := t.2.2
      refine hre1 t ?_
      have h2 := abs_sin_le_half (u := 2 * Real.pi * t - 2 * Real.pi) (by nlinarith) (by nlinarith)
      rwa [Real.sin_sub_two_pi] at h2
  rw [cocycle_eq_subpath Ψ γ, cocycle_subpath_split hmul hhom γ 0 s₁ 1,
    cocycle_subpath_split hmul hhom γ s₁ s₂ 1, cocycle_subpath_split hmul hhom γ s₂ s₃ 1,
    cocycle_subpath_split hmul hhom γ s₃ s₄ 1, cocycle_subpath_split hmul hhom γ s₄ s₅ 1,
    cocycle_subpath_split hmul hhom γ s₅ s₆ 1, cocycle_subpath_split hmul hhom γ s₆ s₇ 1,
    cocycle_subpath_split hmul hhom γ s₇ s₈ 1, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  simp only [one_mul, ← op_mul, mul_assoc]

end Boundary

/-- The automorphism of the free group on two generators that sends the first generator to the
inverse of the second and the second generator to the first. -/
noncomputable def freeGroupQuarterTurn : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv (FreeGroup.lift ![(FreeGroup.of 1)⁻¹, FreeGroup.of 0])
    (FreeGroup.lift ![FreeGroup.of 1, (FreeGroup.of 0)⁻¹])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- The automorphism `freeGroupQuarterTurn` sends the generator `0` to the inverse of the generator
`1`. -/
theorem freeGroupQuarterTurn_of_zero :
    freeGroupQuarterTurn (FreeGroup.of 0) = (FreeGroup.of 1)⁻¹ := by
  simp [freeGroupQuarterTurn]

/-- The automorphism `freeGroupQuarterTurn` sends the generator `1` to the generator `0`. -/
theorem freeGroupQuarterTurn_of_one : freeGroupQuarterTurn (FreeGroup.of 1) = FreeGroup.of 0 := by
  simp [freeGroupQuarterTurn]

end PuncturedTorus

/-- **The fundamental group of the punctured torus.**  The fundamental group of the punctured
torus, at the common point `(-1, -1)` of its two coordinate circles, is free on the inverse of the
class of the second coordinate circle and the class of the first one, and the commutator of these
two elements represents the boundary circle, run clockwise in the coordinates `(x, y)`. -/
theorem exists_freeGroupBasis_puncturedTorus :
    ∃ c : FreeGroupBasis (Fin 2)
        (FundamentalGroup puncturedTorus (holedTorusLoopFst mem_puncturedTorus_left 1)),
      c 0 = (holedTorusClassSnd mem_puncturedTorus_left mem_puncturedTorus_right)⁻¹ ∧
      c 1 = circleClass (holedTorusLoopFst mem_puncturedTorus_left) ∧
      RepresentsLoop (c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹) puncturedTorusBoundary := by
  set y₀ : puncturedTorus := holedTorusLoopFst mem_puncturedTorus_left 1 with hy₀def
  have hy₀ : ∀ k, coord k y₀.1 ≠ 1 := by
    intro k
    fin_cases k
    · exact exp_pi_mul_one_ne_one
    · exact exp_pi_mul_one_ne_one
  obtain ⟨ψ, Ψ, hmul, hhom, hcut, hsheet, hloop⟩ := exists_cocycle_puncturedTorus y₀ hy₀
  -- the two coordinate circles
  have hA : ψ (circleClass (holedTorusLoopFst mem_puncturedTorus_left)) = FreeGroup.of 0 := by
    have h1 : Ψ _ _ (circleLoop (holedTorusLoopFst mem_puncturedTorus_left)) =
        op (FreeGroup.of 0) :=
      cocycle_coordLoop hmul hhom hcut hsheet 0
        (circleLoop (holedTorusLoopFst mem_puncturedTorus_left)) (fun t => rfl) (fun t k hk => by
          fin_cases k
          · exact absurd rfl hk
          · rfl)
    exact (hloop (circleLoop (holedTorusLoopFst mem_puncturedTorus_left))).trans
      (congrArg MulOpposite.unop h1)
  have hB : ψ (holedTorusClassSnd mem_puncturedTorus_left mem_puncturedTorus_right) =
      FreeGroup.of 1 := by
    have h1 : Ψ _ _ (circleLoop (holedTorusLoopSnd mem_puncturedTorus_right)) =
        op (FreeGroup.of 1) :=
      cocycle_coordLoop hmul hhom hcut hsheet 1
        (circleLoop (holedTorusLoopSnd mem_puncturedTorus_right)) (fun t => rfl) (fun t k hk => by
          fin_cases k
          · rfl
          · exact absurd rfl hk)
    exact (hloop (circleLoop (holedTorusLoopSnd mem_puncturedTorus_right))).trans
      (congrArg MulOpposite.unop h1)
  -- the boundary circle
  have hℓ : Ψ _ _ (circleLoop puncturedTorusBoundary) =
      op ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) := by
    refine cocycle_boundary hmul hhom hcut hsheet _ (fun t => ?_) (fun t => ?_)
    · show Circle.ofTan ((Circle.exp (2 * Real.pi * t) : ℂ).re) = _
      rw [Circle.re_exp]
    · show Circle.ofTan (-(Circle.exp (2 * Real.pi * t) : ℂ).im) = _
      rw [Circle.im_exp]
  -- a path from the base point to the boundary circle
  have hj : Joined y₀ (puncturedTorusBoundary 1) := by
    let m : puncturedTorus := ⟨(Circle.ofTan 1, Circle.ofTan (-(1 / 2))), by
      rw [ofTan_mem_puncturedTorus_iff]
      norm_num⟩
    have hre : (1 : ℝ) / 3 < ((Circle.ofTan 0 : Circle) : ℂ).re := by
      rw [Circle.re_ofTan]
      norm_num
    have hre' : (1 : ℝ) / 3 < ((Circle.ofTan (-(1 / 2)) : Circle) : ℂ).re := by
      rw [Circle.re_ofTan]
      norm_num
    have hm1 : Circle.ofTan 1 ≠ 1 := ofTan_ne_one one_ne_zero
    have hm2 : Circle.ofTan (-(1 / 2)) ≠ 1 := ofTan_ne_one (by norm_num)
    have h1 := (isSimplyConnected_preimage_val (fun p hp => hp.1)
      isSimplyConnected_cutRegion).isPathConnected.joinedIn y₀
        ⟨y₀.2, exp_pi_mul_one_ne_one, exp_pi_mul_one_ne_one⟩ m ⟨m.2, hm1, hm2⟩
    have h2 := (isSimplyConnected_sheet 1 isSimplyConnected_sheetFst_univ).isPathConnected.joinedIn
      m ⟨hre', mem_univ _⟩ (puncturedTorusBoundary 1) ⟨by
        show (1 : ℝ) / 3 < ((Circle.ofTan (-((1 : Circle) : ℂ).im) : Circle) : ℂ).re
        simpa using hre, mem_univ _⟩
    exact h1.joined.trans h2.joined
  obtain ⟨q⟩ := hj
  have hrefl : Ψ _ _ (Path.refl y₀) = 1 := hcut _ fun t k => hy₀ k
  have hsymm : Ψ _ _ q * Ψ _ _ q.symm = 1 := by
    rw [← hmul, ← hrefl]
    exact hhom _ _ ⟨(Path.Homotopy.reflTransSymm q).symm⟩
  set g : FundamentalGroup puncturedTorus y₀ := fromPath
    (Path.Homotopic.Quotient.mk ((q.trans (circleLoop puncturedTorusBoundary)).trans q.symm))
    with hg
  have hgrep : RepresentsLoop g puncturedTorusBoundary := by
    refine ⟨q, ?_⟩
    rw [hg, mk_trans_trans_symm]
    have := fundamentalGroupMulEquivOfPath_symm_apply q.symm
      (fromPath (Path.Homotopic.Quotient.mk (circleLoop puncturedTorusBoundary)))
    rwa [Path.symm_symm] at this
  have hψg : ψ g = (Ψ _ _ q.symm).unop *
      ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) *
      (Ψ _ _ q).unop := by
    rw [hg, hloop, hmul, hmul, hℓ]
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc]
  refine ⟨(FreeGroupBasis.ofFreeGroup (Fin 2)).map (freeGroupQuarterTurn.trans ψ.symm), ?_, ?_, ?_⟩
  · rw [FreeGroupBasis.map_apply, FreeGroupBasis.ofFreeGroup_apply, MulEquiv.trans_apply,
      freeGroupQuarterTurn_of_zero, map_inv, ← hB, MulEquiv.symm_apply_apply]
  · rw [FreeGroupBasis.map_apply, FreeGroupBasis.ofFreeGroup_apply, MulEquiv.trans_apply,
      freeGroupQuarterTurn_of_one, ← hA, MulEquiv.symm_apply_apply]
  · set u := (Ψ _ _ q).unop with hu
    have hv : (Ψ _ _ q.symm).unop = u⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [hu, ← MulOpposite.unop_mul, hsymm, MulOpposite.unop_one]
    rw [hv] at hψg
    have hw : (FreeGroupBasis.ofFreeGroup (Fin 2)).map (freeGroupQuarterTurn.trans ψ.symm) 0 *
        (FreeGroupBasis.ofFreeGroup (Fin 2)).map (freeGroupQuarterTurn.trans ψ.symm) 1 *
        ((FreeGroupBasis.ofFreeGroup (Fin 2)).map (freeGroupQuarterTurn.trans ψ.symm) 0)⁻¹ *
        ((FreeGroupBasis.ofFreeGroup (Fin 2)).map (freeGroupQuarterTurn.trans ψ.symm) 1)⁻¹ =
        ψ.symm u * g * (ψ.symm u)⁻¹ := by
      apply ψ.injective
      simp only [FreeGroupBasis.map_apply, FreeGroupBasis.ofFreeGroup_apply,
        MulEquiv.trans_apply, freeGroupQuarterTurn_of_zero, freeGroupQuarterTurn_of_one, map_mul,
        map_inv, MulEquiv.apply_symm_apply, hψg, inv_inv]
      group
    rw [hw]
    exact hgrep.conj _

end FundamentalGroup
