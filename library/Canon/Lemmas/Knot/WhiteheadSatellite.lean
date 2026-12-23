/-
The Whitehead clasp in the solid torus and in tubes: it is tame, lies in no ball and is not
isotopic to the core, and a tube around a non-trivial knot carries it to a knot with that
companion.
-/
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Knot.Tame
import Canon.Lemmas.Knot.ClaspPattern
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.TubeTopology

/-!
# The Whitehead clasp: Whitehead doubles are satellites

The Whitehead clasp is the closed curve `t ↦ ((3π/2) sin t, 1/2 + cos t / 4 ± i sin 2t / 4)` in
the coordinates `ℝ × ℂ` of a solid torus.  This file proves the facts that make it a pattern and
make the untwisted Whitehead doubles of a non-trivial knot of the `3`-sphere satellite knots.
The statements are phrased with the constituents of those notions (tameness, embedded balls,
ambient isotopy, equivalence with the unknot), so that the file depends on neither definition.

## Main results

* `Knot.WhiteheadClasp.curve`, `Knot.WhiteheadClasp.tube`: the clasp as a closed curve of the
  model solid torus `S¹ × D²` and an explicit tube around it, an embedding of the solid torus
  into itself (`Knot.WhiteheadClasp.isEmbedding_tube`); hence the clasp is tame
  (`Knot.WhiteheadClasp.exists_isTube_range_curve`).
* `Knot.WhiteheadClasp.not_range_curve_subset_range`: the clasp is contained in no embedded
  ball.  The ball is lifted to the cover `ℝ × D²`; the lift that contains one lift of the clasp
  is disjoint from its translate by a full turn, which contains the next lift of the clasp; but
  the function `(θ, w) ↦ (2θ/3π)² + (4 Re w - 2)² - 1 + i (Im w ∓ (4/3π) θ (Re w - 1/2))`, which
  vanishes on the first lift only, winds once around the origin along the next one.
* `Knot.WhiteheadClasp.not_ambientIsotopic_range_curve_core`: the clasp is not ambient isotopic
  to the core, because it winds zero times around the solid torus.
* `Knot.WhiteheadClasp.not_range_tube_subset_range`: inside a tube around a knot of a Hausdorff
  `3`-manifold, the clasp lies in no embedded ball of the closed tube.
* `Knot.WhiteheadClasp.exists_isEmbedding_of_tube`: a knot isotopic to the clasp inside a tube
  around a knot isotopic to a non-trivial knot `K` of the `3`-sphere is the image of the clasp
  curve under an embedding of the solid torus whose core is a non-trivial knot, the image of `K`
  under a homeomorphism of the sphere.
-/

open Topology Set Metric Real

namespace Knot.WhiteheadClasp

open Knot.Pattern

/-! ### Real estimates -/

/-- If `a² + p² = s²` with `0 ≤ s ≤ 6/5`, then `|p| ≤ 6/5`. -/
theorem aux_bound {a p s : ℝ} (h : a ^ 2 + p ^ 2 = s ^ 2) (hs : 0 ≤ s) (hs2 : s ≤ 6 / 5) :
    -(6 / 5) ≤ p ∧ p ≤ 6 / 5 := by
  have h1 : p ^ 2 ≤ (6 / 5) ^ 2 := by nlinarith [sq_nonneg a]
  exact abs_le_of_sq_le_sq' h1 (by norm_num)

/-- If `a² + p² = s²` with `4/5 ≤ s` and `|a| ≤ 3/10`, then `|p| ≥ 74/100`. -/
theorem aux_far {a p s : ℝ} (h : a ^ 2 + p ^ 2 = s ^ 2) (hs : 4 / 5 ≤ s)
    (ha : -(3 / 10) ≤ a) (ha' : a ≤ 3 / 10) : p ≤ -(74 / 100) ∨ 74 / 100 ≤ p := by
  have h1 : 55 / 100 ≤ p ^ 2 := by nlinarith
  by_contra hne
  rw [not_or, not_le, not_le] at hne
  nlinarith [hne.1, hne.2]

/-- The overlap of the two loops of the clasp tube is excluded. -/
theorem aux_int {ε s s' a p p' v v' : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : 4 / 5 ≤ s) (hs2 : s ≤ 6 / 5) (hs' : 4 / 5 ≤ s') (hs2' : s' ≤ 6 / 5)
    (hsq : a ^ 2 + p ^ 2 = s ^ 2) (hsq' : a ^ 2 + p' ^ 2 = s' ^ 2) (hv : |v| ≤ 1) (hv' : |v'| ≤ 1)
    (m : ℤ) (hp : p = p' + m * (4 / 3))
    (hy : v / 10 + ε * a * p / 2 = v' / 10 + ε * a * p' / 2) : m = 0 := by
  have hv1 := abs_le.1 hv
  have hv1' := abs_le.1 hv'
  have hpb := aux_bound hsq (by linarith) hs2
  have hpb' := aux_bound hsq' (by linarith) hs2'
  have hm3 : m ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
    linarith [hpb.2, hpb'.1]
  have hm4 : -1 ≤ m := by
    by_contra h
    have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ (-2 : ℤ))
    linarith [hpb.1, hpb'.2]
  by_contra hne
  have hmm : (m : ℝ) = 1 ∨ (m : ℝ) = -1 := by
    have : m = 1 ∨ m = -1 := by omega
    rcases this with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hy'' : (v - v') / 10 = -(2 / 3) * (ε * m) * a := by
    have h1 : p' - p = -(m * (4 / 3)) := by linarith
    have h2 : (v - v') / 10 = ε * a * (p' - p) / 2 := by linarith
    rw [h2, h1]; ring
  have hem : ε * m = 1 ∨ ε * m = -1 := by
    rcases hε with h | h <;> rcases hmm with h' | h' <;> rw [h, h'] <;> norm_num
  have hab : -(3 / 10) ≤ a ∧ a ≤ 3 / 10 := by
    rcases hem with h | h <;> rw [h] at hy'' <;> constructor <;> linarith
  have hpl := aux_far hsq hs hab.1 hab.2
  have hpl' := aux_far hsq' hs' hab.1 hab.2
  rcases hmm with h | h <;> rw [h] at hp <;> rcases hpl with h1 | h1 <;>
    rcases hpl' with h2 | h2 <;> linarith [hpb.1, hpb.2, hpb'.1, hpb'.2]

/-- Injectivity of the clasp tube, in real coordinates. -/
theorem aux_inj {ε s c d v s' c' d' v' : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : 4 / 5 ≤ s) (hs2 : s ≤ 6 / 5) (hs' : 4 / 5 ≤ s') (hs2' : s' ≤ 6 / 5)
    (hcd : c ^ 2 + d ^ 2 = 1) (hcd' : c' ^ 2 + d' ^ 2 = 1) (hv : |v| ≤ 1) (hv' : |v'| ≤ 1)
    (m : ℤ) (hm : 3 * π / 2 * (s * d) = 3 * π / 2 * (s' * d') + m * (2 * π))
    (hx : 1 / 2 + s * c / 4 = 1 / 2 + s' * c' / 4)
    (hy : v / 10 + ε * (s * c) * (s * d) / 2 = v' / 10 + ε * (s' * c') * (s' * d') / 2) :
    s = s' ∧ c = c' ∧ d = d' ∧ v = v' := by
  have hpi : 0 < π := pi_pos
  have ha : s * c = s' * c' := by linarith
  have hp : s * d = s' * d' + m * (4 / 3) := by
    have h1 : 3 * π / 2 * (s * d - s' * d' - m * (4 / 3)) = 0 := by linarith
    have h2 : 3 * π / 2 ≠ 0 := by positivity
    have := (mul_eq_zero.1 h1).resolve_left h2
    linarith
  have hsq : (s * c) ^ 2 + (s * d) ^ 2 = s ^ 2 := by linear_combination s ^ 2 * hcd
  have hsq' : (s * c) ^ 2 + (s' * d') ^ 2 = s' ^ 2 := by
    rw [ha]; linear_combination s' ^ 2 * hcd'
  have hy2 : v / 10 + ε * (s * c) * (s * d) / 2 = v' / 10 + ε * (s * c) * (s' * d') / 2 := by
    rw [hy, ha]
  have hm0 : m = 0 := aux_int hε hs hs2 hs' hs2' hsq hsq' hv hv' m hp hy2
  subst hm0
  have hpp : s * d = s' * d' := by simpa using hp
  have hss : s = s' := by
    have h1 : s ^ 2 = s' ^ 2 := by rw [← hsq, ← hsq', hpp]
    have h2 : (s - s') * (s + s') = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  subst hss
  have hs0 : s ≠ 0 := by linarith
  have hc : c = c' := mul_left_cancel₀ hs0 ha
  have hd : d = d' := mul_left_cancel₀ hs0 hpp
  subst hc hd
  exact ⟨rfl, rfl, rfl, by linarith⟩

/-- The disc coordinate of the clasp tube has modulus at most `1`. -/
theorem aux_norm {ε s c d v : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : 4 / 5 ≤ s) (hs2 : s ≤ 6 / 5)
    (hcd : c ^ 2 + d ^ 2 = 1) (hv : |v| ≤ 1) :
    ‖(⟨1 / 2 + s * c / 4, v / 10 + ε * (s * c) * (s * d) / 2⟩ : ℂ)‖ ≤ 1 := by
  have hsq : (s * c) ^ 2 + (s * d) ^ 2 = s ^ 2 := by linear_combination s ^ 2 * hcd
  have hv1 := abs_le.1 hv
  generalize s * c = a at *
  generalize s * d = p at *
  have hs2sq : s ^ 2 ≤ 36 / 25 := by nlinarith
  have hab : -(6 / 5) ≤ a ∧ a ≤ 6 / 5 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p]) (by norm_num)
  have hap : -(18 / 25) ≤ a * p ∧ a * p ≤ 18 / 25 := by
    constructor <;> nlinarith [sq_nonneg (a - p), sq_nonneg (a + p)]
  have hy : -(46 / 100) ≤ v / 10 + ε * a * p / 2 ∧ v / 10 + ε * a * p / 2 ≤ 46 / 100 := by
    rcases hε with h | h <;> rw [h] <;> constructor <;> nlinarith [hap.1, hap.2]
  have hx : 2 / 10 ≤ 1 / 2 + a / 4 ∧ 1 / 2 + a / 4 ≤ 8 / 10 := by
    constructor <;> linarith [hab.1, hab.2]
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  nlinarith [hx.1, hx.2, hy.1, hy.2]

/-! ### The clasp curve and a tube around it -/

/-- A complex number is a continuous function of its real and imaginary parts. -/
theorem continuous_complex_mk {T : Type*} [TopologicalSpace T] {x y : T → ℝ} (hx : Continuous x)
    (hy : Continuous y) : Continuous fun t => (⟨x t, y t⟩ : ℂ) := by
  have h : (fun t => (⟨x t, y t⟩ : ℂ)) = fun t => Complex.equivRealProdCLM.symm (x t, y t) := by
    funext t
    rfl
  rw [h]
  fun_prop

/-- The sign of a clasp: `1` for `true` and `-1` for `false`. -/
def claspSign (b : Bool) : ℝ := if b then 1 else -1

/-- The sign of a clasp is `1` or `-1`. -/
theorem claspSign_eq (b : Bool) : claspSign b = 1 ∨ claspSign b = -1 := by
  cases b <;> simp [claspSign]

/-- The scale factor `1 + Re w / 5` of the clasp tube lies between `4/5` and `6/5`. -/
theorem scale_mem (w : closedBall (0 : ℂ) 1) :
    4 / 5 ≤ 1 + (w : ℂ).re / 5 ∧ 1 + (w : ℂ).re / 5 ≤ 6 / 5 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 w.2))
  constructor <;> linarith [h1.1, h1.2]

/-- A tube around the Whitehead clasp in the solid torus `S¹ × D²`.  With `s = 1 + Re w / 5`, the
point `(z, w)` goes to the point with circle coordinate `exp (i (3π/2) s Im z)` and disc
coordinate `1/2 + s Re z / 4 + i (Im w / 10 ± s² Re z Im z / 2)`. -/
noncomputable def tube (b : Bool) (p : Circle × closedBall (0 : ℂ) 1) :
    Circle × closedBall (0 : ℂ) 1 :=
  (Circle.exp (3 * π / 2 * ((1 + (p.2 : ℂ).re / 5) * (p.1 : ℂ).im)),
    ⟨⟨1 / 2 + (1 + (p.2 : ℂ).re / 5) * (p.1 : ℂ).re / 4,
      (p.2 : ℂ).im / 10 + claspSign b * ((1 + (p.2 : ℂ).re / 5) * (p.1 : ℂ).re) *
        ((1 + (p.2 : ℂ).re / 5) * (p.1 : ℂ).im) / 2⟩,
      mem_closedBall_zero_iff.2 (aux_norm (claspSign_eq b) (scale_mem p.2).1
        (scale_mem p.2).2 (circle_re_im p.1).2.2 (closedBall_re_im p.2).2)⟩)

/-- The clasp tube is continuous. -/
theorem continuous_tube (b : Bool) : Continuous (tube b) := by
  have h1 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have c1 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1 : ℂ).re :=
    Complex.continuous_re.comp h1
  have d1 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1 : ℂ).im :=
    Complex.continuous_im.comp h1
  have c2 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ).re :=
    Complex.continuous_re.comp h2
  have d2 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ).im :=
    Complex.continuous_im.comp h2
  unfold tube
  refine Continuous.prodMk (Circle.exp.continuous.comp (by fun_prop)) (Continuous.subtype_mk ?_ _)
  exact continuous_complex_mk (by fun_prop) (by fun_prop)

/-- The clasp tube is injective. -/
theorem injective_tube (b : Bool) : Function.Injective (tube b) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h1 : Circle.exp (3 * π / 2 * ((1 + (w : ℂ).re / 5) * (z : ℂ).im)) =
      Circle.exp (3 * π / 2 * ((1 + (w' : ℂ).re / 5) * (z' : ℂ).im)) := congrArg Prod.fst h
  have h2 := congrArg (fun q : Circle × closedBall (0 : ℂ) 1 => (q.2 : ℂ)) h
  have hx := congrArg Complex.re h2
  have hy := congrArg Complex.im h2
  simp only [tube] at hx hy
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨hs, hc, hd, hv⟩ := aux_inj (claspSign_eq b) (scale_mem w).1
    (scale_mem w).2 (scale_mem w').1 (scale_mem w').2 (circle_re_im z).2.2
    (circle_re_im z').2.2 (closedBall_re_im w).2 (closedBall_re_im w').2 m hm hx hy
  have hz : z = z' := Circle.coe_injective (Complex.ext hc hd)
  have hw : w = w' := Subtype.ext (Complex.ext (by linarith) hv)
  rw [hz, hw]

/-- The clasp tube is a topological embedding. -/
theorem isEmbedding_tube (b : Bool) : IsEmbedding (tube b) :=
  ((continuous_tube b).isClosedEmbedding (injective_tube b)).isEmbedding

/-- The Whitehead clasp as a closed curve in the solid torus `S¹ × D²`: the point `z = exp (i t)`
of the circle goes to the point with circle coordinate `exp (i (3π/2) sin t)` and disc coordinate
`1/2 + cos t / 4 ± i sin t cos t / 2`.  It is the core curve of the clasp tube. -/
noncomputable def curve (b : Bool) (z : Circle) : Circle × closedBall (0 : ℂ) 1 :=
  tube b (z, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- The circle coordinate of the clasp curve. -/
theorem curve_fst (b : Bool) (z : Circle) :
    (curve b z).1 = Circle.exp (3 * π / 2 * (z : ℂ).im) := by
  simp [curve, tube]

/-- The real part of the disc coordinate of the clasp curve. -/
theorem curve_snd_re (b : Bool) (z : Circle) :
    ((curve b z).2 : ℂ).re = 1 / 2 + (z : ℂ).re / 4 := by
  simp [curve, tube]

/-- The imaginary part of the disc coordinate of the clasp curve. -/
theorem curve_snd_im (b : Bool) (z : Circle) :
    ((curve b z).2 : ℂ).im = claspSign b * (z : ℂ).re * (z : ℂ).im / 2 := by
  simp [curve, tube]

/-- The clasp curve is continuous. -/
theorem continuous_curve (b : Bool) : Continuous (curve b) :=
  (continuous_tube b).comp (continuous_id.prodMk continuous_const)

/-- The clasp curve is injective: the clasp is a simple closed curve. -/
theorem injective_curve (b : Bool) : Function.Injective (curve b) := fun _ _ h =>
  congrArg Prod.fst (injective_tube b h)

/-- The clasp tube maps the core circle of the solid torus onto the clasp curve. -/
theorem tube_image_core (b : Bool) :
    tube b '' {p | (p.2 : ℂ) = 0} = range (curve b) := by
  ext q
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
    rw [hw']
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl⟩

/-- The clasp curve is tame in the solid torus. -/
theorem exists_isTube_range_curve (b : Bool) : ∃ ν, IsTube (range (curve b)) ν :=
  exists_isTube_of_isEmbedding_solidTorus (isEmbedding_tube b) (tube_image_core b)

/-- The real part of the point `exp (i t)` of the circle. -/
theorem circle_exp_re (t : ℝ) : (Circle.exp t : ℂ).re = cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the point `exp (i t)` of the circle. -/
theorem circle_exp_im (t : ℝ) : (Circle.exp t : ℂ).im = sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The clasp curve at the point `exp (i t)` of the circle: its circle coordinate is
`exp (i (3π/2) sin t)` and its disc coordinate is `1/2 + cos t / 4 ± i sin (2t) / 4`. -/
theorem curve_exp (b : Bool) (t : ℝ) :
    (curve b (Circle.exp t)).1 = Circle.exp (3 * π / 2 * sin t) ∧
      ((curve b (Circle.exp t)).2 : ℂ) =
        ⟨1 / 2 + cos t / 4, claspSign b * sin (2 * t) / 4⟩ := by
  refine ⟨by rw [curve_fst, circle_exp_im], Complex.ext ?_ ?_⟩
  · rw [curve_snd_re, circle_exp_re]
  · rw [curve_snd_im, circle_exp_re, circle_exp_im, sin_two_mul]
    ring

/-- The clasp curve as an explicit subset of the solid torus: the points with circle coordinate
`exp (i (3π/2) sin t)` and disc coordinate `1/2 + cos t / 4 ± i sin (2t) / 4`, for real `t`. -/
theorem range_curve_eq_setOf (b : Bool) :
    range (curve b) = {p | ∃ t : ℝ, p.1 = Circle.exp (3 * π / 2 * sin t) ∧
      (p.2 : ℂ) = ⟨1 / 2 + cos t / 4, claspSign b * sin (2 * t) / 4⟩} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, curve_exp b t⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨Circle.exp t, Prod.ext ((curve_exp b t).1.trans h1.symm)
      (Subtype.ext ((curve_exp b t).2.trans h2.symm))⟩

/-! ### The clasp is not isotopic to the core -/

/-- The clasp curve is not ambient isotopic, inside the solid torus, to the core circle
`S¹ × {0}`: it does not wind around the solid torus, whereas the core winds once. -/
theorem not_ambientIsotopic_range_curve_core (b : Bool) :
    ¬ AmbientIsotopic (range (curve b))
      {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} :=
  not_ambientIsotopic_core_of_fst_eq_exp (continuous_curve b) (injective_curve b)
    (θ := fun z => 3 * π / 2 * (z : ℂ).im)
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)) (curve_fst b)

/-! ### The clasp lies in no ball -/

/-- Two real numbers with `c² + u² = 1` are the cosine and the sine of an angle. -/
theorem exists_cos_sin_eq {c u : ℝ} (h : c ^ 2 + u ^ 2 = 1) : ∃ t : ℝ, cos t = c ∧ sin t = u := by
  obtain ⟨z, hz1, hz2⟩ := exists_circle_re_im h
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨t, by rw [← circle_exp_re, hz1], by rw [← circle_exp_im, hz2]⟩

/-- The quadratic `2/3 cos² t + 16/9 sin t + 8/3 sin² t` is positive. -/
theorem aux_pos (t : ℝ) : 0 < 2 / 3 * cos t ^ 2 + 16 / 9 * sin t + 8 / 3 * sin t ^ 2 := by
  nlinarith [sq_nonneg (sin t + 4 / 9), sin_sq_add_cos_sq t]

/-- The clasp curve is contained in no embedded ball of the solid torus: it is not inside the
image of any embedding of the closed unit ball of a real normed space.

Lift the circle coordinate of the ball to the real line.  The two lifts of the clasp that differ
by one turn lie in disjoint lifts of the ball; but they are linked: a function that vanishes
exactly on the first lift winds once around the origin along the second. -/
theorem not_range_curve_subset_range (b : Bool) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β : closedBall (0 : E) 1 → Circle × closedBall (0 : ℂ) 1}
    (hβ : IsEmbedding β) : ¬ range (curve b) ⊆ range β := by
  intro hsub
  have hpi : 0 < π := pi_pos
  have hε := claspSign_eq b
  -- the clasp, seen in the ball
  let φ := hβ.toHomeomorph
  let δ : Circle → closedBall (0 : E) 1 := fun z => φ.symm ⟨curve b z, hsub ⟨z, rfl⟩⟩
  have hδ : Continuous δ := φ.symm.continuous.comp ((continuous_curve b).subtype_mk _)
  have hβδ : ∀ z, β (δ z) = curve b z := by
    intro z
    have h1 : φ (δ z) = ⟨curve b z, hsub ⟨z, rfl⟩⟩ := φ.apply_symm_apply _
    exact congrArg Subtype.val h1
  -- a lift of the circle coordinate of the ball
  obtain ⟨Θ, hΘc, hΘb⟩ := Circle.exists_lift_closedBall (N := fun y => (β y).1)
    (continuous_fst.comp hβ.continuous)
  -- along the clasp the lift is `(3π/2) sin t` up to a constant number of turns
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add
    (f := fun t : ℝ => Θ (δ (Circle.exp t))) (g := fun t : ℝ => 3 * π / 2 * sin t)
    (hΘc.comp (hδ.comp Circle.exp.continuous)) (continuous_const.mul continuous_sin)
    (fun t => by rw [hΘb, hβδ, curve_fst, circle_exp_im])
  -- a function on the ball that vanishes exactly on the lift of the clasp one turn below
  let G₀ : closedBall (0 : E) 1 → ℂ := fun y =>
    ⟨(2 * (Θ y + 2 * π - m * (2 * π)) / (3 * π)) ^ 2 + (4 * (((β y).2 : ℂ).re - 1 / 2)) ^ 2 - 1,
      ((β y).2 : ℂ).im - claspSign b * (4 / (3 * π)) * (Θ y + 2 * π - m * (2 * π)) *
        (((β y).2 : ℂ).re - 1 / 2)⟩
  have hG₀ : Continuous G₀ := by
    have h2 : Continuous fun y : closedBall (0 : E) 1 => ((β y).2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp hβ.continuous)
    have h3 : Continuous fun y : closedBall (0 : E) 1 => ((β y).2 : ℂ).re :=
      Complex.continuous_re.comp h2
    have h4 : Continuous fun y : closedBall (0 : E) 1 => ((β y).2 : ℂ).im :=
      Complex.continuous_im.comp h2
    exact continuous_complex_mk (by fun_prop) (by fun_prop)
  have hG₀0 : ∀ y, G₀ y ≠ 0 := by
    intro y hy
    have hre : (2 * (Θ y + 2 * π - m * (2 * π)) / (3 * π)) ^ 2 +
        (4 * (((β y).2 : ℂ).re - 1 / 2)) ^ 2 - 1 = 0 := congrArg Complex.re hy
    have him : ((β y).2 : ℂ).im - claspSign b * (4 / (3 * π)) * (Θ y + 2 * π - m * (2 * π)) *
        (((β y).2 : ℂ).re - 1 / 2) = 0 := congrArg Complex.im hy
    obtain ⟨t₀, hc, hu⟩ := exists_cos_sin_eq
      (c := 4 * (((β y).2 : ℂ).re - 1 / 2)) (u := 2 * (Θ y + 2 * π - m * (2 * π)) / (3 * π))
      (by linarith)
    have hθ : 3 * π / 2 * sin t₀ = Θ y + 2 * π - m * (2 * π) := by
      rw [hu]
      field_simp
    -- the point of the ball is on the clasp
    have e1 : β y = curve b (Circle.exp t₀) := by
      refine Prod.ext ?_ (Subtype.ext (Complex.ext ?_ ?_))
      · rw [curve_fst, circle_exp_im, ← hΘb, hθ]
        exact Circle.exp_eq_exp.2 ⟨m - 1, by push_cast; ring⟩
      · rw [curve_snd_re, circle_exp_re, hc]
        ring
      · rw [curve_snd_im, circle_exp_re, circle_exp_im, hc, hu]
        have h5 : ((β y).2 : ℂ).im = claspSign b * (4 / (3 * π)) * (Θ y + 2 * π - m * (2 * π)) *
            (((β y).2 : ℂ).re - 1 / 2) := by linarith
        rw [h5]
        field_simp
    have e2 : y = δ (Circle.exp t₀) := hβ.injective (e1.trans (hβδ _).symm)
    have e3 : Θ y = 3 * π / 2 * sin t₀ + m * (2 * π) := by
      rw [e2]
      exact hm t₀
    linarith
  -- the function along the clasp
  have hloop : ∀ t : ℝ, G₀ (δ (Circle.exp t)) =
      ⟨16 / 9 + 8 / 3 * sin t, -(claspSign b * (2 / 3) * cos t)⟩ := by
    intro t
    have h1 : Θ (δ (Circle.exp t)) = 3 * π / 2 * sin t + m * (2 * π) := hm t
    have h2 : 2 * (Θ (δ (Circle.exp t)) + 2 * π - m * (2 * π)) / (3 * π) = sin t + 4 / 3 := by
      rw [h1]
      field_simp
      ring
    have h3 : claspSign b * (4 / (3 * π)) * (Θ (δ (Circle.exp t)) + 2 * π - m * (2 * π)) =
        claspSign b * (2 * sin t + 8 / 3) := by
      rw [h1]
      field_simp
      ring
    refine Complex.ext ?_ ?_
    · change (2 * (Θ (δ (Circle.exp t)) + 2 * π - m * (2 * π)) / (3 * π)) ^ 2 +
        (4 * (((β (δ (Circle.exp t))).2 : ℂ).re - 1 / 2)) ^ 2 - 1 = 16 / 9 + 8 / 3 * sin t
      rw [h2, hβδ, curve_snd_re, circle_exp_re]
      linear_combination sin_sq_add_cos_sq t
    · change ((β (δ (Circle.exp t))).2 : ℂ).im - claspSign b * (4 / (3 * π)) *
        (Θ (δ (Circle.exp t)) + 2 * π - m * (2 * π)) *
          (((β (δ (Circle.exp t))).2 : ℂ).re - 1 / 2) = -(claspSign b * (2 / 3) * cos t)
      rw [h3, hβδ, curve_snd_re, curve_snd_im, circle_exp_re, circle_exp_im]
      ring
  -- normalise the function to the circle and lift it
  obtain ⟨ν, hνc, hν⟩ := Circle.exists_lift_closedBall
    (N := fun y => Circle.ofConjDivSelf (G₀ y) (hG₀0 y))
    (Continuous.subtype_mk ((Complex.continuous_conj.comp hG₀).div hG₀ hG₀0) _)
  -- the angle along the clasp, corrected by two turns, changes by two full turns
  let u : ℝ → ℝ := fun t => ν (δ (Circle.exp t)) + claspSign b * (2 * t)
  have hu : Continuous u :=
    (hνc.comp (hδ.comp Circle.exp.continuous)).add
      (continuous_const.mul (continuous_const.mul continuous_id))
  have hu2 : u (2 * π) = u 0 + claspSign b * (4 * π) := by
    simp only [u]
    rw [Circle.exp_two_pi, Circle.exp_zero]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) * (2 * π) ∈ uIcc (u 0) (u (2 * π)) := by
    have h2pi : 0 < 2 * π := by positivity
    have h1 := Int.floor_le (u 0 / (2 * π))
    have h2 := Int.lt_floor_add_one (u 0 / (2 * π))
    rw [le_div_iff₀ h2pi] at h1
    rw [div_lt_iff₀ h2pi] at h2
    rcases hε with h | h
    · refine ⟨⌊u 0 / (2 * π)⌋ + 1, mem_uIcc.2 (Or.inl ⟨?_, ?_⟩)⟩
      · push_cast
        linarith
      · rw [hu2, h]
        push_cast
        linarith
    · refine ⟨⌊u 0 / (2 * π)⌋, mem_uIcc.2 (Or.inr ⟨?_, h1⟩)⟩
      rw [hu2, h]
      linarith
  -- so at some parameter the function is real up to the turning of the clasp: a contradiction
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hu.continuousOn hk
  have hνt : ν (δ (Circle.exp t)) = k * (2 * π) - claspSign b * (2 * t) := by
    simp only [u] at ht
    linarith
  have hcos : cos (ν (δ (Circle.exp t))) = cos (2 * t) := by
    rw [hνt, cos_int_mul_two_pi_sub]
    rcases hε with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, cos_neg]
  have hsin : sin (ν (δ (Circle.exp t))) = -(claspSign b * sin (2 * t)) := by
    rw [hνt, sin_int_mul_two_pi_sub]
    rcases hε with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, sin_neg, neg_one_mul]
  have hmul : (Circle.exp (ν (δ (Circle.exp t))) : ℂ) * G₀ (δ (Circle.exp t)) =
      starRingEnd ℂ (G₀ (δ (Circle.exp t))) := by
    rw [hν, Circle.ofConjDivSelf_coe, div_mul_cancel₀ _ (hG₀0 _)]
  rw [hloop] at hmul
  have hre : cos (2 * t) * (16 / 9 + 8 / 3 * sin t) -
      -(claspSign b * sin (2 * t)) * -(claspSign b * (2 / 3) * cos t) =
        16 / 9 + 8 / 3 * sin t := by
    have h := congrArg Complex.re hmul
    rwa [Complex.mul_re, circle_exp_re, circle_exp_im, hcos, hsin, Complex.conj_re] at h
  have him : cos (2 * t) * -(claspSign b * (2 / 3) * cos t) +
      -(claspSign b * sin (2 * t)) * (16 / 9 + 8 / 3 * sin t) =
        claspSign b * (2 / 3) * cos t := by
    have h := congrArg Complex.im hmul
    rwa [Complex.mul_im, circle_exp_re, circle_exp_im, hcos, hsin, Complex.conj_im, neg_neg] at h
  rw [cos_two_mul, sin_two_mul] at hre him
  have hP : 2 / 3 * cos t ^ 2 + 16 / 9 * sin t + 8 / 3 * sin t ^ 2 = 0 := by
    rcases hε with h | h <;> rw [h] at hre him
    · linear_combination (-(sin t / 2)) * hre + (-(cos t / 2)) * him -
        (2 / 3 * cos t ^ 2) * sin_sq_add_cos_sq t
    · linear_combination (-(sin t / 2)) * hre + (cos t / 2) * him -
        (2 / 3 * cos t ^ 2) * sin_sq_add_cos_sq t
  linarith [aux_pos t]

/-! ### The clasp inside a tube -/

open scoped Manifold

/-- The solid torus of a tube carries the clasp curve of the model solid torus to the Whitehead
clasp inside the tube. -/
theorem solidTorusMap_curve_exp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (i : Fin n) (b : Bool) (t : ℝ) :
    T.solidTorusMap i ((curve b (Circle.exp t)).2, (curve b (Circle.exp t)).1) =
      T i (3 * π / 2 * sin t, ⟨1 / 2 + cos t / 4, claspSign b * sin (2 * t) / 4⟩) := by
  obtain ⟨h1, h2⟩ := curve_exp b t
  rw [h1, T.solidTorusMap_exp, h2]

/-- Inside a tube around a knot of a Hausdorff `3`-manifold, the Whitehead clasp lies in no
embedded ball of the closed tube: no embedding of a closed ball into the manifold with image in
the closed tube has the clasp in its image. -/
theorem not_range_tube_subset_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {K : Link (𝓡 3) M 1} (T : Tube K)
    (b : Bool) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : closedBall (0 : E) 1 → M} (hβ : IsEmbedding β) (hβT : range β ⊆ T.closedTube) :
    ¬ range (fun t : ℝ =>
        T 0 (3 * π / 2 * sin t, ⟨1 / 2 + cos t / 4, claspSign b * sin (2 * t) / 4⟩)) ⊆
      range β := by
  intro hsub
  have hemb : IsEmbedding (T.solidTorusMap 0) := (T.isClosedEmbedding_solidTorusMap 0).isEmbedding
  have hrange : ∀ x, β x ∈ range (T.solidTorusMap 0) := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (T.iUnion_range_solidTorusMap ▸ hβT ⟨x, rfl⟩)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hi
  -- the ball, read in the model solid torus
  let φ := hemb.toHomeomorph
  let β' : closedBall (0 : E) 1 → Circle × closedBall (0 : ℂ) 1 := fun x =>
    Prod.swap (φ.symm ⟨β x, hrange x⟩)
  have hβ' : IsEmbedding β' :=
    (Homeomorph.prodComm _ _).isEmbedding.comp (φ.symm.isEmbedding.comp (hβ.codRestrict _ hrange))
  have hβ'β : ∀ x, T.solidTorusMap 0 ((β' x).2, (β' x).1) = β x := by
    intro x
    have h1 : φ (φ.symm ⟨β x, hrange x⟩) = ⟨β x, hrange x⟩ := φ.apply_symm_apply _
    exact congrArg Subtype.val h1
  refine not_range_curve_subset_range b hβ' ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨x, hx⟩ := hsub ⟨t, rfl⟩
  have h2 := T.injective_solidTorusMap 0
    ((hβ'β x).trans (hx.trans (solidTorusMap_curve_exp T 0 b t).symm))
  exact ⟨x, Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)⟩

/-- Let `K` be a non-trivial knot of the `3`-sphere: its image is tame and no homeomorphism of
the sphere maps it onto the round circle.  Let `T` be a tube around a knot isotopic to `K`, and
let `D` be a knot isotopic to the Whitehead clasp inside `T`.  Then the image of `D` is the image
of the clasp curve of the model solid torus under an embedding of the solid torus whose core
circle goes to a non-trivial knot. -/
theorem exists_isEmbedding_of_tube
    {K K' D D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hKK' : K.IsotopicB K')
    (T : Tube K') (b : Bool)
    (hD' : ∀ t, D' 0 t =
      T 0 (3 * π / 2 * sin t, ⟨1 / 2 + cos t / 4, claspSign b * sin (2 * t) / 4⟩))
    (hDD' : D.IsotopicB D')
    (hK : IsTame K.carrier ∧ ¬ CoarseEquivalent K.carrier sphereUnknot) :
    ∃ e : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧
        (IsTame (e '' {p | (p.2 : ℂ) = 0}) ∧
          ¬ CoarseEquivalent (e '' {p | (p.2 : ℂ) = 0}) sphereUnknot) ∧
        D.carrier = e '' range (curve b) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨f, hf⟩ := hKK'.coarseEquivalent_carrier_sphere
  obtain ⟨g, hg⟩ := hDD'.coarseEquivalent_carrier_sphere
  -- the tube around `K'`, as an embedding of the model solid torus
  let e : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => T.solidTorusMap 0 (p.2, p.1)
  have hemb : IsEmbedding e :=
    (T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp (Homeomorph.prodComm _ _).isEmbedding
  -- the core of the tube is `K'`
  have hcore : e '' {p | (p.2 : ℂ) = 0} = K'.carrier := by
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      refine mem_iUnion.2 ⟨0, Complex.arg (z : ℂ), ?_⟩
      change K' 0 _ = T 0 (Complex.arg (z : ℂ), (w : ℂ))
      rw [hw', T.core]
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨(Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩), rfl,
        (T.solidTorusMap_exp 0 _ t).trans (T.core 0 t)⟩
  -- the clasp goes to `D'`
  have hclasp : ∀ t : ℝ, e (curve b (Circle.exp t)) = D' 0 t := fun t =>
    (solidTorusMap_curve_exp T 0 b t).trans (hD' t).symm
  have hD : e '' range (curve b) = D'.carrier := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact mem_iUnion.2 ⟨0, t, (hclasp t).symm⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨_, ⟨Circle.exp t, rfl⟩, hclasp t⟩
  refine ⟨g.symm ∘ e, g.symm.isEmbedding.comp hemb, ?_, ?_⟩
  · -- the companion `g⁻¹ (K')` is the image of `K` under a homeomorphism of the sphere
    rw [image_comp, hcore, ← hf]
    obtain ⟨⟨ν, hν, hνK, -⟩, hK2⟩ := hK
    refine ⟨IsTame.of_isEmbedding ((g.symm.isEmbedding.comp f.isEmbedding).comp hν)
      (by rw [← hνK]; simp only [image_comp]), ?_⟩
    rintro ⟨φ, hφ⟩
    refine hK2 ⟨(f.trans g.symm).trans φ, ?_⟩
    rw [← hφ]
    simp only [← image_comp]
    rfl
  · rw [image_comp, hD, ← hg, Homeomorph.image_symm, Homeomorph.preimage_image]

end Knot.WhiteheadClasp
