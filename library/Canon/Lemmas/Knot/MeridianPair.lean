/-
The link formed by a component of a link and its meridian; its linking number for the great circle.
The meridian and the longitude of the trefoil.
-/
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.MeridianPairDefs
import Canon.Lemmas.Knot.TorusKnotMeridian
import Canon.Lemmas.Knot.TubeFlip

/-!
# The meridian pair of a tube

A tube around a link gives, for each component, the link with two components formed by that
component and its meridian.  For the twisted tubes of the great circle of the 3-sphere this link
is isotopic to the complex Hopf link, so that the meridian has linking number `+1` with the great
circle; the meridian of the conjugate tube runs the other way and has linking number `-1`.

The last section is about the meridian and the longitude of the trefoil `T(2, 3)` in the group
`⟨x, y | x² = y³⟩` of the knot: the meridian is `x ^ i * y ^ j` with `i` odd and `j` prime to `3`
(`Canon.Lemmas.Knot.TorusKnotMeridian`), and the longitude is `x²` times a power of the meridian.
The permutations `x ↦ (0 1)(2 3)`, `y ↦ (1 2 4)` of five points show that the meridian does not
commute with a conjugate of the longitude, and the matrices `x ↦ [0, -1; 1, 0]`,
`y ↦ [0, -1; 1, 1]` of `SL(2, ℤ)`, in which the meridian is parabolic, show that the boundary
torus of a tube is incompressible.  The winding number pins the meridian down to `x y⁻¹`, and
the generators `x y⁻¹` and `y² x⁻¹` give the presentation `⟨x, y | x y x = y x y⟩` of the group,
in which the meridian is `x` and the longitude of the zero-framed tube is `x⁻³ y x y⁻¹ x y`.

## Main definitions

* `Knot.Tube.meridianPair`: the link formed by a component of a link and its meridian with respect
  to a tube.

## Main results

* `Knot.SphereTube.isotopic_meridianPair_complexHopf`: the great circle with the meridian of a
  twisted tube is isotopic to the complex Hopf link.
* `Knot.SphereTube.sphereLinkingNumber_meridianPair_tube`,
  `Knot.SphereTube.sphereLinkingNumber_meridianPair_conj_tube`: the linking numbers `+1` and `-1`.
* `Knot.TorusKnotTube.exists_not_commute_conj_parallel_two_three`: the meridian of the zero-framed
  tube of the trefoil does not commute with some conjugate of the parallel of that tube.
* `Knot.TorusKnotTube.fromPath_torusLoop_eq_one_iff_two_three`: a loop on the boundary torus of a
  tube of the trefoil that winds `p` times around the meridian and `q` times along the parallel is
  null-homotopic in the complement only for `p = q = 0`.
* `Knot.TorusKnotTube.exists_braid_generators_two_three`: the group of the trefoil has the
  presentation `⟨x, y | x y x = y x y⟩` in which the meridian of the zero-framed tube is `x` and
  its parallel is `x⁻³ y x y⁻¹ x y`.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot

namespace SphereTube

/-- The curves of the isotopy from the great circle with the meridian of a twisted tube to the
complex Hopf link: the component `0` is the great circle `t ↦ (e^{it}, 0)` and the component `1`
is the circle `t ↦ (cos s, sin s · e^{it})` with `s = Kirby.hopfAngle u` going from `π/4` to
`π/2`. -/
def meridianFamily (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint (Kirby.hopfRadiusFst u i) (Kirby.hopfRadiusSnd u i) (if i = 0 then t else 0) t

/-- The curves of the isotopy depend smoothly on the time and on the parameter. -/
theorem contDiff_meridianFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => meridianFamily p.1 i p.2 := by
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ => Kirby.hopfAngle p.1 := by
    unfold Kirby.hopfAngle
    exact contDiff_const.add (contDiff_const.mul contDiff_fst)
  unfold meridianFamily
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Kirby.hopfRadiusFst_zero, Kirby.hopfRadiusSnd_zero, if_true]
    exact Knot.torusPoint.contDiff contDiff_const contDiff_const contDiff_snd contDiff_snd
  · simp only [Kirby.hopfRadiusFst_one, Kirby.hopfRadiusSnd_one, one_ne_zero, if_false]
    exact Knot.torusPoint.contDiff (contDiff_cos.comp hang) (contDiff_sin.comp hang)
      contDiff_const contDiff_snd

/-- The curves of the isotopy are injective modulo the period and the two components are
disjoint. -/
theorem meridianFamily_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) (s t : ℝ)
    (h : meridianFamily u i s = meridianFamily u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hsin := Kirby.sin_hopfAngle_pos hu
  have hcross : ∀ s t : ℝ, meridianFamily u 0 s ≠ meridianFamily u 1 t := by
    intro s t h
    unfold meridianFamily at h
    rw [Kirby.hopfRadiusFst_zero, Kirby.hopfRadiusSnd_zero, Kirby.hopfRadiusFst_one,
      Kirby.hopfRadiusSnd_one] at h
    have h2 := congrFun (congrArg (⇑) h) 2
    have h3 := congrFun (congrArg (⇑) h) 3
    simp only [Knot.torusPoint.apply_two, Knot.torusPoint.apply_three, zero_mul] at h2 h3
    have hc : cos t = 0 := by
      rcases mul_eq_zero.1 h2.symm with h0 | h0
      · exact absurd h0 hsin.ne'
      · exact h0
    have hs : sin t = 0 := by
      rcases mul_eq_zero.1 h3.symm with h0 | h0
      · exact absurd h0 hsin.ne'
      · exact h0
    have h1 := sin_sq_add_cos_sq t
    rw [hc, hs] at h1
    norm_num at h1
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    unfold meridianFamily at h
    rw [Kirby.hopfRadiusFst_zero, Kirby.hopfRadiusSnd_zero, if_pos rfl, if_pos rfl] at h
    rcases (Knot.torusPoint.eq_iff.1 h).1 with h0 | h0
    · exact absurd h0 one_ne_zero
    · exact ⟨rfl, h0⟩
  · intro h
    exact absurd h (hcross s t)
  · intro h
    exact absurd h.symm (hcross t s)
  · intro h
    unfold meridianFamily at h
    rw [Kirby.hopfRadiusFst_one, Kirby.hopfRadiusSnd_one] at h
    rcases (Knot.torusPoint.eq_iff.1 h).2 with h0 | h0
    · exact absurd h0 hsin.ne'
    · exact ⟨rfl, h0⟩

/-- The point at the parameter `t` of the meridian of the `k` times twisted tube of the great
circle. -/
theorem tubeFun_zero_exp (k : ℤ) (t : ℝ) :
    tubeFun k (0, Complex.exp (t * Complex.I)) = (√2)⁻¹ • !₂[1, 0, cos t, sin t] := by
  have hrho : rho (0, Complex.exp (t * Complex.I)) = √2 := by
    unfold rho
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num
  have htw : twist k (0, Complex.exp (t * Complex.I)) = Complex.exp (t * Complex.I) := by
    unfold twist
    simp
  unfold tubeFun
  rw [hrho, htw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

/-- The great circle together with the meridian of its `k` times twisted tube is isotopic to the
complex Hopf link: the meridian `t ↦ (1, e^{it}) / √2` moves to the circle `t ↦ (0, e^{it})`
through the circles `t ↦ (cos s, sin s · e^{it})`, in the complement of the great circle. -/
theorem isotopic_meridianPair_complexHopf (k : ℤ) :
    ((tube k).meridianPair 0).IsotopicB Kirby.complexHopf := by
  refine Knot.Link.isotopic_of_sphereCurveFamily _ _ meridianFamily contDiff_meridianFamily
    (fun u _ i t => Knot.torusPoint.mem_sphere _ t (Kirby.hopfRadius_sq u i)) ?_ ?_
    (fun u hu => meridianFamily_injective hu) ?_ ?_
  · intro u _
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · have h := Knot.torusPoint.add_int_mul_two_pi (Kirby.hopfRadiusFst u 0)
        (Kirby.hopfRadiusSnd u 0) t t 1 1
      simp only [Int.cast_one, one_mul] at h
      unfold meridianFamily
      rw [if_pos rfl, if_pos rfl]
      exact h
    · have h := Knot.torusPoint.add_int_mul_two_pi (Kirby.hopfRadiusFst u 1)
        (Kirby.hopfRadiusSnd u 1) 0 t 0 1
      simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at h
      unfold meridianFamily
      rw [if_neg one_ne_zero, if_neg one_ne_zero]
      exact h
  · intro u hu
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · unfold meridianFamily
      simp only [if_true]
      exact Knot.torusPoint.deriv_ne_zero (hasDerivAt_id t) (hasDerivAt_id t)
        (Kirby.hopfRadius_ne_zero hu 0)
    · unfold meridianFamily
      simp only [one_ne_zero, if_false]
      refine Knot.torusPoint.deriv_ne_zero (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t)
        (Or.inr ?_)
      rw [Kirby.hopfRadiusSnd_one, mul_one]
      exact (Kirby.sin_hopfAngle_pos hu).ne'
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [Knot.Tube.meridianPair_zero, coe_greatCircle]
      unfold meridianFamily
      rw [Kirby.hopfRadiusFst_zero, Kirby.hopfRadiusSnd_zero, Knot.euclidean_four_ext_iff]
      simp
    · rw [Knot.Tube.meridianPair_one]
      have hmer : (((tube k) 0 (0, Complex.exp (t * Complex.I)) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
            tubeFun k (0, Complex.exp (t * Complex.I)) := rfl
      rw [hmer, tubeFun_zero_exp]
      unfold meridianFamily
      rw [Kirby.hopfRadiusFst_one, Kirby.hopfRadiusSnd_one, Knot.euclidean_four_ext_iff]
      have hang : Kirby.hopfAngle 0 = π / 4 := by
        unfold Kirby.hopfAngle
        ring
      have h2 : (√2)⁻¹ = √2 / 2 := by
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity : (√2 : ℝ) ≠ 0)]
        exact Real.mul_self_sqrt (by norm_num)
      simp [hang, cos_pi_div_four, sin_pi_div_four, h2]
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [Kirby.coe_complexHopf_zero]
      unfold meridianFamily
      rw [Kirby.hopfRadiusFst_zero, Kirby.hopfRadiusSnd_zero, Knot.euclidean_four_ext_iff]
      simp
    · rw [Kirby.coe_complexHopf_one]
      unfold meridianFamily
      have hang : Kirby.hopfAngle 1 = π / 2 := by
        unfold Kirby.hopfAngle
        ring
      rw [Kirby.hopfRadiusFst_one, Kirby.hopfRadiusSnd_one, hang, cos_pi_div_two, sin_pi_div_two,
        Knot.euclidean_four_ext_iff]
      simp

/-- The great circle and the meridian of its `k` times twisted tube have linking number `1`. -/
theorem sphereLinkingNumber_meridianPair_tube (k : ℤ) :
    ((tube k).meridianPair 0).sphereLinkingNumber 0 1 = 1 := by
  rw [(isotopic_meridianPair_complexHopf k).sphereLinkingNumber_eq 0 1,
    Kirby.sphereLinkingNumber_complexHopf]

/-- The great circle and the meridian of the conjugate of its `k` times twisted tube have linking
number `-1`. -/
theorem sphereLinkingNumber_meridianPair_conj_tube (k : ℤ) :
    ((tube k).conj.meridianPair 0).sphereLinkingNumber 0 1 = -1 := by
  rw [Tube.meridianPair_conj, Link.sphereLinkingNumber_reorient,
    sphereLinkingNumber_meridianPair_tube]
  simp

end SphereTube

/-! ### The meridian and the longitude of the trefoil -/

namespace TrefoilMeridian

/-- The involution `(0 1)(2 3)` of five points. -/
def permX : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The cycle `(1 2 4)` of five points. -/
def permY : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 4

/-- The permutation `(0 1)(2 3)` is an involution. -/
theorem permX_sq : permX ^ 2 = 1 := by decide

/-- The permutation `(1 2 4)` has order three. -/
theorem permY_cube : permY ^ 3 = 1 := by decide

/-- The homomorphism of the group `⟨x, y | x² = y³⟩` to the permutations of five points that
sends `x` to `(0 1)(2 3)` and `y` to `(1 2 4)`; both sides of the relation go to the identity. -/
def toPerm : PresentedGroup {FreeGroup.zpowRelator 2 3} →* Equiv.Perm (Fin 5) :=
  PresentedGroup.toGroup (f := ![permX, permY]) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    decide)

/-- The image of the generator `x`. -/
theorem toPerm_of_zero : toPerm (PresentedGroup.of 0) = permX := by
  simp [toPerm]

/-- The image of the generator `y`. -/
theorem toPerm_of_one : toPerm (PresentedGroup.of 1) = permY := by
  simp [toPerm]

/-- The odd powers of the involution `(0 1)(2 3)`. -/
theorem permX_zpow {i : ℤ} (hi : Odd i) : permX ^ i = permX := by
  obtain ⟨a, rfl⟩ := hi
  rw [zpow_add, zpow_mul, zpow_one]
  have : permX ^ (2 : ℤ) = 1 := by exact_mod_cast permX_sq
  rw [this, one_zpow, one_mul]

/-- The powers of the cycle `(1 2 4)` with exponent prime to three. -/
theorem permY_zpow {j : ℤ} (hj : ¬ (3 : ℤ) ∣ j) : permY ^ j = permY ∨ permY ^ j = permY ^ 2 := by
  have h3 : permY ^ (3 : ℤ) = 1 := by exact_mod_cast permY_cube
  have hd : j = 3 * (j / 3) + j % 3 := (Int.mul_ediv_add_emod j 3).symm
  have hr : j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hr with hr | hr
  · left
    rw [hd, hr, zpow_add, zpow_mul, h3, one_zpow, one_mul, zpow_one]
  · right
    rw [hd, hr, zpow_add, zpow_mul, h3, one_zpow, one_mul]
    rfl

/-- In a group isomorphic to `⟨x, y | x² = y³⟩`, let `L` go to the central element `x²` and `M`
to `x ^ i * y ^ j` with `i` odd and `j` prime to `3`.  Then `M` does not commute with the
conjugate of `L * M ^ (-6)` by the element that goes to `x`: the permutations `(0 1)(2 3)` and
`(1 2 4)` of five points tell the two products apart. -/
theorem not_commute_conj_mul_zpow {G : Type*} [Group G]
    (Θ : G ≃* PresentedGroup {FreeGroup.zpowRelator 2 3}) {L M : G}
    (hL : Θ L = PresentedGroup.of 0 ^ 2) {i j : ℤ} (hi : Odd i) (hj : ¬ (3 : ℤ) ∣ j)
    (hM : Θ M = PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) :
    ¬ Commute M (Θ.symm (PresentedGroup.of 0) * (L * M ^ (-6 : ℤ)) *
      (Θ.symm (PresentedGroup.of 0))⁻¹) := by
  intro hc
  have hρ := hc.map (toPerm.comp Θ.toMonoidHom)
  have hρL : toPerm (Θ L) = 1 := by
    rw [hL, map_pow, toPerm_of_zero, permX_sq]
  have hρM : toPerm (Θ M) = permX * permY ∨ toPerm (Θ M) = permX * permY ^ 2 := by
    rw [hM, map_mul, map_zpow, map_zpow, toPerm_of_zero, toPerm_of_one, permX_zpow hi]
    rcases permY_zpow hj with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_zpow,
    MulEquiv.apply_symm_apply, toPerm_of_zero, hρL, one_mul] at hρ
  rcases hρM with h | h
  · rw [h, commute_iff_eq] at hρ
    revert hρ
    decide +kernel
  · rw [h, commute_iff_eq] at hρ
    revert hρ
    decide +kernel

/-- The matrix `[0, -1; 1, 0]` of order four. -/
def matX : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by decide +kernel⟩

/-- The matrix `[0, -1; 1, 1]` of order six. -/
def matY : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 1], by decide +kernel⟩

/-- The matrix `[0, -1; 1, 0]` has order four. -/
theorem matX_pow_four : matX ^ 4 = 1 := by decide +kernel

/-- The matrix `[0, -1; 1, 1]` has order six. -/
theorem matY_pow_six : matY ^ 6 = 1 := by decide +kernel

/-- The square of the matrix `[0, -1; 1, 0]` is an involution: it is `-1`. -/
theorem matX_sq_sq : (matX ^ 2) ^ 2 = 1 := by decide +kernel

/-- The homomorphism of the group `⟨x, y | x² = y³⟩` to `SL(2, ℤ)` that sends `x` to
`[0, -1; 1, 0]` and `y` to `[0, -1; 1, 1]`; both sides of the relation go to `-1`. -/
def toSL : PresentedGroup {FreeGroup.zpowRelator 2 3} →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  PresentedGroup.toGroup (f := ![matX, matY]) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    decide +kernel)

/-- The matrix of the generator `x`. -/
theorem toSL_of_zero : toSL (PresentedGroup.of 0) = matX := by
  simp [toSL]

/-- The matrix of the generator `y`. -/
theorem toSL_of_one : toSL (PresentedGroup.of 1) = matY := by
  simp [toSL]

/-- The upper unipotent matrices `[1, n; 0, 1]`. -/
def upper : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun n := ⟨!![1, n.toAdd; 0, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    show !![1, (1 : Multiplicative ℤ).toAdd; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.one_fin_two]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    show !![1, (a * b).toAdd; 0, 1] = !![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1]
    rw [Matrix.mul_fin_two]
    simp [toAdd_mul, add_comm]

/-- The lower unipotent matrices `[1, 0; n, 1]`. -/
def lower : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun n := ⟨!![1, 0; n.toAdd, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    show !![1, 0; (1 : Multiplicative ℤ).toAdd, 1] = (1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.one_fin_two]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    show !![1, 0; (a * b).toAdd, 1] = !![1, 0; a.toAdd, 1] * !![1, 0; b.toAdd, 1]
    rw [Matrix.mul_fin_two]
    simp [toAdd_mul]

/-- An upper unipotent matrix is the identity only for `n = 0`. -/
theorem upper_eq_one_iff {n : Multiplicative ℤ} : upper n = 1 ↔ n = 1 := by
  constructor
  · intro h
    have h1 : Multiplicative.toAdd n = 0 :=
      congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
        (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
    exact toAdd_eq_zero.1 h1
  · rintro rfl
    exact map_one _

/-- A lower unipotent matrix is the identity only for `n = 0`. -/
theorem lower_eq_one_iff {n : Multiplicative ℤ} : lower n = 1 ↔ n = 1 := by
  constructor
  · intro h
    have h1 : Multiplicative.toAdd n = 0 :=
      congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h
    exact toAdd_eq_zero.1 h1
  · rintro rfl
    exact map_one _

/-- The odd powers of the matrix `[0, -1; 1, 0]`. -/
theorem matX_zpow {i : ℤ} (hi : Odd i) : matX ^ i = matX ∨ matX ^ i = matX ^ 3 := by
  have h4 : matX ^ (4 : ℤ) = 1 := by exact_mod_cast matX_pow_four
  have hd : i = 4 * (i / 4) + i % 4 := (Int.mul_ediv_add_emod i 4).symm
  have hr : i % 4 = 1 ∨ i % 4 = 3 := by
    obtain ⟨a, rfl⟩ := hi
    omega
  rcases hr with hr | hr
  · left
    rw [hd, hr, zpow_add, zpow_mul, h4, one_zpow, one_mul, zpow_one]
  · right
    rw [hd, hr, zpow_add, zpow_mul, h4, one_zpow, one_mul]
    rfl

/-- The powers of the matrix `[0, -1; 1, 1]` with exponent prime to three. -/
theorem matY_zpow {j : ℤ} (hj : ¬ (3 : ℤ) ∣ j) :
    matY ^ j = matY ∨ matY ^ j = matY ^ 2 ∨ matY ^ j = matY ^ 4 ∨ matY ^ j = matY ^ 5 := by
  have h6 : matY ^ (6 : ℤ) = 1 := by exact_mod_cast matY_pow_six
  have hd : j = 6 * (j / 6) + j % 6 := (Int.mul_ediv_add_emod j 6).symm
  have hr : j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  rcases hr with hr | hr | hr | hr
  · left
    rw [hd, hr, zpow_add, zpow_mul, h6, one_zpow, one_mul, zpow_one]
  · right; left
    rw [hd, hr, zpow_add, zpow_mul, h6, one_zpow, one_mul]
    rfl
  · right; right; left
    rw [hd, hr, zpow_add, zpow_mul, h6, one_zpow, one_mul]
    rfl
  · right; right; right
    rw [hd, hr, zpow_add, zpow_mul, h6, one_zpow, one_mul]
    rfl

/-- The square of the matrix of `x ^ i * y ^ j`, for `i` odd and `j` prime to `3`, is a unipotent
matrix with off-diagonal entry `2`: the element is parabolic. -/
theorem sq_matX_zpow_mul_matY_zpow {i j : ℤ} (hi : Odd i) (hj : ¬ (3 : ℤ) ∣ j) :
    (matX ^ i * matY ^ j) ^ 2 = upper (Multiplicative.ofAdd 2) ∨
      (matX ^ i * matY ^ j) ^ 2 = lower (Multiplicative.ofAdd 2) := by
  rcases matX_zpow hi with h | h <;> rcases matY_zpow hj with h' | h' | h' | h' <;>
    rw [h, h'] <;> decide +kernel

/-- In a group isomorphic to `⟨x, y | x² = y³⟩`, let `L` go to the central element `x²` and `M`
to `x ^ i * y ^ j` with `i` odd and `j` prime to `3`.  If `L ^ q * M ^ s = 1` then `s = 0`: in
`SL(2, ℤ)` the square of the image of `L` is trivial and the square of the image of `M` is a
unipotent matrix other than the identity. -/
theorem eq_zero_of_zpow_mul_zpow_eq_one {G : Type*} [Group G]
    (Θ : G ≃* PresentedGroup {FreeGroup.zpowRelator 2 3}) {L M : G}
    (hL : Θ L = PresentedGroup.of 0 ^ 2) {i j : ℤ} (hi : Odd i) (hj : ¬ (3 : ℤ) ∣ j)
    (hM : Θ M = PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) {q s : ℤ}
    (h : L ^ q * M ^ s = 1) : s = 0 := by
  have hρ := congrArg (toSL.comp Θ.toMonoidHom) h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_zpow, map_one, hL, hM,
    map_pow, toSL_of_zero, toSL_of_one] at hρ
  have h1 : (matX ^ i * matY ^ j) ^ s = ((matX ^ 2) ^ q)⁻¹ := eq_inv_of_mul_eq_one_right hρ
  have h2 : ((matX ^ i * matY ^ j) ^ 2) ^ s = 1 := by
    rw [← zpow_natCast ((matX ^ i * matY ^ j)) 2, ← zpow_mul, mul_comm, zpow_mul, h1, inv_zpow,
      ← zpow_mul, mul_comm, zpow_mul]
    have : (matX ^ 2) ^ ((2 : ℕ) : ℤ) = 1 := by exact_mod_cast matX_sq_sq
    rw [this, one_zpow, inv_one]
  have key : ∀ f : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (∀ n, f n = 1 ↔ n = 1) → (f (Multiplicative.ofAdd 2)) ^ s = 1 → s = 0 := by
    intro f hf hs
    rw [← map_zpow, hf, ← ofAdd_zsmul, ofAdd_eq_one] at hs
    simpa using hs
  rcases sq_matX_zpow_mul_matY_zpow hi hj with h3 | h3
  · rw [h3] at h2
    exact key upper (fun n => upper_eq_one_iff) h2
  · rw [h3] at h2
    exact key lower (fun n => lower_eq_one_iff) h2

/-- In a group with `a² = b³` the elements `x = a b⁻¹` and `y = b² a⁻¹` satisfy the braid
relation `x y x = y x y`: both sides are `a`. -/
theorem braid_of_sq_eq_cube {G : Type*} [Group G] {a b : G} (h : a ^ 2 = b ^ 3) :
    a * b⁻¹ * (b ^ 2 * a⁻¹) * (a * b⁻¹) = b ^ 2 * a⁻¹ * (a * b⁻¹) * (b ^ 2 * a⁻¹) := by
  have h1 : a * b⁻¹ * (b ^ 2 * a⁻¹) * (a * b⁻¹) = a := by group
  have h2 : b ^ 2 * a⁻¹ * (a * b⁻¹) * (b ^ 2 * a⁻¹) = b ^ 3 * a⁻¹ := by group
  rw [h1, h2, ← h]
  group

/-- In a group with the braid relation `x y x = y x y`, the word `y x y⁻¹ x y` is
`(x y x)² x⁻³`. -/
theorem word_eq_of_braid {G : Type*} [Group G] {x y : G} (h : x * y * x = y * x * y) :
    y * x * y⁻¹ * x * y = (x * y * x) ^ 2 * x ^ (-3 : ℤ) := by
  have e1 : y⁻¹ * x * y = x * y * x⁻¹ := by
    have : y⁻¹ * x * y = y⁻¹ * (x * y * x) * x⁻¹ := by group
    rw [this, h]
    group
  calc y * x * y⁻¹ * x * y = y * x * (y⁻¹ * x * y) := by group
    _ = y * x * (x * y * x⁻¹) := by rw [e1]
    _ = y * x * (x * y * x) * x ^ (-2 : ℤ) := by group
    _ = y * x * (y * x * y) * x ^ (-2 : ℤ) := by rw [h]
    _ = (y * x * y) * (x * y * x) * x ^ (-3 : ℤ) := by group
    _ = (x * y * x) * (x * y * x) * x ^ (-3 : ℤ) := by rw [← h]
    _ = (x * y * x) ^ 2 * x ^ (-3 : ℤ) := by rw [pow_two]

/-- In a group with `a² = b³`, with `x = a b⁻¹` and `y = b² a⁻¹`: the element `a² x⁻⁶` is the
word `x⁻³ y x y⁻¹ x y`. -/
theorem sq_mul_zpow_eq_word {G : Type*} [Group G] {a b : G} (h : a ^ 2 = b ^ 3) :
    a ^ 2 * (a * b⁻¹) ^ (-6 : ℤ) =
      (a * b⁻¹) ^ (-3 : ℤ) * (b ^ 2 * a⁻¹) * (a * b⁻¹) * (b ^ 2 * a⁻¹)⁻¹ * (a * b⁻¹) *
        (b ^ 2 * a⁻¹) := by
  have hb : Commute (a ^ 2) b := by
    rw [h]
    exact (Commute.refl b).pow_left 3
  have hc : Commute (a ^ 2) (a * b⁻¹) := ((Commute.refl a).pow_left 2).mul_right hb.inv_right
  have h1 : a * b⁻¹ * (b ^ 2 * a⁻¹) * (a * b⁻¹) = a := by group
  have hw := word_eq_of_braid (braid_of_sq_eq_cube h)
  rw [h1] at hw
  have hR : (a * b⁻¹) ^ (-3 : ℤ) * (b ^ 2 * a⁻¹) * (a * b⁻¹) * (b ^ 2 * a⁻¹)⁻¹ * (a * b⁻¹) *
      (b ^ 2 * a⁻¹) = (a * b⁻¹) ^ (-3 : ℤ) *
        (b ^ 2 * a⁻¹ * (a * b⁻¹) * (b ^ 2 * a⁻¹)⁻¹ * (a * b⁻¹) * (b ^ 2 * a⁻¹)) := by
    simp only [mul_assoc]
  rw [hR, hw, ← mul_assoc, ← (hc.zpow_right (-3)).eq, mul_assoc, ← zpow_add]
  norm_num

/-- In a group with `a² = b³`, the element `a ^ i * b ^ j` with `3 i + 2 j = 1` is `a b⁻¹`. -/
theorem zpow_mul_zpow_eq_mul_inv {G : Type*} [Group G] {a b : G} (h : a ^ 2 = b ^ 3) {i j : ℤ}
    (hij : 3 * i + 2 * j = 1) : a ^ i * b ^ j = a * b⁻¹ := by
  obtain ⟨t, rfl, rfl⟩ : ∃ t : ℤ, i = 1 + 2 * t ∧ j = -1 + 3 * -t :=
    ⟨(i - 1) / 2, by omega, by omega⟩
  have h' : a ^ (2 : ℤ) = b ^ (3 : ℤ) := by exact_mod_cast h
  have hcomm : Commute ((b ^ (3 : ℤ)) ^ t) b⁻¹ :=
    (((Commute.refl b).zpow_left 3).zpow_left t).inv_right
  rw [zpow_add, zpow_add, zpow_mul, zpow_mul, h', zpow_one, zpow_neg_one, mul_assoc,
    ← mul_assoc ((b ^ (3 : ℤ)) ^ t), hcomm.eq, mul_assoc b⁻¹, ← zpow_add, add_neg_cancel,
    zpow_zero, mul_one]

/-- **The presentation `⟨x, y | x y x = y x y⟩` of a group isomorphic to `⟨a, b | a² = b³⟩`.**
Let `Θ` be an isomorphism of a group `G` onto `⟨a, b | a² = b³⟩` that sends `L` to `a²` and `M`
to `a ^ i * b ^ j`, and let a homomorphism of `G` to the integers send `L` to `6` and `M` to `1`.
Then `G` has two elements `x`, `y` with `x y x = y x y` that present it: two elements `X`, `Y`
of a group with `X Y X = Y X Y` are the images of `x`, `y` under exactly one homomorphism.
Moreover `M = x` and `L M⁻⁶ = x⁻³ y x y⁻¹ x y`.  Here `x = a b⁻¹` and `y = b² a⁻¹`, with
`a = x y x` and `b = y x`. -/
theorem exists_braid_generators {G : Type} [Group G]
    (Θ : G ≃* PresentedGroup {FreeGroup.zpowRelator 2 3}) (W : G →* Multiplicative ℤ) {L M : G}
    (hL : Θ L = PresentedGroup.of 0 ^ 2) {i j : ℤ}
    (hM : Θ M = PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j)
    (hWL : W L = Multiplicative.ofAdd 6) (hWM : W M = Multiplicative.ofAdd 1) :
    ∃ x y : G, x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : G →* H, f x = X ∧ f y = Y) ∧
      M = x ∧ L * M ^ (-6 : ℤ) = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
  set a : G := Θ.symm (PresentedGroup.of 0) with ha
  set b : G := Θ.symm (PresentedGroup.of 1) with hb
  have hab : a ^ 2 = b ^ 3 := by
    have h := PresentedGroup.of_zero_zpow_eq_of_one_zpow 2 3
    rw [ha, hb, ← map_pow, ← map_pow]
    exact congrArg Θ.symm (by exact_mod_cast h)
  have hLa : L = a ^ 2 := by
    rw [ha, ← map_pow, ← hL, Θ.symm_apply_apply]
  have hMa : M = a ^ i * b ^ j := by
    rw [ha, hb, ← map_zpow, ← map_zpow, ← map_mul, ← hM, Θ.symm_apply_apply]
  -- the winding numbers of `a` and `b` are `3` and `2`
  have hij : 3 * i + 2 * j = 1 := by
    have h1 := congrArg (fun g => Multiplicative.toAdd (W g)) hab
    have h2 := congrArg (fun g => Multiplicative.toAdd (W g)) hLa
    have h3 := congrArg (fun g => Multiplicative.toAdd (W g)) hMa
    simp only [map_pow, map_mul, map_zpow, toAdd_pow, toAdd_mul, toAdd_zpow, hWL, hWM,
      toAdd_ofAdd, smul_eq_mul, nsmul_eq_mul] at h1 h2 h3
    push_cast at h1 h2
    have hu : Multiplicative.toAdd (W a) = 3 := by omega
    have hv : Multiplicative.toAdd (W b) = 2 := by omega
    rw [hu, hv] at h3
    omega
  have hMx : M = a * b⁻¹ := by rw [hMa, zpow_mul_zpow_eq_mul_inv hab hij]
  have hbraid := braid_of_sq_eq_cube hab
  have hax : a * b⁻¹ * (b ^ 2 * a⁻¹) * (a * b⁻¹) = a := by group
  have hbx : b ^ 2 * a⁻¹ * (a * b⁻¹) = b := by group
  have hgen : Subgroup.closure {a * b⁻¹, b ^ 2 * a⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hx' : a * b⁻¹ ∈ Subgroup.closure ({a * b⁻¹, b ^ 2 * a⁻¹} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hy' : b ^ 2 * a⁻¹ ∈ Subgroup.closure ({a * b⁻¹, b ^ 2 * a⁻¹} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have ha' : a ∈ Subgroup.closure ({a * b⁻¹, b ^ 2 * a⁻¹} : Set G) := by
      have := mul_mem (mul_mem hx' hy') hx'
      rwa [hax] at this
    have hb' : b ∈ Subgroup.closure ({a * b⁻¹, b ^ 2 * a⁻¹} : Set G) := by
      have := mul_mem hy' hx'
      rwa [hbx] at this
    have key := PresentedGroup.generated_by {FreeGroup.zpowRelator 2 3}
      ((Subgroup.closure ({a * b⁻¹, b ^ 2 * a⁻¹} : Set G)).comap Θ.symm.toMonoidHom)
      (fun k => by
        fin_cases k
        · exact ha'
        · exact hb') (Θ g)
    simpa using key
  refine ⟨a * b⁻¹, b ^ 2 * a⁻¹, hbraid, ?_, hMx, ?_⟩
  · intro H _ X Y hXY
    have hrel : (X * Y * X) ^ 2 = (Y * X) ^ 3 := by
      have e1 : (Y * X) ^ 3 = Y * X * Y * (X * Y * X) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [e1, ← hXY, pow_two]
    let φ : PresentedGroup {FreeGroup.zpowRelator 2 3} →* H :=
      PresentedGroup.toGroup (f := ![X * Y * X, Y * X]) (by
        intro r hr
        rw [Set.mem_singleton_iff] at hr
        subst hr
        rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of, mul_inv_eq_one]
        exact_mod_cast hrel)
    have hφ0 : φ (PresentedGroup.of 0) = X * Y * X := by simp [φ]
    have hφ1 : φ (PresentedGroup.of 1) = Y * X := by simp [φ]
    have hfa : (φ.comp Θ.toMonoidHom) a = X * Y * X := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ha, Θ.apply_symm_apply, hφ0]
    have hfb : (φ.comp Θ.toMonoidHom) b = Y * X := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hb, Θ.apply_symm_apply, hφ1]
    have hfx : (φ.comp Θ.toMonoidHom) (a * b⁻¹) = X := by
      rw [map_mul, map_inv, hfa, hfb]
      group
    have hfy : (φ.comp Θ.toMonoidHom) (b ^ 2 * a⁻¹) = Y := by
      rw [map_mul, map_inv, map_pow, hfa, hfb, pow_two]
      group
    refine ⟨φ.comp Θ.toMonoidHom, ⟨hfx, hfy⟩, ?_⟩
    rintro f' ⟨hf'x, hf'y⟩
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro z (rfl | rfl)
    · rw [hf'x, hfx]
    · rw [hf'y, hfy]
  · rw [hLa, hMx]
    exact sq_mul_zpow_eq_word hab

/-- A presentation `⟨x, y | x y x = y x y⟩` of a group in which two elements are `x` and
`x⁻³ y x y⁻¹ x y` is carried along an isomorphism of groups. -/
theorem exists_braid_generators_map {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {μ ℓ : G}
    {μ' ℓ' : G'} (hμ' : e μ = μ') (hℓ' : e ℓ = ℓ')
    (h : ∃ x y : G, x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : G →* H, f x = X ∧ f y = Y) ∧
      μ = x ∧ ℓ = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y) :
    ∃ x y : G', x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : G' →* H, f x = X ∧ f y = Y) ∧
      μ' = x ∧ ℓ' = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
  obtain ⟨x, y, hxy, hu, hμ, hℓ⟩ := h
  refine ⟨e x, e y, by rw [← map_mul, ← map_mul, hxy, map_mul, map_mul], ?_, by rw [← hμ', hμ], by
    rw [← hℓ', hℓ]
    simp only [map_mul, map_zpow, map_inv]⟩
  intro H _ X Y hXY
  obtain ⟨f, ⟨hfx, hfy⟩, hf⟩ := hu H X Y hXY
  refine ⟨f.comp e.symm.toMonoidHom, ⟨by simp [hfx], by simp [hfy]⟩, ?_⟩
  rintro f' ⟨h1, h2⟩
  have h3 := hf (f'.comp e.toMonoidHom) ⟨h1, h2⟩
  ext g
  rw [← h3]
  simp

end TrefoilMeridian

namespace TorusKnotTube

/-- **On the trefoil the longitude must move with the meridian.**  In the fundamental group of
the complement of the trefoil `T(2, 3)` in the 3-sphere, let `μ` be the class of the meridian
`s ↦ T (0, e^{2πis})` and `ℓ` the class of the parallel `s ↦ T (2πs, 1)` of the tube `T` that
twists `-6` times relative to the Clifford torus, the zero-framed one.  The classes `μ` and `ℓ`
commute, but `μ` does not commute with some conjugate `g ℓ g⁻¹` of `ℓ`: the longitude is not
central, and the group is not abelian. -/
theorem exists_not_commute_conj_parallel_two_three (h : Int.gcd 2 3 = 1)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (m γ : Path x x)
    (hm : ∀ s : unitInterval, (((m s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 (-6) (0, Complex.exp (2 * π * s * Complex.I)))
    (hγ : ∀ s : unitInterval, (((γ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 (-6) (2 * π * s, 1)) :
    ∃ g : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x,
      ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m))
        (g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) * g⁻¹) := by
  have hx : torusPlane 2 3 h (0, 0) = x := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hγ 0
    rw [γ.source] at h1
    rw [h1, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  have hγ' : γ = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 (-6) := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ s, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 (-6)]
    congr 2
    · simp
    · simp only [zero_add, mul_one]
      congr 1
      push_cast
      ring
  have hm' : m = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1 := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hm s, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  obtain ⟨Θ, hΘL, i, j, hi, hj, hΘM⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h
    (FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0)
    (FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1)
    (fun s => by
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
    (fun s => by
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
  refine ⟨Θ.symm (PresentedGroup.of 0), ?_⟩
  rw [hγ', hm', FundamentalGroup.gridLoop_eq_zpow_mul_zpow _ _ _ _ 1 (-6), zpow_one]
  exact TrefoilMeridian.not_commute_conj_mul_zpow Θ hΘL hi hj hΘM

/-- **The boundary torus of a tube of the trefoil is incompressible.**  For the tube `T` of the
trefoil `T(2, 3)` in the 3-sphere that twists `k` times relative to the Clifford torus, the loop
`s ↦ T (2π q s, e^{2π i p s})` on the boundary torus, which winds `p` times around the meridian
and `q` times along the parallel, is null-homotopic in the complement of the knot only for
`p = q = 0`: the classes of the meridian and of the parallel generate a free abelian group of
rank two.  The winding number gives `p + (k + 6) q = 0`, and the matrices of `SL(2, ℤ)` give
`p + k q = 0`. -/
theorem fromPath_torusLoop_eq_one_iff_two_three (h : Int.gcd 2 3 = 1) (k p q : ℤ)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (c : Path x x)
    (hc : ∀ s : unitInterval, (((c s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 k (q * (2 * π * s), Complex.exp (p * (2 * π * s) * Complex.I))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) = 1 ↔ p = 0 ∧ q = 0 := by
  have hx : torusPlane 2 3 h (0, 0) = x := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hc 0
    rw [c.source] at h1
    rw [h1, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 k]
    simp
  have hc' : c = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx q (p + k * q) := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hc s, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 k]
    congr 2
    · simp only [zero_add]
      ring
    · rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  constructor
  · intro h1
    rw [hc', FundamentalGroup.gridLoop_eq_zpow_mul_zpow] at h1
    obtain ⟨Θ, hΘL, i, j, hi, hj, hΘM⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h
      (FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
        (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0)
      (FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
        (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1)
      (fun s => by
        rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
        simp)
      (fun s => by
        rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
        simp)
    have h2 : p + k * q = 0 := TrefoilMeridian.eq_zero_of_zpow_mul_zpow_eq_one Θ hΘL hi hj hΘM h1
    have h3 := congrArg (windingHom 2 3 h x) h1
    rw [map_mul, map_zpow, map_zpow, map_one,
      windingHom_parallel_zero 2 3 h _ (fun s => by
        rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
        simp),
      windingHom_meridian 2 3 h 0 _ (fun s => by
        rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
        simp), h2, zpow_zero, mul_one, ← ofAdd_zsmul, ofAdd_eq_one] at h3
    have h4 : q = 0 := by
      simpa using h3
    subst h4
    exact ⟨by simpa using h2, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [hc']
    simp only [mul_zero, add_zero]
    exact FundamentalGroup.gridLoop_zero _ _ _ _

/-- **The group of the trefoil, its meridian and its longitude.**  In the fundamental group of
the complement of the trefoil `T(2, 3)` in the 3-sphere, let `μ` be the class of the meridian
`s ↦ T (0, e^{2πis})` and `ℓ` the class of the parallel `s ↦ T (2πs, 1)` of the tube `T` that
twists `-6` times relative to the Clifford torus, the zero-framed one.  The group has the
presentation `⟨x, y | x y x = y x y⟩` in which `μ = x` and `ℓ = x⁻³ y x y⁻¹ x y`: there are
elements `x`, `y` with `x y x = y x y` such that two elements `X`, `Y` of a group with
`X Y X = Y X Y` are the images of `x`, `y` under exactly one homomorphism, and `μ`, `ℓ` are
these words. -/
theorem exists_braid_generators_two_three (h : Int.gcd 2 3 = 1)
    {x₀ : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (m γ : Path x₀ x₀)
    (hm : ∀ s : unitInterval, (((m s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 (-6) (0, Complex.exp (2 * π * s * Complex.I)))
    (hγ : ∀ s : unitInterval, (((γ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 (-6) (2 * π * s, 1)) :
    ∃ x y : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x₀,
      x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x₀ →* H, f x = X ∧ f y = Y) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) = x ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
  have hx : torusPlane 2 3 h (0, 0) = x₀ := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hγ 0
    rw [γ.source] at h1
    rw [h1, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  have hγ' : γ = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 (-6) := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ s, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 (-6)]
    congr 2
    · simp
    · simp only [zero_add, mul_one]
      congr 1
      push_cast
      ring
  have hm' : m = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1 := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hm s, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  have hL : ∀ s : unitInterval, (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0 s :
        ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (2 * π * s, 1) := fun s => by
    rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
    simp
  have hM : ∀ s : unitInterval, (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1 s :
        ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, Complex.exp (2 * π * s * Complex.I)) := fun s => by
    rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
    simp
  obtain ⟨Θ, hΘL, i, j, -, -, hΘM⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h _ _ hL hM
  obtain ⟨x, y, hxy, huniv, hMx, hLx⟩ := TrefoilMeridian.exists_braid_generators Θ
    (windingHom 2 3 h x₀) hΘL hΘM (windingHom_parallel_zero 2 3 h _ hL)
    (windingHom_meridian 2 3 h 0 _ hM)
  refine ⟨x, y, hxy, huniv, ?_, ?_⟩
  · rw [hm', hMx]
  · rw [hγ', FundamentalGroup.gridLoop_eq_zpow_mul_zpow _ _ _ _ 1 (-6), zpow_one, hLx]

end TorusKnotTube

end Knot
