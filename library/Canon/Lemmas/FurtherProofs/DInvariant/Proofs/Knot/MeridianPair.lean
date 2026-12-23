import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.HopfLinking
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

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

* `FurtherProofs.DInvariant.Knot.Tube.meridianPair`: the link formed by a component of a link and
  its meridian with respect to a tube.

## Main results

* `FurtherProofs.DInvariant.Knot.SphereTube.isotopic_meridianPair_complexHopf`: the great circle
  with the meridian of a twisted tube is isotopic to the complex Hopf link. -/

open scoped Manifold ContDiff

open Metric Real

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link with two components formed by the `i`-th component of a link and its meridian with
respect to a tube `T`: the component labelled `0` is the `i`-th component `t ↦ T i (t, 0)` of the
link, and the component labelled `1` is the meridian `θ ↦ T i (0, e^{iθ})`, the knot
`T.meridian i`. -/
def meridianPair (T : Tube L) (i : Fin n) : Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j := if j = 0 then L i else T.meridian i 0
  contMDiff' j := by
    split_ifs
    exacts [L.contMDiff i, (T.meridian i).contMDiff 0]
  periodic' j := by
    split_ifs
    exacts [L.periodic i, (T.meridian i).periodic 0]
  mfderiv_ne_zero' j t := by
    by_cases hj : j = 0
    · rw [if_pos hj]
      exact L.mfderiv_ne_zero i t
    · rw [if_neg hj]
      exact (T.meridian i).mfderiv_ne_zero 0 t
  injective' j j' s t h := by
    have hcross : ∀ s t : ℝ, L i s ≠ T.meridian i 0 t := by
      intro s t h
      have h1 : T i (s, 0) = T i (0, Complex.exp (t * Complex.I)) := by
        rw [T.core]
        exact h
      exact Complex.exp_ne_zero _ (T.disc_eq_of_apply_eq h1).symm
    by_cases hj : j = 0 <;> by_cases hj' : j' = 0
    · rw [if_pos hj, if_pos hj'] at h
      exact ⟨hj.trans hj'.symm, (L.injective h).2⟩
    · rw [if_pos hj, if_neg hj'] at h
      exact absurd h (hcross s t)
    · rw [if_neg hj, if_pos hj'] at h
      exact absurd h.symm (hcross t s)
    · rw [if_neg hj, if_neg hj'] at h
      refine ⟨?_, ((T.meridian i).injective h).2⟩
      omega

/-- The component `0` of the meridian pair is the component of the link. -/
@[simp] theorem meridianPair_zero (T : Tube L) (i : Fin n) (t : ℝ) :
    T.meridianPair i 0 t = L i t := rfl

/-- The component `1` of the meridian pair is the meridian. -/
@[simp] theorem meridianPair_one (T : Tube L) (i : Fin n) (t : ℝ) :
    T.meridianPair i 1 t = T i (0, Complex.exp (t * Complex.I)) := rfl

end Tube

namespace SphereTube

open _root_.Knot.SphereTube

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

end SphereTube

end FurtherProofs.DInvariant.Knot
