/-
The linking number of the complex Hopf link of the 3-sphere.
-/
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TorusPoint

/-!
# The linking number of the complex Hopf link

The two circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the complex Hopf link have linking
number `+1` for the orientation of the 3-sphere used by `Knot.Link.sphereLinkingNumber`.  The
second circle is moved, through the curves `t ↦ (cos s · e^{it}, sin s · e^{it})` with
`π/4 ≤ s ≤ π/2`, none of which meets the first circle, to the curve `t ↦ (e^{it}, e^{it}) / √2`;
this is the parallel of the first circle with respect to the once twisted tube, whose linking
number with the first circle is `1`.

## Main results

* `Kirby.isotopic_corePair_complexHopf`: the great circle with its once twisted parallel is
  isotopic to the complex Hopf link.
* `Kirby.sphereLinkingNumber_complexHopf`: the linking number of the complex Hopf link is `1`.
* `Kirby.sphereLinkingNumber_reorient_complexHopf`: the linking number of the complex Hopf link
  with some components reversed is `1` or `-1`.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Real

noncomputable section

namespace Kirby

/-- The angle of the curve at the time `u` of the isotopy: it goes from `π/4` to `π/2`. -/
def hopfAngle (u : ℝ) : ℝ := π / 4 + π / 4 * u

/-- The radius in the first complex line of the component `i` at the time `u` of the isotopy. -/
def hopfRadiusFst (u : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else cos (hopfAngle u)

/-- The radius in the second complex line of the component `i` at the time `u` of the
isotopy. -/
def hopfRadiusSnd (u : ℝ) (i : Fin 2) : ℝ := if i = 0 then 0 else sin (hopfAngle u)

/-- The curves of the isotopy: the component `0` is the great circle `t ↦ (e^{it}, 0)` and the
component `1` is the curve `t ↦ (cos s · e^{it}, sin s · e^{it})` with `s = hopfAngle u`. -/
def hopfFamily (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint (hopfRadiusFst u i) (hopfRadiusSnd u i) t t

/-- The great circle lies in the first complex line: its first radius is `1`. -/
theorem hopfRadiusFst_zero (u : ℝ) : hopfRadiusFst u 0 = 1 := if_pos rfl

/-- The first radius of the moving curve. -/
theorem hopfRadiusFst_one (u : ℝ) : hopfRadiusFst u 1 = cos (hopfAngle u) := if_neg (by decide)

/-- The great circle lies in the first complex line: its second radius is `0`. -/
theorem hopfRadiusSnd_zero (u : ℝ) : hopfRadiusSnd u 0 = 0 := if_pos rfl

/-- The second radius of the moving curve. -/
theorem hopfRadiusSnd_one (u : ℝ) : hopfRadiusSnd u 1 = sin (hopfAngle u) := if_neg (by decide)

/-- The squares of the two radii add up to one. -/
theorem hopfRadius_sq (u : ℝ) (i : Fin 2) : hopfRadiusFst u i ^ 2 + hopfRadiusSnd u i ^ 2 = 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hopfRadiusFst_zero, hopfRadiusSnd_zero]
    norm_num
  · rw [hopfRadiusFst_one, hopfRadiusSnd_one]
    exact cos_sq_add_sin_sq _

/-- During the isotopy the moving curve stays away from the first complex line. -/
theorem sin_hopfAngle_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < sin (hopfAngle u) := by
  have hpi := pi_pos
  apply sin_pos_of_pos_of_lt_pi
  · unfold hopfAngle
    nlinarith [hu.1]
  · unfold hopfAngle
    nlinarith [hu.2]

/-- One of the two radii of each component does not vanish during the isotopy. -/
theorem hopfRadius_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    hopfRadiusFst u i * 1 ≠ 0 ∨ hopfRadiusSnd u i * 1 ≠ 0 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · left
    rw [hopfRadiusFst_zero]
    norm_num
  · right
    rw [hopfRadiusSnd_one, mul_one]
    exact (sin_hopfAngle_pos hu).ne'

/-- The curves of the isotopy depend smoothly on the time and on the parameter. -/
theorem contDiff_hopfFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => hopfFamily p.1 i p.2 := by
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ => hopfAngle p.1 := by
    unfold hopfAngle
    exact contDiff_const.add (contDiff_const.mul contDiff_fst)
  unfold hopfFamily
  refine Knot.torusPoint.contDiff ?_ ?_ contDiff_snd contDiff_snd
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [hopfRadiusFst_zero]
      exact contDiff_const
    · simp only [hopfRadiusFst_one]
      exact contDiff_cos.comp hang
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [hopfRadiusSnd_zero]
      exact contDiff_const
    · simp only [hopfRadiusSnd_one]
      exact contDiff_sin.comp hang

/-- The curves of the isotopy are injective modulo the period and the two components are
disjoint. -/
theorem hopfFamily_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) (s t : ℝ)
    (h : hopfFamily u i s = hopfFamily u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hsin := sin_hopfAngle_pos hu
  have hcross : ∀ s t : ℝ, hopfFamily u 0 s ≠ hopfFamily u 1 t := by
    intro s t h
    unfold hopfFamily at h
    rw [hopfRadiusFst_zero, hopfRadiusSnd_zero, hopfRadiusFst_one, hopfRadiusSnd_one] at h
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
    unfold hopfFamily at h
    rw [hopfRadiusFst_zero, hopfRadiusSnd_zero] at h
    rcases (Knot.torusPoint.eq_iff.1 h).1 with h0 | h0
    · exact absurd h0 one_ne_zero
    · exact ⟨rfl, h0⟩
  · intro h
    exact absurd h (hcross s t)
  · intro h
    exact absurd h.symm (hcross t s)
  · intro h
    unfold hopfFamily at h
    rw [hopfRadiusFst_one, hopfRadiusSnd_one] at h
    rcases (Knot.torusPoint.eq_iff.1 h).2 with h0 | h0
    · exact absurd h0 hsin.ne'
    · exact ⟨rfl, h0⟩

/-- The great circle together with the parallel of its once twisted tube is isotopic to the
complex Hopf link: the parallel `t ↦ (e^{it}, e^{it}) / √2` moves to the circle `t ↦ (0, e^{it})`
through the curves `t ↦ (cos s · e^{it}, sin s · e^{it})`, in the complement of the great
circle. -/
theorem isotopic_corePair_complexHopf : ((tube 1).corePair 0).IsotopicB complexHopf := by
  refine Knot.Link.isotopic_of_sphereCurveFamily _ _ hopfFamily contDiff_hopfFamily
    (fun u _ i t => Knot.torusPoint.mem_sphere t t (hopfRadius_sq u i)) (fun u _ i t => ?_)
    (fun u hu i t => Knot.torusPoint.deriv_ne_zero (hasDerivAt_id t) (hasDerivAt_id t)
      (hopfRadius_ne_zero hu i))
    (fun u hu => hopfFamily_injective hu) ?_ ?_
  · have h := Knot.torusPoint.add_int_mul_two_pi (hopfRadiusFst u i) (hopfRadiusSnd u i) t t 1 1
    simp only [Int.cast_one, one_mul] at h
    exact h
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [Knot.Tube.corePair_zero, coe_greatCircle]
      unfold hopfFamily
      rw [hopfRadiusFst_zero, hopfRadiusSnd_zero, Knot.euclidean_four_ext_iff]
      simp
    · rw [Knot.Tube.corePair_one]
      have hpar : (((tube 1).parallel 0 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = tubeFun 1 (t, 1) := rfl
      rw [hpar, tubeFun_one]
      unfold hopfFamily
      rw [hopfRadiusFst_one, hopfRadiusSnd_one, Knot.euclidean_four_ext_iff]
      have hang : hopfAngle 0 = π / 4 := by
        unfold hopfAngle
        ring
      have h2 : (√2)⁻¹ = √2 / 2 := by
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity : (√2 : ℝ) ≠ 0)]
        exact Real.mul_self_sqrt (by norm_num)
      simp [hang, cos_pi_div_four, sin_pi_div_four, h2]
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [coe_complexHopf_zero]
      unfold hopfFamily
      rw [hopfRadiusFst_zero, hopfRadiusSnd_zero, Knot.euclidean_four_ext_iff]
      simp
    · rw [coe_complexHopf_one]
      unfold hopfFamily
      have hang : hopfAngle 1 = π / 2 := by
        unfold hopfAngle
        ring
      rw [hopfRadiusFst_one, hopfRadiusSnd_one, hang, cos_pi_div_two, sin_pi_div_two,
        Knot.euclidean_four_ext_iff]
      simp

/-- The two circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the complex Hopf link have linking
number `1`. -/
theorem sphereLinkingNumber_complexHopf : complexHopf.sphereLinkingNumber 0 1 = 1 := by
  rw [← isotopic_corePair_complexHopf.sphereLinkingNumber_eq 0 1,
    sphereLinkingNumber_corePair_tube]

/-- The linking number of the complex Hopf link, with the second circle first. -/
theorem sphereLinkingNumber_complexHopf' : complexHopf.sphereLinkingNumber 1 0 = 1 := by
  rw [Knot.Link.sphereLinkingNumber_symm, sphereLinkingNumber_complexHopf]

/-- The linking number of the complex Hopf link with its orientations kept. -/
theorem sphereLinkingNumber_reorient_false_complexHopf :
    (complexHopf.reorient fun _ => false).sphereLinkingNumber 1 0 = 1 := by
  rw [Knot.Link.sphereLinkingNumber_reorient, sphereLinkingNumber_complexHopf']
  simp

/-- Any two different components of the complex Hopf link have linking number `1`. -/
theorem sphereLinkingNumber_complexHopf_of_ne (i j : Fin 2) (hij : i ≠ j) :
    complexHopf.sphereLinkingNumber i j = 1 := by
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    exact absurd rfl h
  · intro _
    exact sphereLinkingNumber_complexHopf
  · intro _
    exact sphereLinkingNumber_complexHopf'
  · intro h
    exact absurd rfl h

/-- The linking number of the two circles of the complex Hopf link, with any of the two
reversed, is `1` or `-1`. -/
theorem sphereLinkingNumber_reorient_complexHopf (ε : Fin 2 → Bool) (i j : Fin 2) (hij : i ≠ j) :
    (complexHopf.reorient ε).sphereLinkingNumber i j = 1 ∨
      (complexHopf.reorient ε).sphereLinkingNumber i j = -1 := by
  rw [Knot.Link.sphereLinkingNumber_reorient, sphereLinkingNumber_complexHopf_of_ne i j hij]
  cases ε i <;> cases ε j <;> simp

end Kirby
