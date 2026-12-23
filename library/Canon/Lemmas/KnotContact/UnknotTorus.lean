/-
Coordinates on the conormal torus of the round circle and the straight strips over its chords, for
tests and refutations of the words of discs.
-/
import Canon.Knot.Standard
import Canon.KnotContact.DiscWeight
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.KnotContact.Oval
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.StripMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The conormal torus of the round circle

With the vertical normal field the conormal torus of the round circle has the coordinates of
`torusPoint_unknot`, which are unique up to periods.

## Main definitions

* `KnotContact.diameter`: the chord along a diameter of the round circle.
* `KnotContact.straightDisc`: the strip over any chord of a conormal torus.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Topology
open Real Filter
open Complex (I)

/-- The vertical normal field of the round circle. -/
def verticalNormal : ℝ → Space := fun _ => !₂[0, 0, 1]

theorem deriv_unknot_apply (t : ℝ) : deriv (Knot.unknot 0) t = !₂[-sin t, cos t, 0] :=
  (Knot.hasDerivAt_unknotCurve t).deriv

theorem unknot_zero_apply (t : ℝ) : Knot.unknot 0 t = !₂[cos t, sin t, 0] := rfl

theorem torusPoint_unknot (s θ : ℝ) : torusPoint Knot.unknot verticalNormal s θ =
    (!₂[cos s, sin s, 0], !₂[sin θ * cos s, sin θ * sin s, cos θ]) := by
  have hn : ‖(!₂[-sin s, cos s, 0] : Space)‖ = 1 :=
    norm_vec_eq_one (by linarith [sin_sq_add_cos_sq s])
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [torusPoint, unitTangent, verticalNormal, cross, deriv_unknot_apply, hn,
    crossProduct]

/-- Every point of the torus has coordinates. -/
theorem exists_torusPoint_unknot {x : Phase} (hx : x ∈ unitConormal Knot.unknot) :
    ∃ s θ, torusPoint Knot.unknot verticalNormal s θ = x := by
  obtain ⟨s, hs, hn, ho⟩ := hx
  rw [deriv_unknot_apply] at ho
  have h1 : x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at this
    simpa using this
  have h2 : x.2 1 * cos s = x.2 0 * sin s := by
    simp [PiLp.inner_apply, Fin.sum_univ_three] at ho
    linarith
  set r := x.2 0 * cos s + x.2 1 * sin s
  have hr : x.2 2 ^ 2 + r ^ 2 = 1 := by
    have := sin_sq_add_cos_sq s
    simp only [r]
    nlinarith
  let z : ℂ := ⟨x.2 2, r⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, hr]
  have h0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  refine ⟨s, z.arg, ?_⟩
  rw [torusPoint_unknot, Complex.sin_arg, Complex.cos_arg h0, hz]
  refine Prod.ext ?_ ?_
  · simpa [unknot_zero_apply] using hs
  · have hsc := sin_sq_add_cos_sq s
    ext i
    fin_cases i <;> simp [z, r]
    · linear_combination x.2 0 * hsc + sin s * h2
    · linear_combination x.2 1 * hsc - cos s * h2

/-- The coordinates of a point of the torus are unique up to periods. -/
theorem torusPoint_unknot_inj {s θ s' θ' : ℝ}
    (h : torusPoint Knot.unknot verticalNormal s θ = torusPoint Knot.unknot verticalNormal s' θ') :
    ∃ m n : ℤ, s' = s + m * (2 * π) ∧ θ' = θ + n * (2 * π) := by
  rw [torusPoint_unknot, torusPoint_unknot] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hc : cos s = cos s' := by simpa using congrArg (fun v : Space => v 0) h1
  have hs : sin s = sin s' := by simpa using congrArg (fun v : Space => v 1) h1
  have hc' : cos θ = cos θ' := by simpa using congrArg (fun v : Space => v 2) h2
  have a : sin θ * cos s = sin θ' * cos s := by
    simpa [← hc] using congrArg (fun v : Space => v 0) h2
  have b : sin θ * sin s = sin θ' * sin s := by
    simpa [← hs] using congrArg (fun v : Space => v 1) h2
  have hs' : sin θ = sin θ' := by
    linear_combination cos s * a + sin s * b - (sin θ - sin θ') * sin_sq_add_cos_sq s
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc hs : (s : Real.Angle) = s')
  obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc' hs' : (θ : Real.Angle) = θ')
  exact ⟨-k, -l, by push_cast; linarith, by push_cast; linarith⟩

open Classical in
/-- Coordinates of a point, chosen when it is on the torus. -/
def unknotCoordinates (x : Phase) : ℝ × ℝ :=
  if h : x ∈ unitConormal Knot.unknot then
    ((exists_torusPoint_unknot h).choose, (exists_torusPoint_unknot h).choose_spec.choose)
  else 0

theorem torusPoint_unknotCoordinates {x : Phase} (h : x ∈ unitConormal Knot.unknot) :
    torusPoint Knot.unknot verticalNormal (unknotCoordinates x).1 (unknotCoordinates x).2 = x := by
  rw [unknotCoordinates, dif_pos h]
  exact (exists_torusPoint_unknot h).choose_spec.choose_spec

theorem torusPoint_unknot_add (s θ : ℝ) (m n : ℤ) :
    torusPoint Knot.unknot verticalNormal (s + m * (2 * π)) (θ + n * (2 * π)) =
      torusPoint Knot.unknot verticalNormal s θ := by
  simp only [torusPoint_unknot, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-! ### The diameter -/

/-- The chord from `(1, 0, 0)` along the diameter. -/
def diameter (p : Space) : LinkChord Knot.unknot p where
  start := (!₂[1, 0, 0], !₂[-1, 0, 0])
  length := 2
  length_pos := two_pos
  start_mem := Or.inl ⟨0, by simp [unknot_zero_apply], norm_vec_eq_one (by ring),
    by rw [deriv_unknot_apply, inner_vec]; simp⟩
  finish_mem := Or.inl ⟨π,
    by ext i; fin_cases i <;> simp [reebFlow, unknot_zero_apply]; norm_num,
    norm_vec_eq_one (by ring), by rw [reebFlow, deriv_unknot_apply, inner_vec]; simp⟩

theorem diameter_start (p : Space) :
    (diameter p).start = torusPoint Knot.unknot verticalNormal 0 (-(π / 2)) := by
  rw [torusPoint_unknot]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [diameter]

theorem diameter_finish (p : Space) :
    (diameter p).finish = torusPoint Knot.unknot verticalNormal π (π / 2) := by
  rw [torusPoint_unknot]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [LinkChord.finish, reebFlow, diameter]
  norm_num

theorem diameter_isPure (p : Space) : (diameter p).IsPure := by
  constructor
  · exact ⟨0, by simp [diameter, unknot_zero_apply], norm_vec_eq_one (by ring),
      by simp [diameter, deriv_unknot_apply, inner_vec]⟩
  · rw [diameter_finish, torusPoint_unknot]
    exact ⟨π, by simp [unknot_zero_apply], norm_vec_eq_one (by simp),
      by simp [deriv_unknot_apply, inner_vec]⟩

theorem direction_smul {r : ℝ} (hr : 0 < r) (q v : Space) (hv : ‖v‖ = 1) :
    direction (q, r • v) = v := by
  simp [direction, norm_smul, abs_of_pos hr, hv, smul_smul, hr.ne']

/-! ### The straight disc -/

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The strip over a chord of the torus, as a disc of the link with one negative puncture. -/
def straightDisc (hJ : IsCylindrical J) (c : LinkChord K p) (h : c.IsPure) : LinkDisc K p J where
  arity := 1
  puncture := fun _ => 0
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  isPositive := fun _ => false
  toFun := stripMap (c.toReebChord h) 0
  top := c
  chord := fun _ => c
  shape := .inl fun _ => rfl
  contDiffOn z hz :=
    (contDiffAt_stripMap _ 0 hz.1 (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := stripMap_snd_ne_zero _ 0 z
  holomorphic z hz := fderivWithin_stripMap hJ _ 0 hz.1 (by simpa using hz.2 0)
  boundary s hs := Or.inl (stripMap_mem_cone _ 0 (hs 0))
  asymptotic_top := ⟨1, one_pos, fun n => ⟨1, one_pos, 0, 0, fun w hw _ => by
    rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
      (fun v hv => by
        simp [stripMap_exp _ 0 hv.1 hv.2, flowCylinder, LinkChord.cylinder,
          LinkChord.toReebChord]) hw n]
    simp⟩⟩
  cylindrical := hJ
  asymptotic i := ⟨1, one_pos, fun n => ⟨1, one_pos, 0, 0, fun w hw _ => by
    rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
      (fun v hv => by
        simp [stripMap_exp _ 0 hv.1 hv.2, flowCylinder, LinkChord.cylinder,
          LinkChord.toReebChord]) hw n]
    simp⟩⟩

theorem straightDisc_ray (hJ : IsCylindrical J) (c : LinkChord K p) (h : c.IsPure) {s : ℝ}
    (hs : s ≠ 0) : ((straightDisc hJ c h).toFun s).1 = (bif decide (s < 0) then c.finish
      else c.start).1 ∧ direction ((straightDisc hJ c h).toFun s) = c.start.2 := by
  have hn : ‖c.start.2‖ = 1 := by
    obtain ⟨-, -, hn, -⟩ := h.1
    exact hn
  refine ⟨?_, direction_smul (exp_pos _) _ _ hn⟩
  rcases lt_or_gt_of_ne hs with e | e
  · simpa [straightDisc, e, ReebChord.finish, LinkChord.finish, LinkChord.toReebChord] using
      stripMap_fst_neg (c.toReebChord h) 0 e
  · simpa [straightDisc, not_lt.2 e.le, LinkChord.toReebChord] using
      stripMap_fst_pos (c.toReebChord h) 0 e

/-- The straight strip over the diameter of the round circle, for the standard structure. -/
def diameterStrip (p : Space) : LinkDisc Knot.unknot p StructureModels.standard :=
  straightDisc StructureModels.isCylindrical_standard (diameter p) (diameter_isPure p)

/-- Its boundary is at the beginning of the diameter to the right of the origin. -/
theorem diameterStrip_ray {s : ℝ} (hs : 0 < s) (p : Space) :
    ((diameterStrip p).toFun s).1 = (diameter p).start.1 ∧
      direction ((diameterStrip p).toFun s) = (diameter p).start.2 := by
  obtain ⟨e1, e2⟩ := straightDisc_ray StructureModels.isCylindrical_standard (diameter p)
    (diameter_isPure p) hs.ne'
  exact ⟨by simpa [diameterStrip, not_lt.2 hs.le] using e1, e2⟩

end KnotContact

end
