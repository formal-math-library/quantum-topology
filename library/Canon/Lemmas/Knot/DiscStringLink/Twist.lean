/-
String links given by curves in the plane, and the twist of two strings over the disc.
-/
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy
import Canon.Lemmas.Clasper.TorusStrand

/-!
# The twist in the cylinder over the disc

## Main definitions

* `DiscStringLink.ofHorizontal`: the string link whose strings rise at unit speed over given
  smooth curves of the open disc.
* `DiscStringLink.twist`: two strings, the second of which runs once, positively, around the
  vertical first one.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscStringLink

/-- A smooth curve of the plane with values in the open disc is smooth as a curve in the disc. -/
theorem contMDiff_openDisc {f : ℝ → openDisc} (h : ContDiff ℝ ∞ fun t => (f t : ℂ)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ f := fun t =>
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞) f Set.univ t).1 (h.contMDiff t)

/-- The string link over `p` whose `i`-th string is `t ↦ (g i t, t)`, for smooth curves `g i` of
the disc that rest at `p i` near both ends and never meet at the same time. -/
def ofHorizontal {n : ℕ} (p : Fin n ↪ openDisc) (g : Fin n → ℝ → openDisc)
    (hg : ∀ i, ContDiff ℝ ∞ fun t => (g i t : ℂ))
    (hc : ∀ i t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → g i t = p i)
    (hne : ∀ i j t, g i t = g j t → i = j) : DiscStringLink p :=
  ⟨(g, fun _ t => t), fun i => contMDiff_openDisc (hg i), fun _ => contDiff_id,
    ⟨1 / 4, by norm_num, fun i t ht => ⟨hc i t (ht.imp id fun h => by linarith), rfl⟩⟩,
    fun i t => by
      rw [ModelWithCorners.interior_eq_univ]
      exact mem_univ _,
    fun _ _ h0 h1 => ⟨h0, h1⟩,
    fun _ t => Or.inr (by rw [deriv_id'']; exact one_ne_zero),
    fun i j t t' hs (hh : t = t') => ⟨hne i j t (hh ▸ hs), hh⟩⟩

/-- A point of the plane of norm less than one, as a point of the open disc. -/
def discPt (z : ℂ) (h : ‖z‖ < 1) : openDisc := ⟨z, by simpa using h⟩

/-- The two points of the twist: `0` and `1 / 2`. -/
def twistPts : Fin 2 ↪ openDisc where
  toFun := ![discPt 0 (by simp), discPt (1 / 2) (by norm_num)]
  inj' := by
    intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [discPt] at h')

theorem twistPts_zero : (twistPts 0 : ℂ) = 0 := rfl

theorem twistPts_one : (twistPts 1 : ℂ) = 1 / 2 := rfl

/-- The angle of the second string of the twist at the time `t`. -/
def twistAngle (t : ℝ) : ℝ := 2 * Real.pi * TorusStrand.ramp t

/-- The second string of the twist, projected to the disc. -/
def twistCurve (t : ℝ) : ℂ := 1 / 2 * Circle.exp (twistAngle t)

theorem norm_twistCurve (t : ℝ) : ‖twistCurve t‖ = 1 / 2 := by
  rw [twistCurve, norm_mul, Circle.norm_coe, mul_one]
  norm_num

theorem contDiff_twistCurve : ContDiff ℝ ∞ twistCurve := by
  have h : twistCurve = fun t => 1 / 2 * Complex.exp (((2 * Real.pi * TorusStrand.ramp t : ℝ) : ℂ)
      * Complex.I) := rfl
  rw [h]
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul TorusStrand.contDiff_ramp)).mul contDiff_const).cexp

theorem twistCurve_of_ends {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : twistCurve t = 1 / 2 := by
  rcases h with h | h
  · simp [twistCurve, twistAngle, TorusStrand.ramp_of_le h]
  · simp [twistCurve, twistAngle, TorusStrand.ramp_of_ge h]

/-- The horizontal parts of the two strings of the twist. -/
def twistStrings : Fin 2 → ℝ → openDisc :=
  ![fun _ => discPt 0 (by simp), fun t => discPt (twistCurve t)
    (by rw [norm_twistCurve]; norm_num)]

/-- The twist: two strings over `0` and `1 / 2`, the first vertical, the second running once
around it in the positive sense while it rises. -/
def twist : DiscStringLink twistPts :=
  ofHorizontal twistPts twistStrings
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_twistCurve)
    (fun i t h => by
      fin_cases i
      · rfl
      · exact Subtype.ext (twistCurve_of_ends h))
    (fun i j t h => by
      have h' : (twistStrings i t : ℂ) = twistStrings j t := congrArg Subtype.val h
      have hne : twistCurve t ≠ 0 := fun e => by
        have := norm_twistCurve t
        rw [e, norm_zero] at this
        norm_num at this
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h'.symm hne
      · exact absurd h' hne
      · rfl)

theorem curve_twist_zero (t : ℝ) : twist.curve 0 t = (0, t) := rfl

theorem curve_twist_one (t : ℝ) : twist.curve 1 t = (twistCurve t, t) := rfl

/-- The first string of the twist is straight. -/
theorem isStraight_twist_zero : twist.IsStraight 0 := fun _ => rfl

end DiscStringLink

end
