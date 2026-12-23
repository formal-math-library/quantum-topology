/-
The standard trivial link and its model made of unit circles.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Sphere

/-!
# The standard trivial link and its model made of unit circles

The standard trivial link `Knot.trivialLink n` is made of circles of diameter `1/2` with centres
`(i, 0, 0)`; the model `Knot.unlink n` is made of unit circles with centres `(3 i, 0, 0)`, and its
first circle is the plane circle of the standard unknot.  This file proves that the two are
isotopic, by shrinking each circle while its centre moves, and transfers the relations of isotopy
and of equivalence of links from one to the other, in `ℝ³` and in the 3-sphere.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

theorem trivialLink_apply (n : ℕ) (i : Fin n) (t : ℝ) : trivialLink n i t = latticeCircle i t :=
  rfl

theorem unlink_apply_eq (n : ℕ) (i : Fin n) (t : ℝ) : unlink n i t = unlinkCurve i t := rfl

/-- The model with one unit circle is the standard unknot. -/
theorem unlink_one_eq_unknot : unlink 1 = unknot := by
  refine Link.ext fun i t => ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  show unlinkCurve 0 t = unknotCurve t
  rw [unlinkCurve_zero]

/-- The trivial links without components: the model and the standard one are the same link. -/
theorem trivialLink_zero_eq_unlink : trivialLink 0 = unlink 0 :=
  Link.ext fun i => i.elim0

/-- The model of the trivial link made of unit circles is isotopic to the standard trivial link:
at the time `u` the circle `i` has radius `1 - 3 u / 4` and centre `((3 - 2 u) i, 0, 0)`, so that
distinct circles stay disjoint. -/
theorem unlink_isotopic_trivialLink (n : ℕ) : (unlink n).IsotopicB (trivialLink n) := by
  refine Link.isotopic_of_affineFamily (unlink n) (unlink n) (trivialLink n)
    (fun _ u => (1 - 3 / 4 * u) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (fun i u => (u / 4 * (i : ℝ)) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
    (fun _ => ?_) (fun i => ?_) (fun u hu _ => ?_) (fun u hu i j s t h => ?_) (fun i t => ?_)
    (fun i t => ?_)
  · exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).smul contDiff_snd
  · exact ((contDiff_id.div_const 4).mul contDiff_const).smul contDiff_const
  · have hpos : (0 : ℝ) < 1 - 3 / 4 * u := by linarith [hu.2]
    intro x y hxy
    exact smul_right_injective _ hpos.ne' hxy
  · by_contra hij
    have hpos : (0 : ℝ) < 1 - 3 / 4 * u := by linarith [hu.2]
    have h0 : (1 - 3 / 4 * u) * (3 * (i : ℝ) + Real.cos s) + u / 4 * (i : ℝ) * 1 =
        (1 - 3 / 4 * u) * (3 * (j : ℝ) + Real.cos t) + u / 4 * (j : ℝ) * 1 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simpa [unlink_apply_eq, unlinkCurve] using this
    have hcs := Real.cos_le_one s
    have hcs' := Real.neg_one_le_cos s
    have hct := Real.cos_le_one t
    have hct' := Real.neg_one_le_cos t
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [hu.1, hu.2]
    · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      nlinarith [hu.1, hu.2]
  · simp
  · rw [trivialLink_apply, unlink_apply_eq]
    ext k
    fin_cases k
    · show (i : ℝ) + Real.cos t / 4 =
        (1 - 3 / 4 * 1) * (3 * (i : ℝ) + Real.cos t) + 1 / 4 * (i : ℝ) * 1
      ring
    · show Real.sin t / 4 = (1 - 3 / 4 * 1) * Real.sin t + 1 / 4 * (i : ℝ) * 0
      ring
    · show (0 : ℝ) = (1 - 3 / 4 * 1) * 0 + 1 / 4 * (i : ℝ) * 0
      ring

/-- The standard trivial link is isotopic to its model made of unit circles. -/
theorem trivialLink_isotopic_unlink (n : ℕ) : (trivialLink n).IsotopicB (unlink n) :=
  (unlink_isotopic_trivialLink n).symm

/-- The standard trivial link with one component is isotopic to the standard unknot. -/
theorem trivialLink_one_isotopic_unknot : (trivialLink 1).IsotopicB unknot :=
  unlink_one_eq_unknot ▸ trivialLink_isotopic_unlink 1

namespace Link

variable {n : ℕ}

/-- A link of `ℝ³` is isotopic to the standard trivial link if and only if it is isotopic to the
model made of unit circles. -/
theorem isotopic_trivialLink_iff
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    L.IsotopicB (trivialLink n) ↔ L.IsotopicB (unlink n) :=
  ⟨fun h => h.trans (trivialLink_isotopic_unlink n),
    fun h => h.trans (unlink_isotopic_trivialLink n)⟩

/-- A link of `ℝ³` is equivalent, as an unoriented link, to the standard trivial link if and only if
it is equivalent to the model made of unit circles. -/
theorem unorientedEquivalent_trivialLink_iff_unlink
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    L.UnorientedEquivalent (trivialLink n) ↔ L.UnorientedEquivalent (unlink n) :=
  ⟨fun h => h.trans (trivialLink_isotopic_unlink n).equivalent.unorientedEquivalent,
    fun h => h.trans (unlink_isotopic_trivialLink n).equivalent.unorientedEquivalent⟩

/-- A link of the 3-sphere is equivalent, as an unoriented link, to the standard trivial link seen
in the sphere if and only if it is equivalent to the model made of unit circles seen there. -/
theorem unorientedEquivalent_trivialLink_toSphere_iff
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    L.UnorientedEquivalent (trivialLink n).toSphere ↔
      L.UnorientedEquivalent (unlink n).toSphere :=
  ⟨fun h => h.trans (trivialLink_isotopic_unlink n).toSphere.equivalent.unorientedEquivalent,
    fun h => h.trans (unlink_isotopic_trivialLink n).toSphere.equivalent.unorientedEquivalent⟩

end Link

end Knot
