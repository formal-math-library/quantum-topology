/-
The setting of compactness for one cylindrical structure.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NoDrift

/-!
# The setting of one cylindrical structure

If the points of a conical Lagrangian are bounded and it has finitely many chords, all of them
nondegenerate, then the targets of a cylindrical structure and the cylinders over the chords are a
setting of compactness.

## Main result

* `KnotContact.Compactness.isSetting_cylindricalTargets`.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ}

/-- The ends of a cylinder over a chord lie on the Lagrangian. -/
private theorem mem_of_chord (i : Chord L × Bool) :
    cylinderStart i ∈ L ∧ reebFlow ((chordCylinders L).action i) (cylinderStart i) ∈ L := by
  obtain ⟨c, _ | _⟩ := i
  · simpa [cylinderStart, chordCylinders, reebFlow] using ⟨c.start_mem, c.finish_mem⟩
  · simpa [cylinderStart, chordCylinders, reebFlow] using ⟨c.finish_mem, c.start_mem⟩

private theorem exists_eq_exp {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    Complex.exp (halfLog z) = z ∧ (halfLog z).im ∈ Icc 0 Real.pi := by
  have h1 : (Complex.log z).im ∈ Icc 0 Real.pi := by
    rw [Complex.log_im]
    exact ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩
  have h2 : halfLog z = Complex.log z := by
    rw [← halfLog_exp h1.1 h1.2, Complex.exp_log h0]
  rw [h2]
  exact ⟨Complex.exp_log h0, h1⟩

/-- The cylinders over chords are bounded curves for the targets of a cylindrical structure. -/
theorem isBoundedCurve_chordCylinders (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (i : Chord L × Bool) {T : Target} (hT : T ∈ cylindricalTargets J) :
    IsBoundedCurve T L R upperHalf {0}ᶜ ((chordCylinders L).map i) := by
  obtain ⟨h0, h1⟩ := mem_of_chord i
  have hx : ‖(cylinderStart i).2‖ = 1 := i.1.norm_start
  rw [show (chordCylinders L).map i = _ from funext (chordCylinders_map i)]
  set x := cylinderStart i
  set ℓ := (chordCylinders L).action i
  have hne {z : ℂ} (hz : z ∈ ({0}ᶜ : Set ℂ)) : z ≠ (0 : ℝ) := by simpa using hz
  have hmem {y : Phase} (hy : y ∈ L) (hyx : y.2 = x.2) {z : ℂ}
      (hz : (flowStrip x ℓ 1 0 z).1 = y.1) : flowStrip x ℓ 1 0 z ∈ L := by
    have h2 : flowStrip x ℓ 1 0 z =
        scaleFibre (1 * Real.exp (ℓ / Real.pi * (halfLog (z - (0 : ℝ))).re)) y :=
      Prod.ext hz (by rw [scaleFibre, hyx]; rfl)
    rw [h2]
    exact hL.scale_mem y hy _ (by positivity)
  have hsnd (z : ℂ) : (flowStrip x ℓ 1 0 z).2 ≠ 0 := flowStrip_snd_ne_zero hx one_ne_zero z
  refine ⟨⟨isOpen_compl_singleton,
    fun z hz => (contDiffAt_flowStrip hz.2 (hne hz.1)).contDiffWithinAt, fun z _ => hsnd z,
    fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [hT.1 (hsnd z)]
    exact fderivWithin_flowStrip hJ hx one_pos hz.2 (hne hz.1)
  · rw [frontier_upperHalf] at hz
    have h2 : z = (z.re : ℝ) := Complex.ext rfl hz.2
    rcases lt_trichotomy z.re 0 with h | h | h
    · rw [h2]
      exact hmem h1 rfl (flowStrip_fst_left h)
    · exact (hne hz.1 (by rw [h2, h])).elim
    · rw [h2]
      exact hmem h0 rfl (flowStrip_fst_right h)
  · obtain ⟨-, h2⟩ := exists_eq_exp hz.2 hz.1
    have h3 : 0 ≤ (halfLog z).im / Real.pi := div_nonneg h2.1 Real.pi_pos.le
    have h4 : (halfLog z).im / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 h2.2
    have h5 := convex_closedBall (0 : Space) R (mem_closedBall_zero_iff.2 (hR x h0))
      (mem_closedBall_zero_iff.2 (hR _ h1)) (sub_nonneg.2 h4) h3 (sub_add_cancel 1 _)
    rw [mem_closedBall_zero_iff] at h5
    have h6 : (flowStrip x ℓ 1 0 z).1 = (1 - (halfLog z).im / Real.pi) • x.1 +
        ((halfLog z).im / Real.pi) • (reebFlow ℓ x).1 := by
      simp only [flowStrip, flowLine, reebFlow, Complex.ofReal_zero, sub_zero]
      module
    rwa [h6]

/-- **The setting of one cylindrical structure.** -/
theorem isSetting_cylindricalTargets (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (hfin : Finite (Chord L)) (hnd : ∀ c : Chord L, c.IsNondegenerate) :
    IsSetting (cylindricalTargets J) L R (chordCylinders L) where
  isFamily := isFamily_cylindricalTargets hJ
  isLagrangianCone := hL
  finite := inferInstance
  action_ne_zero i := by
    obtain ⟨c, _ | _⟩ := i <;> simp [chordCylinders, c.length_pos.ne']
  isBoundedCurve i := by
    have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨_, hT, isBoundedCurve_chordCylinders hJ hL hR i hT, fun r hr => halfAction_flowStrip hT
      (x := cylinderStart i) i.1.norm_start one_pos (fun z _ _ => chordCylinders_map i z) hr⟩
  map_mul i := by
    refine ⟨(chordCylinders L).action i / Real.pi, fun a ha z hz hz0 => ?_⟩
    obtain ⟨h1, h2⟩ := exists_eq_exp hz hz0
    have h3 : halfLog (a * z) = Real.log a + halfLog z := by
      rw [← halfLog_exp (w := Real.log a + halfLog z) (by simpa using h2.1) (by simpa using h2.2),
        Complex.exp_add, h1, ← Complex.ofReal_exp, Real.exp_log ha]
    rw [chordCylinders_map, chordCylinders_map]
    simp [flowStrip, flowLine, scaleFibre, h3, mul_add, Real.exp_add, smul_smul,
      Real.rpow_def_of_pos ha, mul_comm (Real.log a)]
  eq_of_translate i j s hs hij h := by
    have h1 := h 1 (by simp [upperHalf]) one_ne_zero
    obtain ⟨c, b⟩ := i
    obtain ⟨d, b'⟩ := j
    have h2 := c.length_pos
    have h3 := d.length_pos
    have h4 : halfLog 1 = 0 := by
      simpa using halfLog_exp (w := 0) (by simp) (by simp [Real.pi_pos.le])
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> simp [chordCylinders] at hij ⊢ <;> linarith
    have h5 : c.length = d.length := by cases b <;> simpa [chordCylinders] using hij
    obtain ⟨h6, h7⟩ : (cylinderStart (c, b)).1 = (cylinderStart (d, b)).1 ∧
        (cylinderStart (c, b)).2 = s • (cylinderStart (d, b)).2 := by
      rw [chordCylinders_map, chordCylinders_map] at h1
      simpa [flowStrip, flowLine, scaleFibre, h4, Prod.ext_iff] using h1
    change c.start.2 = s • d.start.2 at h7
    have h8 : s = 1 := by
      have := congrArg norm h7
      rwa [norm_smul, c.norm_start, d.norm_start, mul_one, Real.norm_of_nonneg hs.le,
        eq_comm] at this
    rw [h8, one_smul] at h7
    have h9 : c.start.1 = d.start.1 := by
      cases b <;> simpa [cylinderStart, reebFlow, h5, h7] using h6
    exact congrArg (·, b) (Chord.ext (Prod.ext h9 h7) h5)
  exists_eq T hT S hS u hu h := exists_eq_of_density_eq_zero hJ hL hT hS hu h
  exists_eq_or T hT u hu h := exists_eq_cylinder_of_density_eq_zero hJ hL hT hu h
  stiff i η hη := exists_isNearTranslate_of_forall hJ hL (hnd i.1) hη

end KnotContact.Compactness
