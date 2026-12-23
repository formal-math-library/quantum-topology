/-
The linking number of the two boundary circles of the band with one full twist.
-/
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The linking number of the boundary of the twisted band

The two boundary circles of the band with one full twist, `Knot.bandLink`, directed as the
boundary of the band, have linking number `1`: `Knot.linkingNumber_bandLink`.

The Gauss linking integral is followed along two families of pairs of disjoint closed curves.
In the first, one boundary curve is moved through the band to its core, the plane unit circle.
In the second, the other boundary curve, which lies at distance `1/2` from the core in the
direction of the band, is turned around the core until it lies in the direction of the normal
field of the band (`Knot.turnedCurve`); there it is the curve `twistedCurve (1/2)`, whose Gauss
linking integral with the plane unit circle is `-4π`.  Running the first boundary curve backwards,
as the direction of the boundary requires, changes the sign.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The curves of the twisted band at distance `e u` from the core depend smoothly on `u` and on
the parameter together. -/
theorem contDiff_bandPoint_family {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bandPoint (Real.cos p.2) (Real.sin p.2) (e p.1) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => e p.1 := he.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  unfold bandPoint
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.sub (h1.mul hs)).mul hc
  · exact (contDiff_const.sub (h1.mul hs)).mul hs
  · exact h1.mul hc

/-- The closed curve at distance `1/2` from the plane unit circle in the direction that makes the
angle `θ` with the normal field of the twisted band at the point of parameter `t`. -/
noncomputable def turnedCurve (θ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + Real.cos (t + θ) / 2) * Real.cos t, (1 + Real.cos (t + θ) / 2) * Real.sin t,
    Real.sin (t + θ) / 2]

/-- The curves `turnedCurve θ` depend smoothly on `θ` and the parameter together. -/
theorem contDiff_turnedCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnedCurve p.1 p.2 := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 := contDiff_snd.add contDiff_fst
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hca : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (p.2 + p.1) := Real.contDiff_cos.comp ha
  have hsa : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (p.2 + p.1) := Real.contDiff_sin.comp ha
  unfold turnedCurve
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.add (hca.div_const 2)).mul hc
  · exact (contDiff_const.add (hca.div_const 2)).mul hs
  · exact hsa.div_const 2

/-- The curves `turnedCurve θ` have period `2π`. -/
theorem periodic_turnedCurve (θ : ℝ) : Function.Periodic (turnedCurve θ) (2 * Real.pi) := by
  intro t
  simp [turnedCurve, add_right_comm t (2 * Real.pi) θ]

/-- No curve `turnedCurve θ` meets the plane unit circle: its points are at distance `1/2` from
the circle. -/
theorem unknotCurve_ne_turnedCurve (θ s t : ℝ) : unknotCurve s ≠ turnedCurve θ t := by
  intro h
  have e0 : Real.cos s = (1 + Real.cos (t + θ) / 2) * Real.cos t := by
    simpa [unknotCurve, turnedCurve] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 : Real.sin s = (1 + Real.cos (t + θ) / 2) * Real.sin t := by
    simpa [unknotCurve, turnedCurve] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 : (0 : ℝ) = Real.sin (t + θ) / 2 := by
    simpa [unknotCurve, turnedCurve] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hs0 : Real.sin (t + θ) = 0 := by linarith
  have h1 := Real.sin_sq_add_cos_sq (t + θ)
  rw [hs0] at h1
  have h2 := Real.sin_sq_add_cos_sq s
  have h3 := Real.sin_sq_add_cos_sq t
  rw [e0, e1] at h2
  have h4 : (1 + Real.cos (t + θ) / 2) ^ 2 = 1 := by nlinarith
  nlinarith

/-- In the direction of the normal field of the band the curve is `twistedCurve (1/2)`. -/
theorem turnedCurve_zero : turnedCurve 0 = twistedCurve (1 / 2) := by
  funext t
  ext j
  fin_cases j
  · show (1 + Real.cos (t + 0) / 2) * Real.cos t = (1 + 1 / 2 * Real.cos t) * Real.cos t
    rw [add_zero]
    ring
  · show (1 + Real.cos (t + 0) / 2) * Real.sin t = (1 + 1 / 2 * Real.cos t) * Real.sin t
    rw [add_zero]
    ring
  · show Real.sin (t + 0) / 2 = 1 / 2 * Real.sin t
    rw [add_zero]
    ring

/-- A quarter of a turn back, the curve is the boundary curve of the band at `s = -1/2`. -/
theorem turnedCurve_neg_pi_div_two :
    turnedCurve (-(Real.pi / 2)) = fun t => bandPoint (Real.cos t) (Real.sin t) (-1 / 2) := by
  funext t
  have hc : Real.cos (t + -(Real.pi / 2)) = Real.sin t := by
    rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  have hs : Real.sin (t + -(Real.pi / 2)) = -Real.cos t := by
    rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two]
  ext j
  fin_cases j
  · show (1 + Real.cos (t + -(Real.pi / 2)) / 2) * Real.cos t =
      (1 - -1 / 2 * Real.sin t) * Real.cos t
    rw [hc]
    ring
  · show (1 + Real.cos (t + -(Real.pi / 2)) / 2) * Real.sin t =
      (1 - -1 / 2 * Real.sin t) * Real.sin t
    rw [hc]
    ring
  · show Real.sin (t + -(Real.pi / 2)) / 2 = -1 / 2 * Real.cos t
    rw [hs]
    ring

/-- The Gauss linking integral of the two boundary curves of the twisted band is `4π`. -/
theorem linkingIntegral_bandCurve :
    linkingIntegral (bandCurve 0) (bandCurve 1) = 4 * Real.pi := by
  have hper : ∀ s : ℝ,
      Function.Periodic (fun t => bandPoint (Real.cos t) (Real.sin t) s) (2 * Real.pi) := by
    intro s t
    simp
  have e0 : bandCurve 0 = fun t => (fun t => bandPoint (Real.cos t) (Real.sin t) (1 / 2)) (-t) := by
    funext t
    simp [bandCurve]
  have e1 : bandCurve 1 = fun t => bandPoint (Real.cos t) (Real.sin t) (-1 / 2) := by
    funext t
    simp [bandCurve]
  have k1 := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => bandPoint (Real.cos s) (Real.sin s) ((1 + Real.cos u) / 4))
    (g₂ := fun _ t => bandPoint (Real.cos t) (Real.sin t) (-1 / 2))
    ((contDiff_bandPoint_family ((contDiff_const.add Real.contDiff_cos).div_const 4)).of_le
      ENat.LEInfty.out)
    ((contDiff_bandPoint_family contDiff_const).of_le ENat.LEInfty.out)
    (fun u => hper _) (fun _ => hper _)
    (fun u s t h => by
      have hu1 := Real.neg_one_le_cos u
      have hu2 := Real.cos_le_one u
      obtain ⟨-, -, h3⟩ := bandPoint_injective (Real.cos_sq_add_sin_sq s)
        (abs_le.2 ⟨by linarith, by linarith⟩) (Real.cos_sq_add_sin_sq t)
        (by norm_num [abs_le]) h
      linarith) 0 Real.pi
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun θ t => turnedCurve θ t)
    ((contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out)
    (contDiff_turnedCurve.of_le ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve) periodic_turnedCurve
    (fun θ s t => unknotCurve_ne_turnedCurve θ s t) (-(Real.pi / 2)) 0
  have ecore : (fun s => bandPoint (Real.cos s) (Real.sin s) ((1 + Real.cos Real.pi) / 4)) =
      unknotCurve := by
    funext s
    ext j
    fin_cases j <;> simp [bandPoint, unknotCurve]
  have ehalf : (fun s => bandPoint (Real.cos s) (Real.sin s) ((1 + Real.cos 0) / 4)) =
      fun s => bandPoint (Real.cos s) (Real.sin s) (1 / 2) := by
    funext s
    rw [Real.cos_zero]
    norm_num
  rw [ecore, ehalf] at k1
  rw [show (fun t => turnedCurve (-(Real.pi / 2)) t) = turnedCurve (-(Real.pi / 2)) from rfl,
    show (fun t => turnedCurve 0 t) = turnedCurve 0 from rfl,
    turnedCurve_neg_pi_div_two, turnedCurve_zero,
    linkingIntegral_unknotCurve_twistedCurve (by norm_num) (by norm_num)] at k2
  rw [e0, e1, linkingIntegral_comp_neg_left _ (hper _), k1, k2]
  ring

/-- The two components of the Hopf link `bandLink` have linking number `1`. -/
theorem linkingNumber_bandLink {i j : Fin 2} (hij : i ≠ j) : bandLink.linkingNumber i j = 1 := by
  have h01 : bandLink.linkingNumber 0 1 = 1 :=
    bandLink.linkingNumber_eq_of_linkingIntegral_eq (by decide) (m := 1) (by
      show linkingIntegral (bandCurve 0) (bandCurve 1) = _
      rw [linkingIntegral_bandCurve]
      push_cast
      ring)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · rw [Link.linkingNumber_symm]
    exact h01
  · exact absurd rfl hij

end Knot
