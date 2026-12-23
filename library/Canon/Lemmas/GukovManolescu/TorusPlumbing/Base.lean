import Canon.Knot.Torus
import Canon.Lemmas.GukovManolescu.TorusPlumbing.BaseLink
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryExists

/-!
# The surgery on the first link of the plumbing of a torus knot

With the coefficient `0` on the great circle of framing `-1`, `-a / α` and `-b / β` on the two
axes, where `α b + β a + 1 = a b`, the surgery on the base link gives the 3-sphere back: the twist
along the great circle, the rotation, and the linear change of the two angles.  The leaf goes onto
the torus knot.

## Main results

* `Plumbing.TorusModel.isStage_base`, `Plumbing.TorusModel.image_leaf`.
-/

open scoped Manifold ContDiff
open Metric Set Knot Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

namespace Plumbing.TorusModel

open Manifold3 (stdOrientationRealComplex expCoord angleChange)

/-- The squeeze does not change the angle. -/
theorem exists_thin_exp (u : ℝ) :
    ∃ ρ : ℝ, ∀ θ : ℝ, thin (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I) := by
  have hpos : (0 : ℝ) < (√(1 + 1024 * Real.exp u ^ 2))⁻¹ := by positivity
  refine ⟨Real.log (√(1 + 1024 * Real.exp u ^ 2))⁻¹ + u, fun θ => ?_⟩
  rw [thin, radialShrink, Complex.normSq_eq_norm_sq, Complex.norm_exp,
    Complex.real_smul, Complex.ofReal_add, add_assoc, Complex.exp_add (Real.log _ : ℂ),
    ← Complex.ofReal_exp (Real.log _), Real.exp_log hpos]
  simp

/-- The tube with one twist is the untwisted one with the angle turned along the circle. -/
theorem tubeMap_one_exp (t u θ : ℝ) :
    tubeMap 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      tubeMap 0 (t, Complex.exp ((u : ℂ) + ((θ + t : ℝ) : ℂ) * Complex.I)) := by
  refine eq_tubeMap_of_coords (inv_pos.2 (rho_pos (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))))
    (zS_tubeMap _ _) ?_
  rw [wS_tubeMap, ← Complex.exp_add]
  push_cast
  ring_nf

/-- Exchanging the coordinates exchanges the two angles and negates the radial logarithm. -/
theorem swap_tubeMap_exp (t u θ : ℝ) :
    swap (tubeMap 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      tubeMap 0 (θ, Complex.exp (((-u : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  refine eq_tubeMap_of_coords (mul_pos
    (inv_pos.2 (rho_pos (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))) (Real.exp_pos u)) ?_ ?_
  · rw [zS_swap, wS_tubeMap, Complex.exp_add]
    simp [mul_assoc]
  · rw [wS_swap, zS_tubeMap, Complex.exp_add]
    push_cast
    rw [Complex.exp_add, Complex.exp_neg]
    field_simp

/-- A point off both axes has logarithmic coordinates in the untwisted tube. -/
theorem exists_exp_of_ne {x : S3} (hz : zS x ≠ 0) (hw : wS x ≠ 0) :
    ∃ t u θ : ℝ, x = tubeMap 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have h : wS x / ‖zS x‖ ≠ 0 := div_ne_zero hw (by exact_mod_cast norm_ne_zero_iff.2 hz)
  obtain ⟨u, θ, huθ⟩ := Manifold3.SurgeryData.exists_exp_eq h
  exact ⟨_, u, θ, by rw [huθ]; exact exists_tubeMap_eq hz⟩

/-- A point of the first axis is a point of the core of the tube. -/
theorem eq_tubeMap_of_wS_eq_zero {x : S3} (hw : wS x = 0) : x = tubeMap 0 ((zS x).arg, 0) := by
  have h1 : ‖zS x‖ ^ 2 + ‖wS x‖ ^ 2 = 1 := norm_sq_coords x
  have hz : zS x ≠ 0 := fun hz => by simp [hz, hw] at h1
  simpa [hw] using exists_tubeMap_eq hz

/-- The core of the tube lies in the first axis. -/
theorem wS_tubeMap_core (k : ℤ) (t : ℝ) : wS (tubeMap k (t, 0)) = 0 := by
  rw [wS_tubeMap]
  simp

variable {a b α β : ℤ}

/-- The change of the two angles with the rows `(b - β, β)` and `(α, a - α)`. -/
def angleMap (a b α β : ℤ) : S3 → S3 :=
  Manifold3.surgeryMap (tube 0) (fun _ => b - β) (fun _ => β) (fun _ => α) (fun _ => a - α)

/-- The exponential coordinates of the untwisted tube. -/
theorem tube_expCoord (t u θ : ℝ) :
    tube 0 0 (expCoord (t, (u : ℂ) + (θ : ℂ) * Complex.I)) =
      tubeMap 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := rfl

/-- The change of angles in logarithmic coordinates. -/
theorem angleMap_exp (t u θ : ℝ) :
    angleMap a b α β (tubeMap 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      tubeMap 0 ((β : ℝ) * θ + ((b : ℝ) - β) * t, Complex.exp ((u : ℂ) +
        ((((a : ℝ) - α) * θ + (α : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  rw [← tube_expCoord, angleMap, Manifold3.surgeryMap_apply]
  change tubeMap 0 (expCoord _) = _
  rw [Manifold3.angleChange_apply, expCoord]
  simp

/-- The matrix of the change of angles has determinant one. -/
theorem det_angleMap (he : α * b + β * a + 1 = a * b) :
    ∀ _ : Fin 1, (b - β) * (a - α) - β * α = 1 := fun _ => by linear_combination -he

/-- The inverse matrix undoes the change of angles. -/
theorem angleMap_left_inverse (he : α * b + β * a + 1 = a * b) (x : S3) :
    Manifold3.surgeryMap (tube 0) (fun _ => a - α) (-fun _ => β) (-fun _ => α) (fun _ => b - β)
      (angleMap a b α β x) = x :=
  Manifold3.surgeryMap_surgeryMap (tube 0) (det_angleMap he) x

/-- The change of angles is injective. -/
theorem angleMap_injective (he : α * b + β * a + 1 = a * b) :
    Function.Injective (angleMap a b α β) := fun x y e => by
  rw [← angleMap_left_inverse he x, e, angleMap_left_inverse he]

/-- The change of angles is surjective. -/
theorem angleMap_surjective (he : α * b + β * a + 1 = a * b) :
    Function.Surjective (angleMap a b α β) := fun x => by
  refine ⟨Manifold3.surgeryMap (tube 0) (fun _ => a - α) (-fun _ => β) (-fun _ => α)
    (fun _ => b - β) x, ?_⟩
  have h := Manifold3.surgeryMap_surgeryMap (tube 0) (a := fun _ : Fin 1 => a - α)
    (b := -fun _ => β) (c := -fun _ => α) (d := fun _ => b - β)
    (fun i => by simp only [Pi.neg_apply]; linear_combination -he) x
  rwa [neg_neg, neg_neg] at h

/-- The change of angles fixes the two axes. -/
theorem angleMap_of_axis {x : S3} (h : zS x = 0 ∨ wS x = 0) : angleMap a b α β x = x := by
  refine Manifold3.surgeryMap_of_forall_ne _ _ _ _ _ fun i y e => ?_
  have hx : x = tubeMap 0 (y.1, Complex.exp y.2) := e
  have hr := inv_pos.2 (rho_pos ((y.1, Complex.exp y.2) : ℝ × ℂ))
  rcases h with h | h
  · have h' := norm_zS_tubeMap 0 (y.1, Complex.exp y.2)
    rw [← hx, h, norm_zero] at h'
    linarith
  · have h' := norm_wS_tubeMap 0 (y.1, Complex.exp y.2)
    rw [← hx, h, norm_zero] at h'
    exact (mul_pos hr (norm_pos_iff.2 (Complex.exp_ne_zero y.2))).ne h'

/-- The change of angles keeps the absolute values of the two coordinates. -/
theorem norm_angleMap (x : S3) :
    ‖zS (angleMap a b α β x)‖ = ‖zS x‖ ∧ ‖wS (angleMap a b α β x)‖ = ‖wS x‖ := by
  by_cases h : zS x = 0 ∨ wS x = 0
  · rw [angleMap_of_axis h]
    exact ⟨rfl, rfl⟩
  · push Not at h
    obtain ⟨t, u, θ, rfl⟩ := exists_exp_of_ne h.1 h.2
    rw [angleMap_exp, norm_zS_tubeMap, norm_zS_tubeMap, norm_wS_tubeMap, norm_wS_tubeMap]
    simp [rho, Complex.norm_exp]

/-- The change of angles is smooth off the axes. -/
theorem contMDiffAt_angleMap {x : S3} (hz : zS x ≠ 0) (hw : wS x ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (angleMap a b α β) x := by
  obtain ⟨t, u, θ, rfl⟩ := exists_exp_of_ne hz hw
  exact Manifold3.contMDiffAt_surgeryMap (tube 0) _ _ _ _ 0 (t, (u : ℂ) + (θ : ℂ) * Complex.I)

/-- The change of angles preserves orientation off the axes. -/
theorem preservesAt_angleMap (he : α * b + β * a + 1 = a * b) {x : S3} (hz : zS x ≠ 0)
    (hw : wS x ≠ 0) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
      (angleMap a b α β) x := by
  obtain ⟨t, u, θ, rfl⟩ := exists_exp_of_ne hz hw
  exact Manifold3.preservesAt_surgeryMap (tube 0) (fun i => preserves_sphereOrientation 0 i)
    (fun i => by rw [det_angleMap he i]; exact one_pos) 0 (t, (u : ℂ) + (θ : ℂ) * Complex.I)

/-- The twist along the great circle is smooth off the circle. -/
theorem contMDiffAt_unknotTwist {x : S3} (hx : x ∈ greatCircle.complement) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ unknotTwist x := by
  refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : greatCircle.complement))).1 ?_
  rw [unknotTwist_comp_coe]
  exact (contMDiff_twistMap (-1)).contMDiffAt

/-- The twist along the great circle preserves orientation off the circle. -/
theorem preservesAt_unknotTwist {x : S3} (hx : x ∈ greatCircle.complement) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) unknotTwist x := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
    ((Manifold.sphereOrientation 3).restrictOpens_preserves greatCircle.complement ⟨x, hx⟩) ?_
    ((contMDiffAt_unknotTwist hx).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [show (unknotTwist ∘ Subtype.val : greatCircle.complement → S3) = twistMap (-1) from
    funext unknotTwist_coe]
  exact twistMap_preserves (-1) _ ⟨x, hx⟩

/-- The rotation after the twist. -/
def straighten (x : S3) : S3 := tilt (unknotTwist x)

/-- Straightening after unwinding is the rotation. -/
theorem straighten_unwind {x : S3} (hx : x ∈ greatCircle.complement) :
    straighten (unwind x) = tilt x :=
  congrArg tilt (unknotTwist_unwind hx)

/-- Straightening carries the torus around the first axis to a thin tube. -/
theorem straighten_torusA (x : ℝ × ℂ) : straighten (torusA x) = thinTube 1 0 x := by
  rw [torusA, straighten_unwind (untilt_thinTube_mem x), tilt_untilt]

/-- Straightening carries the torus around the second axis to the exchanged thin tube. -/
theorem straighten_torusB (x : ℝ × ℂ) : straighten (torusB x) = swap (thinTube 1 0 x) := by
  rw [torusB, straighten_unwind (untilt_swap_thinTube_mem x), tilt_untilt]

/-- The surgery map. -/
def baseMap (a b α β : ℤ) (x : S3) : S3 := angleMap a b α β (straighten x)

/-- A point misses the base link without the leaf when it misses the circle and, straightened, both
axes. -/
theorem mem_complement_base_iff (x : S3) :
    x ∈ (baseLink.sublink (skipOne 2)).complement ↔
      x ∈ greatCircle.complement ∧ zS (straighten x) ≠ 0 ∧ wS (straighten x) ≠ 0 := by
  rw [Link.mem_complement, Link.mem_complement]
  constructor
  · intro h
    have h0 : ∀ (i : Fin 1) (t : ℝ), greatCircle i t ≠ x := fun i t e =>
      h 0 t ((baseLink_zero t).trans e)
    have hx : x ∈ greatCircle.complement := (Link.mem_complement _ _).2 h0
    refine ⟨h0, fun hz => h 1 ((zS (swap (straighten x))).arg) ?_,
      fun hw => h 2 ((zS (straighten x)).arg) ?_⟩
    · set s := (zS (swap (straighten x))).arg
      have e : swap (straighten x) = tubeMap 0 (s, 0) :=
        eq_tubeMap_of_wS_eq_zero (by rw [wS_swap]; exact hz)
      change torusB (s, 0) = x
      rw [torusB, thinTube_apply, thin, radialShrink_zero, tubeMap_zero, ← e, swap_swap,
        straighten, untilt_tilt, unwind_unknotTwist hx]
    · set s := (zS (straighten x)).arg
      have e : straighten x = tubeMap 0 (s, 0) := eq_tubeMap_of_wS_eq_zero hw
      change torusA (s, 0) = x
      rw [torusA, thinTube_apply, thin, radialShrink_zero, tubeMap_zero, ← e,
        straighten, untilt_tilt, unwind_unknotTwist hx]
  · rintro ⟨h0, hz, hw⟩ i t e
    fin_cases i
    · exact h0 0 t ((baseLink_zero t).symm.trans e)
    · apply hz
      rw [show x = torusB (t, 0) from e.symm, straighten_torusB, zS_swap, thinTube_apply, thin,
        radialShrink_zero, wS_tubeMap_core]
    · apply hw
      rw [show x = torusA (t, 0) from e.symm, straighten_torusA, thinTube_apply, thin,
        radialShrink_zero, wS_tubeMap_core]

/-- The new solid tori. -/
def newTori (a b α β : ℤ) : Fin 3 → ℝ × ℂ → S3 :=
  ![fun x => angleMap a b α β (tilt ((thinTube 0).rev 0 x)), fun x => swap (thinTube 0 0 x),
    thinTube 0 0]

/-- A tilted point of the thin tube has coordinates of comparable size. -/
theorem norm_tilt_thinTube (t : ℝ) (w : ℂ) :
    1 / 8 * ‖zS (tilt (thinTube 0 0 (t, w)))‖ ≤ ‖wS (tilt (thinTube 0 0 (t, w)))‖ ∧
      1 / 8 * ‖wS (tilt (thinTube 0 0 (t, w)))‖ ≤ ‖zS (tilt (thinTube 0 0 (t, w)))‖ ∧
      0 < ‖zS (tilt (thinTube 0 0 (t, w)))‖ ∧ 0 < ‖wS (tilt (thinTube 0 0 (t, w)))‖ := by
  rw [thinTube_apply, zS_tilt, wS_tilt, zS_tubeMap, wS_tubeMap]
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
  set r := (rho ((t, thin w) : ℝ × ℂ))⁻¹
  have hr : 0 < r := inv_pos.2 (rho_pos _)
  set e := Complex.exp (t * Complex.I) with hedef
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  set η := thin w
  have hη := norm_thin_lt w
  rw [show (r : ℂ) * e + (r : ℂ) * η / 2 = r * (e + η / 2) by ring,
    show -((r : ℂ) * e) / 2 + (r : ℂ) * η = r * (η - e / 2) by ring]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg cos_tiltAngle_pos.le]
  have h1 := norm_add_le e (η / 2)
  have h2 := norm_sub_norm_le e (-(η / 2))
  have h3 := norm_sub_le η (e / 2)
  have h4 := norm_sub_norm_le (e / 2) η
  rw [sub_neg_eq_add, norm_neg] at h2
  rw [norm_sub_rev] at h4
  have hη2 : ‖η / 2‖ = ‖η‖ / 2 := by simp
  have he2 : ‖e / 2‖ = 1 / 2 := by simp [he]
  have hc := mul_pos cos_tiltAngle_pos hr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg η]

/-- The three new tori lie in three separate bands of the ratio of the coordinates. -/
theorem band_newTori (i : Fin 3) (x : ℝ × ℂ) :
    (i = 2 → ‖wS (newTori a b α β i x)‖ < 1 / 32 * ‖zS (newTori a b α β i x)‖) ∧
    (i = 1 → ‖zS (newTori a b α β i x)‖ < 1 / 32 * ‖wS (newTori a b α β i x)‖) ∧
    (i = 0 → 1 / 8 * ‖zS (newTori a b α β i x)‖ ≤ ‖wS (newTori a b α β i x)‖ ∧
      1 / 8 * ‖wS (newTori a b α β i x)‖ ≤ ‖zS (newTori a b α β i x)‖) := by
  have hband : ‖wS (thinTube 0 0 x)‖ < 1 / 32 * ‖zS (thinTube 0 0 x)‖ := by
    rw [thinTube_apply, norm_zS_tubeMap, norm_wS_tubeMap]
    have hr := inv_pos.2 (rho_pos ((x.1, thin x.2) : ℝ × ℂ))
    nlinarith [norm_thin_lt x.2]
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact hband
  · change ‖zS (swap _)‖ < 1 / 32 * ‖wS (swap _)‖
    rw [zS_swap, wS_swap]
    exact hband
  · change 1 / 8 * ‖zS (angleMap a b α β _)‖ ≤ ‖wS (angleMap a b α β _)‖ ∧
      1 / 8 * ‖wS (angleMap a b α β _)‖ ≤ ‖zS (angleMap a b α β _)‖
    simp only [(norm_angleMap _).1, (norm_angleMap _).2]
    obtain ⟨t, w⟩ := x
    rw [Tube.rev_apply]
    exact ⟨(norm_tilt_thinTube _ _).1, (norm_tilt_thinTube _ _).2.1⟩

/-- The new tori are smooth and preserve orientation. -/
theorem contMDiff_preserves_newTori (he : α * b + β * a + 1 = a * b) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (newTori a b α β i) ∧
      solidOrientation.Preserves (Manifold.sphereOrientation 3) (newTori a b α β i) := by
  fin_cases i
  · set f : ℝ × ℂ → S3 := fun x => tilt ((thinTube 0).rev 0 x)
    have hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f :=
      (contMDiff_sphereEquiv _).comp ((thinTube 0).rev.contMDiff_self 0)
    have hn : ∀ x, zS (f x) ≠ 0 ∧ wS (f x) ≠ 0 := by
      rintro ⟨t, w⟩
      simp only [f, Tube.rev_apply]
      exact ⟨norm_pos_iff.1 (norm_tilt_thinTube _ _).2.2.1,
        norm_pos_iff.1 (norm_tilt_thinTube _ _).2.2.2⟩
    refine ⟨fun x => (contMDiffAt_angleMap (hn x).1 (hn x).2).comp x (hf x), fun x => ?_⟩
    refine (preservesAt_angleMap he (hn x).1 (hn x).2).comp (g := angleMap a b α β) (f := f) ?_
      ((contMDiffAt_angleMap (hn x).1 (hn x).2).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    exact (preserves_tilt _).comp (g := tilt) (f := (thinTube 0).rev 0)
      (Tube.rev_preserves (preservesOrientation_thinTube 0 0) x)
      ((contMDiff_sphereEquiv _).mdifferentiableAt (by simp))
      (((thinTube 0).rev.contMDiff_self 0).mdifferentiableAt (by simp))
  · refine ⟨(contMDiff_sphereEquiv _).comp (contMDiff_thinTube 0), fun x => ?_⟩
    exact (preserves_swap _).comp (g := swap) (f := thinTube 0 0)
      (preservesOrientation_thinTube 0 0 x) ((contMDiff_sphereEquiv _).mdifferentiableAt (by simp))
      ((contMDiff_thinTube 0).mdifferentiableAt (by simp))
  · exact ⟨contMDiff_thinTube 0, preservesOrientation_thinTube 0 0⟩

/-- The new tori are disjoint and injective up to the period. -/
theorem newTori_injective (he : α * b + β * a + 1 = a * b) (i j : Fin 3) (s t : ℝ) (w w' : ℂ)
    (h : newTori a b α β i (s, w) = newTori a b α β j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rcases eq_or_ne i j with rfl | hij
  · refine ⟨rfl, ?_⟩
    fin_cases i
    · exact ((thinTube 0).rev.injective (congrArg untilt (angleMap_injective he h) |>.trans
        (untilt_tilt _) |> (untilt_tilt _).symm.trans)).2
    · exact thinTube_injective 0 ((swap_swap _).symm.trans ((congrArg swap h).trans (swap_swap _)))
    · exact thinTube_injective 0 h
  · exfalso
    obtain ⟨a2, a1, a0⟩ := band_newTori (a := a) (b := b) (α := α) (β := β) i (s, w)
    obtain ⟨b2, b1, b0⟩ := band_newTori (a := a) (b := b) (α := α) (β := β) j (t, w')
    rw [h] at a2 a1 a0
    have hz := norm_nonneg (zS (newTori a b α β j (t, w')))
    have hw := norm_nonneg (wS (newTori a b α β j (t, w')))
    have hc : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
    rcases hc i with rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl <;>
      first
      | exact hij rfl
      | (have := a1 rfl; have := b2 rfl; linarith)
      | (have := a2 rfl; have := b1 rfl; linarith)
      | (obtain ⟨_, _⟩ := a0 rfl; have := b1 rfl; linarith)
      | (obtain ⟨_, _⟩ := a0 rfl; have := b2 rfl; linarith)
      | (obtain ⟨_, _⟩ := b0 rfl; have := a1 rfl; linarith)
      | (obtain ⟨_, _⟩ := b0 rfl; have := a2 rfl; linarith)

/-- The numerators on the components. -/
def baseP (a b : ℤ) (i : ℕ) : ℤ := if i = 2 then a else if i = 3 then b else 0

/-- The denominators on the components. -/
def baseQ (α β : ℤ) (i : ℕ) : ℤ := if i = 2 then -α else if i = 3 then -β else 1

/-- The gluing rule. -/
theorem baseMap_baseTori (he : α * b + β * a + 1 = a * b) (i : Fin 3) (t u θ : ℝ) :
    baseMap a b α β (baseTube (skipOne 2 i)
      ((baseQ α β (skipOne 2 i) : ℝ) * θ + (((![-1, b - β, a - α] : Fin 3 → ℤ) i : ℤ) : ℝ) * t,
        Complex.exp ((u : ℂ) + (((baseP a b (skipOne 2 i) : ℝ) * θ +
          (((![-1, -b, -a] : Fin 3 → ℤ) i : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
      newTori a b α β i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  obtain ⟨ρ, hρ⟩ := exists_thin_exp u
  have he' : (α : ℝ) * b + (β : ℝ) * a + 1 = (a : ℝ) * b := by exact_mod_cast he
  fin_cases i
  · change angleMap a b α β (tilt (unknotTwist (thinTube (-1) 0 _))) =
      angleMap a b α β (tilt ((thinTube 0).rev 0 (t, Complex.exp _)))
    refine congrArg (fun y => angleMap a b α β (tilt y)) ?_
    rw [Tube.rev_apply, ← Complex.exp_conj, thinTube_apply, thinTube_apply]
    have e : starRingEnd ℂ ((u : ℂ) + (θ : ℂ) * Complex.I) =
        (u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by simp
    simp only [e, hρ]
    refine Eq.trans (congrArg unknotTwist (congrArg (tubeMap (-1)) ?_)) (unknotTwist_tube (-t) ρ (-θ))
    simp [baseP, baseQ, skipOne_val, ← sub_eq_add_neg]
  · change angleMap a b α β (straighten (torusB _)) = swap (thinTube 0 0 (t, Complex.exp _))
    rw [straighten_torusB, thinTube_apply, thinTube_apply]
    simp only [hρ]
    rw [tubeMap_one_exp, swap_tubeMap_exp, swap_tubeMap_exp, angleMap_exp]
    refine congrArg (tubeMap 0) ?_
    simp only [baseP, baseQ, skipOne_val]
    refine Prod.ext ?_ ?_
    · simp
      linear_combination -θ * he'
    · simp
      refine congrArg Complex.exp ?_
      refine congrArg₂ (· + ·) rfl (congrArg (· * Complex.I) ?_)
      have he'' : (α : ℂ) * b + (β : ℂ) * a + 1 = (a : ℂ) * b := by exact_mod_cast he
      linear_combination -(t : ℂ) * he''
  · change angleMap a b α β (straighten (torusA _)) = thinTube 0 0 (t, Complex.exp _)
    rw [straighten_torusA, thinTube_apply, thinTube_apply]
    simp only [hρ]
    rw [tubeMap_one_exp, angleMap_exp]
    refine congrArg (tubeMap 0) ?_
    simp only [baseP, baseQ, skipOne_val]
    refine Prod.ext ?_ ?_
    · simp
      linear_combination -t * he'
    · simp
      refine congrArg Complex.exp ?_
      refine congrArg₂ (· + ·) rfl (congrArg (· * Complex.I) ?_)
      have he'' : (α : ℂ) * b + (β : ℂ) * a + 1 = (a : ℂ) * b := by exact_mod_cast he
      linear_combination -(θ : ℂ) * he''

/-- The base map is the surgery map of the base link without the leaf. -/
theorem isSurgeryMap_baseMap (he : α * b + β * a + 1 = a * b) :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (baseTube.sublink (skipOne 2))
      (fun i => baseP a b (skipOne 2 i).val) (fun i => baseQ α β (skipOne 2 i).val)
      (Manifold.sphereOrientation 3) (baseMap a b α β) := by
  have hU := fun x : S3 => (mem_complement_base_iff x).1
  have htilt : ContMDiff (𝓡 3) (𝓡 3) ∞ tilt := contMDiff_sphereEquiv _
  have hst : ∀ x ∈ greatCircle.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ straighten x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) straighten x :=
    fun x hx => ⟨(htilt _).comp x (contMDiffAt_unknotTwist hx),
      (preserves_tilt _).comp (g := tilt) (f := unknotTwist) (preservesAt_unknotTwist hx)
        (htilt.mdifferentiableAt (by simp))
        ((contMDiffAt_unknotTwist hx).mdifferentiableAt (by simp))⟩
  obtain ⟨hemb, hsm, hor⟩ := Manifold3.isOpenEmbedding_of_preservesAt
    (oY := Manifold.sphereOrientation 3) (oM := Manifold.sphereOrientation 3)
    (U := (baseLink.sublink (skipOne 2)).complement) (f := baseMap a b α β)
    (fun x hx => (contMDiffAt_angleMap (hU x hx).2.1 (hU x hx).2.2).comp x (hst x (hU x hx).1).1)
    (fun x hx => (preservesAt_angleMap he (hU x hx).2.1 (hU x hx).2.2).comp
      (g := angleMap a b α β) (f := straighten) (hst x (hU x hx).1).2
      ((contMDiffAt_angleMap (hU x hx).2.1 (hU x hx).2.2).mdifferentiableAt (by simp))
      ((hst x (hU x hx).1).1.mdifferentiableAt (by simp)))
    (fun x hx y hy e => by
      have e1 := congrArg untilt (angleMap_injective he e)
      rw [straighten, straighten, untilt_tilt, untilt_tilt] at e1
      rw [← unwind_unknotTwist (hU x hx).1, e1, unwind_unknotTwist (hU y hy).1])
  refine ⟨inferInstance, fun i => isTorusFamily_baseTori.preserves _, newTori a b α β,
    ![-1, -b, -a], ![-1, b - β, a - α], hemb, hsm, hor,
    fun i => (contMDiff_preserves_newTori he i).1, fun i => (contMDiff_preserves_newTori he i).2,
    eq_univ_of_forall fun x => ?_, fun i => ?_, fun i y t u θ hy => ?_, newTori_injective he,
    fun i t ht => ?_⟩
  · obtain ⟨y, rfl⟩ := angleMap_surjective he x
    by_cases hw : wS y = 0
    · refine Or.inr (mem_iUnion.2 ⟨2, ((zS y).arg, 0), ?_⟩)
      change thinTube 0 0 _ = _
      rw [angleMap_of_axis (Or.inr hw), thinTube_apply, thin, radialShrink_zero]
      exact (eq_tubeMap_of_wS_eq_zero hw).symm
    by_cases hz : zS y = 0
    · refine Or.inr (mem_iUnion.2 ⟨1, ((zS (swap y)).arg, 0), ?_⟩)
      change swap (thinTube 0 0 _) = _
      rw [angleMap_of_axis (Or.inl hz), thinTube_apply, thin, radialShrink_zero,
        ← eq_tubeMap_of_wS_eq_zero (by rw [wS_swap]; exact hz), swap_swap]
    by_cases hv : wS (untilt y) = 0
    · refine Or.inr (mem_iUnion.2 ⟨0, (-(zS (untilt y)).arg, 0), ?_⟩)
      change angleMap a b α β (tilt ((thinTube 0).rev 0 _)) = _
      rw [Tube.rev_apply, map_zero, neg_neg, thinTube_apply, thin, radialShrink_zero,
        ← eq_tubeMap_of_wS_eq_zero hv, tilt_untilt]
    have hm := (mem_complement_greatCircle _).2 hv
    have hs : straighten (unwind (untilt y)) = y := by rw [straighten_unwind hm, tilt_untilt]
    refine Or.inl ⟨⟨unwind (untilt y), (mem_complement_base_iff _).2
      ⟨unwind_mem_complement hm, by rwa [hs], by rwa [hs]⟩⟩, ?_⟩
    change angleMap a b α β (straighten _) = _
    rw [hs]
  · fin_cases i <;> simp [baseP, baseQ, skipOne_val] <;> linear_combination -he
  · rw [hy]
    exact baseMap_baseTori he i t u θ
  · obtain ⟨⟨y, hy⟩, hyt⟩ := ht
    change angleMap a b α β (straighten y) = _ at hyt
    have hn := norm_angleMap (a := a) (b := b) (α := α) (β := β) (straighten y)
    rw [hyt] at hn
    obtain ⟨hg, hz, hw⟩ := hU y hy
    fin_cases i
    · have e1 := congrArg untilt (angleMap_injective he hyt)
      rw [straighten, untilt_tilt, untilt_tilt] at e1
      have h0 := (mem_complement_greatCircle _).1 (unknotTwist_mem_complement hg)
      refine h0 ?_
      change wS (unknotTwist y) = 0
      rw [e1, Tube.rev_apply, map_zero, thinTube_apply, thin, radialShrink_zero, wS_tubeMap_core]
    · refine hz (norm_eq_zero.1 ?_)
      rw [← hn.1]
      change ‖zS (swap (thinTube 0 0 _))‖ = 0
      rw [zS_swap, thinTube_apply, thin, radialShrink_zero, wS_tubeMap_core, norm_zero]
    · refine hw (norm_eq_zero.1 ?_)
      rw [← hn.2]
      change ‖wS (thinTube 0 0 _)‖ = 0
      rw [thinTube_apply, thin, radialShrink_zero, wS_tubeMap_core, norm_zero]

/-- The weights of the components. -/
def baseW (i : ℕ) : ℤ := if i = 0 then -1 else 0

/-- The squeeze sends one to a small positive number. -/
theorem thin_one : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 32 ∧ thin 1 = (ε : ℂ) := by
  refine ⟨(√(1 + 1024 * 1))⁻¹, by positivity, ?_, by simp [thin, radialShrink, Complex.real_smul]⟩
  have h := norm_thin_lt 1
  rw [thin, radialShrink, map_one, Complex.real_smul, norm_mul, Complex.norm_real, norm_one,
    mul_one, Real.norm_of_nonneg (by positivity)] at h
  exact h

/-- The great circle of the base tube has framing minus one. -/
theorem sphereLinkingNumber_corePair_zero :
    (baseTube.corePair 0).sphereLinkingNumber 0 1 = -1 := by
  have e : baseTube.corePair 0 = (thinTube (-1)).corePair 0 := Link.ext fun _ _ => rfl
  rw [e, thinTube, Tube.sphereLinkingNumber_corePair_squash, sphereLinkingNumber_corePair_tube]

/-- The component `2` of the base tube has framing zero. -/
theorem sphereLinkingNumber_corePair_two :
    (baseTube.corePair 2).sphereLinkingNumber 0 1 = 0 := by
  rw [Link.sphereLinkingNumber_symm]
  refine Link.sphereLinkingNumber_eq_zero_of_disc _ 1 0
    (d := fun w => tube 0 0 (Real.pi, 2 * w))
    (((tube 0).contMDiff_self 0).comp
      (contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff)
    (fun t => by rw [Tube.corePair_zero, baseLink_two]; rfl) fun w hw ⟨s, hs⟩ => ?_
  obtain ⟨ε, hε, hε', hthin⟩ := thin_one
  rw [Tube.corePair_one] at hs
  change torusB (s, 1) = tubeMap 0 _ at hs
  have h1 := norm_zS_tubeMap 0 (Real.pi, 2 * w)
  have h2 := norm_wS_tubeMap 0 (Real.pi, 2 * w)
  rw [← hs, torusB, (norm_unwind (untilt_swap_thinTube_mem _)).1, thinTube_apply, hthin,
    zS_untilt_swap_tubeMap, norm_scaled] at h1
  rw [← hs, torusB, (norm_unwind (untilt_swap_thinTube_mem _)).2, thinTube_apply, hthin,
    wS_untilt_swap_tubeMap, norm_scaled, ← h1] at h2
  have n1 : ‖(ε : ℂ) - 1 / 2‖ = 1 / 2 - ε := by
    rw [show (ε : ℂ) - 1 / 2 = ((ε - 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have n2 : ‖(ε : ℂ) / 2 + 1‖ = ε / 2 + 1 := by
    rw [show (ε : ℂ) / 2 + 1 = ((ε / 2 + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [n1, n2] at h2
  rw [norm_mul, Complex.norm_ofNat] at h2
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have hs' := tiltScale_pos (s, (ε : ℂ))
  nlinarith [mul_le_mul_of_nonneg_left hw' (mul_nonneg hs'.le (by linarith : 0 ≤ 1 / 2 - ε))]

/-- The component `3` of the base tube has framing zero. -/
theorem sphereLinkingNumber_corePair_three :
    (baseTube.corePair 3).sphereLinkingNumber 0 1 = 0 := by
  rw [Link.sphereLinkingNumber_symm]
  refine Link.sphereLinkingNumber_eq_zero_of_disc _ 1 0
    (d := fun w => tube 0 0 (0, w / 2))
    (((tube 0).contMDiff_self 0).comp
      (contDiff_const.prodMk (contDiff_id.div_const _)).contMDiff)
    (fun t => by rw [Tube.corePair_zero, baseLink_three]; rfl) fun w hw ⟨s, hs⟩ => ?_
  obtain ⟨ε, hε, hε', hthin⟩ := thin_one
  rw [Tube.corePair_one] at hs
  change torusA (s, 1) = tubeMap 0 _ at hs
  have h1 := norm_zS_tubeMap 0 (0, w / 2)
  have h2 := norm_wS_tubeMap 0 (0, w / 2)
  rw [← hs, torusA, (norm_unwind (untilt_thinTube_mem _)).1, thinTube_apply, hthin,
    zS_untilt_tubeMap, norm_scaled] at h1
  rw [← hs, torusA, (norm_unwind (untilt_thinTube_mem _)).2, thinTube_apply, hthin,
    wS_untilt_tubeMap, norm_scaled, ← h1] at h2
  have n1 : ‖1 - (ε : ℂ) / 2‖ = 1 - ε / 2 := by
    rw [show 1 - (ε : ℂ) / 2 = ((1 - ε / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have n2 : ‖1 / 2 + (ε : ℂ)‖ = 1 / 2 + ε := by
    rw [show 1 / 2 + (ε : ℂ) = ((1 / 2 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [n1, n2] at h2
  rw [norm_div, Complex.norm_ofNat] at h2
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have hs' := tiltScale_pos (s, (ε : ℂ))
  nlinarith [mul_le_mul_of_nonneg_left hw' (mul_nonneg hs'.le (by linarith : 0 ≤ 1 - ε / 2))]

/-- **The first stage.** -/
theorem isStage_base (he : α * b + β * a + 1 = a * b) :
    IsStage (n := 2) baseTube (fun _ => 0) baseW (baseP a b) (baseQ α β) (baseMap a b α β) where
  tree := isMeridianTree_baseLink
  par_ne_one _ := zero_ne_one
  orient := isTorusFamily_baseTori.preserves
  framing i hi := by
    fin_cases i
    · exact sphereLinkingNumber_corePair_zero
    · exact absurd rfl hi
    · exact sphereLinkingNumber_corePair_two
    · exact sphereLinkingNumber_corePair_three
  surgery := isSurgeryMap_baseMap he

/-- The leaf goes onto the torus knot. -/
theorem image_leaf (h : Int.gcd a b = 1) :
    baseMap a b α β '' range (baseLink 1) = range (Knot.torusKnot a b h 0) := by
  rw [← range_comp]
  refine congrArg range (funext fun t => Subtype.ext ?_)
  have hs : straighten (baseLink 1 t) = tubeMap 0 (t, Complex.exp ((0 : ℝ) + (t : ℂ) * Complex.I)) := by
    set p : ℝ × ℂ := (0, 3 * Complex.exp (t * Complex.I))
    have hr := inv_pos.2 (rho_pos p)
    have hw : wS (tubeMap 0 p) ≠ 0 := by
      rw [wS_tubeMap]
      exact mul_ne_zero (by exact_mod_cast hr.ne') (by simp [p])
    rw [baseLink_one, straighten]
    have hph : phase (wS (tubeMap 0 p)) = Complex.exp (t * Complex.I) := by
      rw [wS_tubeMap, phase_real_mul hr]
      simp [p, phase, Complex.norm_exp_ofReal_mul_I]
    refine eq_tubeMap_of_coords (mul_pos (mul_pos cos_tiltAngle_pos hr) (by norm_num : (0 : ℝ) < 5 / 2))
      ?_ ?_
    · rw [zS_tilt, zS_unknotTwist hw, wS_unknotTwist hw, hph, zS_tubeMap, wS_tubeMap]
      simp [p]
      ring
    · rw [wS_tilt, zS_unknotTwist hw, wS_unknotTwist hw, hph, zS_tubeMap, wS_tubeMap]
      simp [p]
      ring
  change ((baseMap a b α β (baseLink 1 t) : S3) : EuclideanSpace ℝ (Fin 4)) = _
  rw [baseMap, hs, angleMap_exp]
  have hv : ((β : ℝ) * t + ((b : ℝ) - β) * t, Complex.exp (((0 : ℝ) : ℂ) +
      ((((a : ℝ) - α) * t + (α : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      ((b : ℝ) * t, Complex.exp ((((a : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    refine Prod.ext (by ring) (congrArg Complex.exp ?_)
    push_cast
    ring
  rw [hv]
  refine (coe_tube_zero_torus a b t).trans ?_
  change _ = torusCurve a b 0 t
  simp [torusCurve, h]

end Plumbing.TorusModel

end
