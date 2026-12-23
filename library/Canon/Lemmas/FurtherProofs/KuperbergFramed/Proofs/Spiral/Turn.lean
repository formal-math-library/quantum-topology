/-
The number of a full turn across a disc in either sense.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.DiscTwist

/-!
# Turns in both senses

A mirror image exchanges the two senses of a turn about a direction, and it is a rotation followed
by the inversion at the origin.  So a turn in the opposite sense has the opposite number.

## Main results

* `FurtherProofs.KuperbergFramed.HasLocalNumber.conj`: conjugation by a constant quaternion does
  not change the number.
* `FurtherProofs.KuperbergFramed.hasLocalNumber_signed_turn`: the number of a turn.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The third imaginary unit is joined to one by unit quaternions. -/
def axisPath (t : ℝ) : ℍ[ℝ] :=
  (Real.cos (Real.pi / 2 * t) : ℍ[ℝ]) + imag (Real.sin (Real.pi / 2 * t) •
    EuclideanSpace.single 2 1)

/-- The path consists of unit quaternions. -/
theorem axisPath_mul_star (t : ℝ) : axisPath t * star (axisPath t) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_def']
  ext <;> simp [axisPath]

/-- The path is continuous. -/
theorem continuous_axisPath : Continuous axisPath := by
  unfold axisPath
  have h := contDiff_coe.continuous
  have h' := contDiff_imag.continuous
  fun_prop

/-- **Conjugation by the third imaginary unit** does not change the number of a quaternion map. -/
theorem HasLocalNumber.conj {q : VecThree → ℍ[ℝ]} {K : Set VecThree} {c : ℝ} (hq : Continuous q)
    (h0 : ∀ x, q x ≠ 0) (hK : IsCompact K) (h1 : ∀ x ∉ K, q x = 1)
    (h : HasLocalNumber (fun x => rotor (q x)) c) :
    HasLocalNumber (fun x => rotor (axisPath 1 * q x * star (axisPath 1))) c := by
  have hne : ∀ t, axisPath t ≠ 0 := fun t h2 => by
    have := axisPath_mul_star t
    rw [h2, zero_mul] at this
    exact zero_ne_one this
  have hp := continuous_axisPath
  refine h.congr ⟨fun z => rotor (axisPath z.1 * q z.2 * star (axisPath z.1)), K, hK, subset_univ K,
    continuous_rotor.comp (by fun_prop), fun z => det_rotor_pos (mul_ne_zero (mul_ne_zero (hne _)
      (h0 _)) (star_ne_zero.2 (hne _))), fun t x hx => ?_, fun x => ?_, fun x => rfl⟩
  · simp only [h1 x hx, mul_one, axisPath_mul_star, rotor_one]
  · have hi : imag 0 = 0 := by ext <;> simp
    simp [axisPath, hi]

/-- The mirror image of a vector. -/
def mirror (u : VecThree) : VecThree := !₂[u 0, u 1, -u 2]

/-- Mirror images depend continuously on the vector. -/
theorem continuous_mirror : Continuous mirror := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- Mirror images have the same length. -/
theorem norm_mirror (u : VecThree) : ‖mirror u‖ = ‖u‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, mirror]

/-- The last two coordinates of the mirror image. -/
theorem lastTwo_mirror (u : VecThree) : lastTwo (mirror u) = conj (lastTwo u) := by
  apply Complex.ext <;> simp [lastTwo, mirror]

/-- **The turn in the opposite sense** is conjugate to the turn about the mirror image. -/
theorem screw_neg_eq (a : ℝ) (u : VecThree) :
    screw (-a) u = axisPath 1 * screw a (mirror u) * star (axisPath 1) := by
  ext <;> simp [screw, axisPath, mirror] <;> ring

/-- **The number of a full turn across a disc** in either sense. -/
theorem hasLocalNumber_signed_turn {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {a : ℝ → ℝ}
    {u : VecThree → VecThree} {R : ℝ} {w : ℤ} (ha : Continuous a) (ha0 : ∀ s ≤ -1, a s = 0)
    (ha1 : ∀ s, 1 ≤ s → a s = Real.pi) (hu : Continuous u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hin : ∀ x, ‖planeCoord x‖ ≤ 1 → u x 0 ≠ -1) (hout : ∀ x, 1 ≤ ‖planeCoord x‖ → u x 0 ≠ 1)
    (hR : 2 ≤ R) (hfar : ∀ x, R ≤ ‖planeCoord x‖ → u x = -EuclideanSpace.single 0 1)
    (hw : HasWinding (fun z => lastTwo (u (planePoint z))) w) :
    HasLocalNumber (fun x => rotor (screw (σ * a (x 2)) (u x))) (4 * (σ * w)) := by
  obtain ⟨g, hg, hgw⟩ := hw
  rcases hσ with rfl | rfl
  · simpa using hasLocalNumber_turn ha ha0 ha1 hu hu1 hin hout hR hfar hg hgw
  · have h1 := hasLocalNumber_turn (u := fun x => mirror (u x)) (g := fun z => -g z) (w := -w) ha
      ha0 ha1 (continuous_mirror.comp hu) (fun x => (norm_mirror _).trans (hu1 x)) hin hout hR
      (fun x hx => by
        rw [hfar x hx]
        ext i
        fin_cases i <;> simp [mirror]) hg.neg fun z hz => by
        have h2 := congrArg (starRingEnd ℂ) (hgw z hz)
        have h3 : conj z = z⁻¹ := by
          rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
          simp
        rw [lastTwo_mirror, RCLike.norm_conj]
        refine h2.trans ?_
        rw [map_mul, map_mul, map_zpow₀, h3, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [planePoint_apply]
    have hq : Continuous fun x : VecThree => screw (a (x 2)) (mirror (u x)) :=
      continuous_screw (ha.comp (by fun_prop)) (continuous_mirror.comp hu)
    have h4 := h1.conj hq (fun x h0 => ?_) (isCompact_closedBall (0 : VecThree) (R + 1))
      (fun x hx => ?_)
    · simpa [screw_neg_eq] using h4
    · have h5 := normSq_screw ((norm_mirror (u x)).trans (hu1 x)) (a (x 2))
      rw [h0, map_zero] at h5
      exact zero_ne_one h5
    · exact screw_eq_one_of_notMem (u := fun x => mirror (u x)) (zero_le_two.trans hR) ha0 ha1
        (fun x hx => by
        rw [hfar x hx]
        ext i
        fin_cases i <;> simp [mirror]) hx

end FurtherProofs.KuperbergFramed

end
