/-
Rotations which make a full turn across a surface, as sections of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Rotor
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath

/-!
# Sections over a collar

Let a surface lie in `Y` with a collar, and let `ξ` be a smooth section of imaginary unit
quaternions over the surface.  Across the collar the rotations about the axis `ξ` make a full turn.
Their unit quaternions are a smooth section over the collar, which runs from `1` to `-1`.

## Main results

* `FurtherProofs.Orbifold.Join.norm_collarRotor`: unit quaternions.
* `FurtherProofs.Orbifold.Join.collarRotor_eq_one`,
  `FurtherProofs.Orbifold.Join.collarRotor_eq_neg_one`: the two sides of the surface.
* `FurtherProofs.Orbifold.Join.isSmoothAt_rotor`,
  `FurtherProofs.Orbifold.Join.isSmoothAt_collarRotor`: **smoothness**.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.Join

private theorem rotor_eq (t : ℝ) (ξ : ℍ[ℝ]) :
    rotor t ξ = Real.cos (π * t) • 1 + Real.sin (π * t) • ξ := by
  ext <;> simp [rotor]

/-- The rest of the turn is a turn about the opposite axis. -/
theorem rotor_one_sub (t : ℝ) (ξ : ℍ[ℝ]) : rotor (1 - t) ξ = -rotor t (-ξ) := by
  rw [rotor, rotor, mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub]
  simp
  abel

theorem norm_rotor {ξ : ℍ[ℝ]} (h : ‖ξ‖ = 1 ∧ ξ.re = 0) (t : ℝ) : ‖rotor t ξ‖ = 1 := by
  have h1 : Quaternion.normSq ξ = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, h.1, one_mul]
  have h2 : Quaternion.normSq (rotor t ξ) = 1 := by
    rw [Quaternion.normSq_def'] at h1 ⊢
    simp only [rotor_eq, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, h.2,
      Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_one, Quaternion.imJ_add,
      Quaternion.imJ_smul, Quaternion.imJ_one, Quaternion.imK_add, Quaternion.imK_smul,
      Quaternion.imK_one, smul_eq_mul] at h1 ⊢
    linear_combination Real.sin_sq_add_cos_sq (π * t) + Real.sin (π * t) ^ 2 * h1
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg (rotor t ξ)]

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
  {w : OpenPartialHomeomorph (ℝ × S) Y} {ξ : S → ℍ[ℝ]}

theorem norm_collarRotor (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (y : Y) :
    ‖collarRotor w ξ y‖ = 1 := by
  rw [collarRotor]
  split_ifs
  exacts [norm_rotor (h1 _) _, norm_one]

section

variable {p : ℝ × S} (hp : p ∈ w.source)
include hp

theorem collarRotor_apply :
    collarRotor w ξ (w p) = rotor (Real.smoothTransition ((p.1 + 1) / 2)) (ξ p.2) := by
  rw [collarRotor, if_pos (w.map_source hp), w.left_inv hp]

/-- **On the first side** of the surface the rotation has not begun. -/
theorem collarRotor_eq_one (h : p.1 ≤ -1) : collarRotor w ξ (w p) = 1 := by
  rw [collarRotor_apply hp, Real.smoothTransition.zero_of_nonpos (by linarith), rotor_eq]
  simp

/-- **On the second side** of the surface the turn is full. -/
theorem collarRotor_eq_neg_one (h : 1 ≤ p.1) : collarRotor w ξ (w p) = -1 := by
  rw [collarRotor_apply hp, Real.smoothTransition.one_of_one_le (by linarith), rotor_eq]
  simp

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y]

/-- Rotations about smooth sections are smooth. -/
theorem isSmoothAt_rotor {n : ℕ} {T : MetricFrame I Y n} {F : QuaternionBundle T} {θ : Y → ℝ}
    {η : Y → ℍ[ℝ]} {y : Y} (hθ : IsSmoothFunctionAt I θ y) (hη : F.IsSmoothAt η y) :
    F.IsSmoothAt (fun x => rotor (θ x) (η x)) y := by
  have h1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : IsSmoothFunctionAt I (fun x => φ (π * θ x)) y :=
    ContMDiffAt.comp (g := fun t => φ (π * t)) (f := θ ∘ OrbifoldSpace.proj) _
      (hφ.comp (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt hθ
  simp only [rotor_eq]
  exact (MetricBundle.IsSmoothAt.smul (h1 Real.contDiff_cos)
    (QuaternionBundle.isSmooth_one.isSmoothAt y)).add (.smul (h1 Real.contDiff_sin) hη)

variable [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {TS : MetricFrame I' S n} {G : QuaternionBundle TS} {F : QuaternionBundle T}

/-- **The rotations** across a collar are a smooth section over the collar. -/
theorem isSmoothAt_collarRotor (hw : G.cylinder.AgreesAlong F.toMetricBundle w)
    (hξ : G.IsSmooth ξ) {y : Y} (hy : y ∈ w.target) : F.IsSmoothAt (collarRotor w ξ) y := by
  have h1 : IsSmoothFunction (𝓘(ℝ, ℝ).prod I')
      fun p : ℝ × S => Real.smoothTransition ((p.1 + 1) / 2) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2)).contMDiff.comp contMDiff_fst
  rw [← w.right_inv hy, ← hw.isCovered.isSmoothAt_comp_iff (w.map_target hy)]
  refine (isSmoothAt_rotor (F := G.cylinder) (h1.isSmoothFunctionAt _)
    (hξ.comp_snd.isSmoothAt _)).congr_of_eventuallyEq ?_
  filter_upwards [w.open_source.mem_nhds (w.map_target hy)] with p hp using collarRotor_apply hp

end FurtherProofs.Orbifold.Join
