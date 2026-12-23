/-
Framed curves in a vector space, and framed links in the plane.
-/
import Canon.Published2.FramedCurve.Link
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Framed curves in a vector space

## Main results

* `Published2.FramedCurve.contMDiff_framedPoint_iff`: a family of framed points of a vector space is
  smooth if the points and the vectors are.
* `Published2.FramedCurve.isFramedLinkOn_plane`: closed curves in the plane with vectors along them
  that are linearly independent of the velocities.
* `Published2.FramedCurve.exists_int_of_cos_sin`: times at which the unit circle passes through one
  point.
-/

open scoped Manifold ContDiff
open Real

namespace Published2.FramedCurve

/-- A family of framed points of a vector space is smooth if the points and the vectors are. -/
theorem contMDiff_framedPoint_iff {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {c v : W → V} :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V).tangent ∞ (fun p ↦ (⟨c p, v p⟩ : TangentBundle 𝓘(ℝ, V) V)) ↔
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v := by
  simp only [ContMDiff, contDiff_iff_contDiffAt, ← forall_and]
  refine forall_congr' fun p ↦ ?_
  rw [Bundle.contMDiffAt_totalSpace]
  simp only [TangentSpace, trivializationAt_model_space_apply, contMDiffAt_iff_contDiffAt]

/-- Two times at which the unit circle passes through the same point differ by a period. -/
theorem exists_int_of_cos_sin {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, t - s = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj hc.symm hs.symm)
  exact ⟨k, by rw [hk, mul_comm]⟩

/-- Smooth closed curves in the plane with smooth vectors along them form a framed link over `K` if
at the parameters in `K` the velocity and the vector have a nonzero determinant and the points are
distinct. -/
theorem isFramedLinkOn_plane {ι : Type*} {T : ℝ} {K : Set (ι × ℝ)} {c v d : ι → ℝ → ℝ × ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hcT : ∀ i, Function.Periodic (c i) T) (hvT : ∀ i, Function.Periodic (v i) T)
    (hd : ∀ i t, HasDerivAt (c i) (d i t) t)
    (hdet : ∀ p ∈ K, (d p.1 p.2).1 * (v p.1 p.2).2 - (d p.1 p.2).2 * (v p.1 p.2).1 ≠ 0)
    (hinj : ∀ p ∈ K, ∀ q ∈ K, c p.1 p.2 = c q.1 q.2 → p.1 = q.1 ∧ ∃ k : ℤ, q.2 - p.2 = k * T) :
    IsFramedLinkOn 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) T (fun i t ↦ ⟨c i t, v i t⟩) K := by
  refine ⟨fun i t ↦ Bundle.TotalSpace.ext (hcT i t) (heq_of_eq (hvT i t)), fun p hp ↦
    ⟨(contMDiff_framedPoint_iff.2 ⟨hc p.1, hv p.1⟩) p.2, ?_⟩, hinj⟩
  have h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (c p.1) p.2 (1 : ℝ) : ℝ × ℝ) = d p.1 p.2 := by
    rw [mfderiv_eq_fderiv]
    exact (hd p.1 p.2).deriv
  have h2 : LinearIndependent ℝ ![d p.1 p.2, v p.1 p.2] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h3 : a * (d p.1 p.2).1 + b * (v p.1 p.2).1 = 0 := congrArg Prod.fst hab
    have h4 : a * (d p.1 p.2).2 + b * (v p.1 p.2).2 = 0 := congrArg Prod.snd hab
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right (hdet p hp)
      linear_combination (v p.1 p.2).2 * h3 - (v p.1 p.2).1 * h4
    · refine (mul_eq_zero.1 ?_).resolve_right (hdet p hp)
      linear_combination (d p.1 p.2).1 * h4 - (d p.1 p.2).2 * h3
  rw [← h1] at h2
  exact h2

end Published2.FramedCurve
