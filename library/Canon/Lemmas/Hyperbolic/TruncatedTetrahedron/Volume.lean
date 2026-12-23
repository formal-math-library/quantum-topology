/-
The volume of a truncated tetrahedron as a function of its angles.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Variation
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PieceSumZero
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The volume of a truncated tetrahedron

Along the segment from zero to the angles of a truncated tetrahedron both the volume and
`VolumeConjecture.sixjTotal` have derivative `-½ ∑ |aₖ| ℓₖ`, and both start at `8Λ(π/4)`, the
volume of the regular ideal octahedron; so they are equal.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.pieceSum_congr`: the piece sum does not depend on the
  ideal point.
* `UpperHalfSpace.TruncatedTetrahedron.volume_eq_sixjTotal`.
-/

noncomputable section

open Real Filter Set VolumeConjecture
open scoped Topology

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The piece sum does not depend on the ideal point. -/
theorem pieceSum_congr {α : Fin 6 → ℝ} {ν ν' : Fin 4 → ℝ} (h : IsHyperidealAngles α)
    (hα : ∀ k, α k ∈ Icc 0 π) (hν : IsIdealPoint α ν) (hν' : IsIdealPoint α ν') :
    pieceSum α ν = pieceSum α ν' := by
  obtain ⟨T, rfl⟩ := exists_angles_eq h hα
  rw [← T.volume_eq_pieceSum hν, T.volume_eq_pieceSum hν']

/-- Shrinking keeps hyperideal angles hyperideal. -/
theorem IsHyperidealAngles.smul {a : Fin 6 → ℝ} (h : IsHyperidealAngles a) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : IsHyperidealAngles (s • a) := by
  intro i j k hij hik hjk
  have hle : ∀ u, |s * u| ≤ |u| := fun u => by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg u) h1
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith [h i j k hij hik hjk, hle (a (edgeIndex i j)), hle (a (edgeIndex i k)),
    hle (a (edgeIndex j k))]

/-- **The volume of a truncated tetrahedron with dihedral angles `|aₖ|` is the growth rate of the
quantum 6j-symbol at the signed angles `a`.** -/
theorem volume_eq_sixjTotal (T : TruncatedTetrahedron) {a : Fin 6 → ℝ}
    (hT : T.angles = fun k => |a k|) : T.volume = sixjTotal a := by
  classical
  set b : Fin 6 → ℝ := fun k => |a k| with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => abs_nonneg _
  have hhb : IsHyperidealAngles b := hT ▸ T.isHyperidealAngles_angles
  have hha : IsHyperidealAngles a := by
    intro i j k hij hik hjk
    simpa [hb] using hhb i j k hij hik hjk
  have hex : ∀ s : ℝ, ∃ ν, IsHyperidealAngles (s • b) → IsIdealPoint (s • b) ν := fun s => by
    by_cases hs : IsHyperidealAngles (s • b)
    · exact (exists_isIdealPoint hs).imp fun ν hν _ => hν
    · exact ⟨0, fun h => absurd h hs⟩
  choose μ hμ using hex
  set V := fun s : ℝ => pieceSum (s • b) (μ s) with hV
  have hsame : ∀ (s : ℝ) (ν : Fin 4 → ℝ), 0 ≤ s → IsHyperidealAngles (s • b) →
      IsIdealPoint (s • b) ν → pieceSum (s • b) ν = V s := fun s ν h0 hs hν =>
    pieceSum_congr hs (smul_mem_Icc hb0 h0 hs) hν (hμ s hs)
  have hcont : ContinuousOn (fun s => V s - sixjTotal (s • a)) (Icc 0 1) := by
    refine ContinuousOn.sub (fun s hs => ?_) (continuousOn_sixjTotal hha)
    have hh := hhb.smul hs.1 hs.2
    obtain ⟨ν, -, hev, hc⟩ := exists_continuousAt_pieceSum hb0 hs.1 hh (hμ s hh)
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_
      (hsame s (ν s) hs.1 hh hev.self_of_nhds).symm
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
    exact (hsame u (ν u) hu'.1 (hhb.smul hu'.1 hu'.2) hu).symm
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => V s - sixjTotal (s • a)) 0 s := by
    intro s hs
    have hh := hhb.smul hs.1.le hs.2.le
    obtain ⟨ν, hev, hd⟩ := exists_hasDerivAt_pieceSum hb0 hs.1 hh (hμ s hh)
    have hVd : HasDerivAt V (-(1 / 2) * ∑ k, b k * edgeLength (s • b) k) s := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hev, Ioo_mem_nhds hs.1 hs.2] with u hu hu'
      exact (hsame u (ν u) hu'.1.le (hhb.smul hu'.1.le hu'.2.le) hu).symm
    have hS := hasDerivAt_sixjTotal hs.1.le (hha.smul hs.1.le hs.2.le)
    have e : (fun i => |s * a i|) = s • b := funext fun i => by
      simp [hb, abs_mul, abs_of_pos hs.1]
    rw [e] at hS
    exact (hVd.sub hS).congr_deriv (sub_self _)
  obtain ⟨c, hc, hdiff⟩ := exists_hasDerivAt_eq_slope (fun s => V s - sixjTotal (s • a))
    (fun _ => 0) zero_lt_one hcont hderiv
  simp only [sub_zero, div_one] at hdiff
  have h0 : V 0 = 8 * Hyperbolic.lobachevsky (π / 4) := by
    obtain ⟨ν, hν, hval⟩ := exists_isIdealPoint_pieceSum_zero
    rw [← hval, ← hsame 0 ν le_rfl (hhb.smul le_rfl zero_le_one) (by simpa using hν), zero_smul]
  have h1 : V 1 = T.volume := by
    have h := hμ 1 (hhb.smul zero_le_one le_rfl)
    rw [one_smul, ← hT] at h
    rw [T.volume_eq_pieceSum h, hV]
    simp only [one_smul, hT]
  rw [h0, h1, zero_smul, one_smul, sixjTotal_zero] at hdiff
  linarith

end UpperHalfSpace.TruncatedTetrahedron
