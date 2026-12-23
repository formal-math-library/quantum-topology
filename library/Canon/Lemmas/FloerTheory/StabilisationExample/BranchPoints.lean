/-
Points at which a disc does not cross the divisor of a point transversally.
-/
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# Branch points and repeated points

A holomorphic disc does not cross the divisor of a point transversally where it branches over the
point or where its tuple contains the point twice: these are the two ways in which a point fails to
be in general position.

## Main results

* `FloerTheory.BranchPoints.not_isTransverseCrossing_sq`: the disc `z ↦ z ^ 2` at its branch point.
* `FloerTheory.BranchPoints.not_isTransverseCrossing_twice`: a disc through a repeated tuple.
-/

open Metric HeegaardFloer

noncomputable section

namespace FloerTheory.BranchPoints

/-- The disc `z ↦ z ^ 2` of the plane. -/
def squareDisc : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => (z : ℂ) ^ 2, by fun_prop⟩

/-- At the branch point `0` the disc `z ↦ z ^ 2` does not cross the divisor of `0` transversally,
with either sign. -/
theorem not_isTransverseCrossing_sq (ε : ℤ) :
    ¬ IsTransverseCrossing (fun p : Fin 1 → ℂ => p) 0 (PlaneModel.planeDisk squareDisc) 0 ε := by
  rw [PlaneModel.isTransverseCrossing_iff]
  rintro ⟨-, L, hL, -, hpos⟩
  have hev : diskExtension squareDisc =ᶠ[nhds 0] fun z : ℂ => z ^ 2 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
    rfl
  have h0 : HasFDerivAt (fun z : ℂ => z ^ 2) (0 : ℂ →L[ℝ] ℂ) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).hasFDerivAt).restrictScalars ℝ
  have hL0 : L = 0 := hL.unique (h0.congr_of_eventuallyEq hev)
  rw [hL0] at hpos
  simp [ContinuousLinearMap.det] at hpos

/-- A disc whose tuple at `ζ` contains `w` twice does not cross the divisor of `w` transversally
there, whatever its derivative. -/
theorem not_isTransverseCrossing_twice {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] {d : ℕ} {q : (Fin d → S) → X} {w : S}
    {u : C(closedBall (0 : ℂ) 1, X)} {ζ : ℂ} {p : Fin d → S} (hp : q p = diskExtension u ζ)
    {k k' : Fin d} (hne : k ≠ k') (hk : p k = w) (hk' : p k' = w) (ε : ℤ) :
    ¬ IsTransverseCrossing q w u ζ ε := fun h =>
  hne ((h.1 p hp).unique hk hk')

end FloerTheory.BranchPoints
