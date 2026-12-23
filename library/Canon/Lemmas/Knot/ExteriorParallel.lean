/-
The parallel of a zero-framed tube of a knot is null-homologous in the exterior of the tube.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeLoops

/-!
# The parallel of a tube in the exterior of the tube

The exterior of a tube of a knot is a deformation retract of the complement of the knot.  So a
loop on the boundary torus that is null-homologous in the complement of the knot is already
null-homologous in the exterior.

## Main statements

* `Knot.Tube.exteriorParallelLoop`: the parallel `s ↦ T i (2πs, 1)` as a loop of the exterior.
* `Knot.Tube.abelianization_of_exterior_eq_one`: for a zero-framed tube of a knot, a loop of the
  exterior that runs once along the parallel is trivial in the abelianised fundamental group of
  the exterior.
-/

open scoped Manifold
open unitInterval

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The points `T i (t, 1)` of the parallel of a tube lie in the exterior of the tube. -/
theorem apply_one_mem_exterior (T : Tube L) (i : Fin n) (t : ℝ) : T i (t, 1) ∈ T.exterior :=
  T.apply_mem_exterior_iff.2 (by simp)

/-- The parallel of the `i`-th component with respect to a tube, as a loop in the exterior of
the tube: `s ↦ T i (2πs, 1)` for `s` in the unit interval. -/
noncomputable def exteriorParallelLoop (T : Tube L) (i : Fin n) :
    Path (⟨T i (0, 1), T.apply_one_mem_exterior i 0⟩ : ↥T.exterior)
      ⟨T i (0, 1), T.apply_one_mem_exterior i 0⟩ where
  toFun s := ⟨T i (2 * Real.pi * s, 1), T.apply_one_mem_exterior i _⟩
  continuous_toFun :=
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp
  target' := by
    apply Subtype.ext
    have h := T.periodic i 0 1
    simpa using h

variable [T2Space M]

/-- For a zero-framed tube of a knot, a loop of the exterior of the tube that runs once along
the parallel `s ↦ T 0 (2πs, 1)` is trivial in the abelianised fundamental group of the
exterior. -/
theorem abelianization_of_exterior_eq_one {K : Link (𝓡 3) M 1} (T : Tube K)
    (hz : T.IsZeroFramed) {b : ↥T.exterior} (γ : Path b b)
    (hγ : ∀ s : I, (γ s : M) = T 0 (2 * Real.pi * s, 1)) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  have h1 : Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map T.exteriorInclusion.continuous))) = 1 :=
    (T.isZeroFramed_iff_abelianization_of_eq_one _ fun s => hγ s).1 hz
  have h2 : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((γ.map T.exteriorInclusion.continuous).map T.exteriorRetraction.continuous))) = 1 := by
    have h3 := congrArg (Abelianization.map (FundamentalGroup.map T.exteriorRetraction _)) h1
    rw [Abelianization.map_of, map_one] at h3
    exact h3
  have h4 := FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl
    (T.exteriorRetraction_exteriorInclusion b)
    ((γ.map T.exteriorInclusion.continuous).map T.exteriorRetraction.continuous) γ
    fun s => T.exteriorRetraction_exteriorInclusion (γ s)
  rw [← h4, ← abelianizationCongr_of, MulEquiv.map_eq_one_iff]
  exact h2

end Knot.Tube
