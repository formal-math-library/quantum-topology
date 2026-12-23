/-
Degrees around the core of curves glued along the standard collar of the solid torus.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Skein.LensSpace.ShellCollar

/-!
# Degrees of curves in the standard collar of the solid torus

* `Homfly.FramedSkein.hasDegree_outer_shell`: a curve of slope `γ (1, 0)` placed in the outer part
  of the collar has the degree `γ 0 0` around the core.
* `Homfly.FramedSkein.hasDegree_shrink_shell`: the shrinking keeps the degree of the core.
-/

noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Skein Set

/-- The closure of the trivial braid on one strand has one component. -/
theorem numCycles_core : Braid.ClosedBraid.numCycles
    (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide

/-- The curve of class `γ (1, 0)` in the outer part of the standard collar has the degree `γ 0 0`
around the core. -/
theorem hasDegree_outer_shell (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (i : Fin (Braid.ClosedBraid.numCycles
      (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))))) :
    HasDegree (fun u => (Collar.outer Lens.shell (TorusPlacement.slopeEmbedding γ
      (FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)) i (u, 0)))).1.1) (γ 0 0) := by
  have hp : ∀ k, Function.minimalPeriod (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))) k = 1 :=
    fun k => Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  refine ⟨fun u => (γ 0 0 : ℝ) * (2 * Real.pi * u) + (γ 0 1 : ℝ) * Real.arctan (-1),
    by fun_prop, fun u => ?_, fun u => by ring⟩
  simp [Collar.outer, Lens.shell, FramedAnnulus.braidBands, ClosedBraidBand.band,
    ClosedBraidBand.angle, hp, Braid.ClosedBraid.strandPos, Braid.strand,
    Braid.ClosedBraid.pagePos, TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix,
    TorusPlacement.axisAnnulus, Circle.exp_add, Circle.exp_intCast_mul]

/-- The core shrunk away from the standard collar still runs once around the core. -/
theorem hasDegree_shrink_shell (i : Fin (Braid.ClosedBraid.numCycles
      (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))))) :
    HasDegree (fun u => (Collar.shrink Lens.shell
      (FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)) i (u, 0))).1.1) 1 := by
  have hp : ∀ k, Function.minimalPeriod (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))) k = 1 :=
    fun k => Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  have hshrink : ∀ w, (Collar.shrink Lens.shell w).1.1 = w.1.1 := fun w => by
    by_cases hw : w ∈ range Lens.shell
    · obtain ⟨p, rfl⟩ := hw
      rw [Collar.shrink, Collar.push_apply Lens.injective_shell]
      rfl
    · rw [Collar.shrink, Collar.push_of_notMem_range hw]
  simp only [hshrink]
  simpa [hp] using FramedAnnulus.hasDegree_braidBands _ i

end Homfly.FramedSkein
