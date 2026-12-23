/-
Series of Jacobi diagrams on strands as series of chord diagrams over a real algebra.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.RealSeries
import Canon.Lemmas.Jacobi.StrandResolution.Closure
import Canon.Lemmas.Jacobi.StrandResolution.Pull
import Canon.Lemmas.StrandChord.ClosuresBaseChange

/-!
# From Jacobi diagrams over the real numbers to chord diagrams over a real algebra

A series of Jacobi diagrams on strands over `ℝ`, read downwards as a series of chord diagrams,
gives one over every real algebra.  This map of rings commutes with cabling and closures.

## Main definitions

* `Jacobi.Strands.chordImage`: the map of rings.

## Main results

* `Jacobi.Strands.pull_chordImage`
* `Jacobi.Strands.ofChordSpace_closurePerm_chordImage`

This file contains lemmas and auxiliary definitions only.
-/

open scoped TensorProduct
open StrandChord GradedCompletion Jacobi.StrandResolution

noncomputable section

namespace Jacobi.Strands

variable (k : Type*) [CommRing k] [Algebra ℝ k] (X : Type) [Fintype X] [DecidableEq X]

/-- The series of chord diagrams over `k` of a series of Jacobi diagrams over `ℝ`. -/
def chordImage :
    GradedCompletion (TangleSpace.degreePart ℝ (fun _ : X => SiteKind.interval)) →+*
      CompletedChordAlgebra k X :=
  (CompletedChordAlgebra.baseChange (algebraMap ℝ k)).comp
    (completedDownEquiv ℝ X).symm.toRingEquiv.toRingHom

variable {k X}

/-- The map is the change of coefficients of the series read downwards. -/
theorem chordImage_apply
    (y : GradedCompletion (TangleSpace.degreePart ℝ (fun _ : X => SiteKind.interval))) :
    chordImage k X y =
      CompletedChordAlgebra.baseChange (algebraMap ℝ k) ((completedDownEquiv ℝ X).symm y) :=
  rfl

/-- The terms of an image. -/
theorem component_chordImage
    (y : GradedCompletion (TangleSpace.degreePart ℝ (fun _ : X => SiteKind.interval))) (d : ℕ) :
    component (ChordAlgebra.degreePart k X) d (chordImage k X y) =
      ChordAlgebra.baseChange (algebraMap ℝ k) ((downEquiv ℝ X).symm
        (component (TangleSpace.degreePart ℝ (fun _ : X => SiteKind.interval)) d y)) := by
  rw [chordImage_apply, CompletedChordAlgebra.component_baseChange,
    component_completedDownEquiv_symm]

/-- The map commutes with cabling. -/
theorem pull_chordImage {S : Type} [Fintype S] [DecidableEq S] (f : X → Option S)
    (y : GradedCompletion (TangleSpace.degreePart ℝ (fun _ : S => SiteKind.interval))) :
    CompletedChordAlgebra.pull k f (chordImage k S y) =
      chordImage k X (GradedCompletion.map (strandPull ℝ f) (strandPull_mem_degreePart f) y) := by
  rw [chordImage_apply, chordImage_apply, ← CompletedChordAlgebra.baseChange_pull]
  refine congrArg _ ((completedDownEquiv ℝ X).injective ?_)
  rw [completedDownEquiv_pull, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

omit [Fintype X] in
/-- The change of coefficients commutes with closing strands to one circle. -/
theorem mapCoeff_closure {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (o : List X)
    (x : ChordAlgebra R X) :
    ChordDiagram.Space.mapCoeff f (ChordAlgebra.closure R o x) =
      ChordAlgebra.closure S o (ChordAlgebra.baseChange f x) := by
  by_cases ho : ∀ s, s ∈ o
  · induction x using ChordAlgebra.induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_of c D =>
      rw [map_smul, ChordDiagram.Space.mapCoeff_smul, ChordAlgebra.closure_of_eq_ofWords R ho,
        ChordAlgebra.baseChange_smul_of, map_smul, ChordAlgebra.closure_of_eq_ofWords S ho]
      congr 1
      exact ChordDiagram.Space.mapCoeff_ofWords f _
  · unfold ChordAlgebra.closure
    rw [dif_neg ho, dif_neg ho, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

section closure

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

/-- **The closure of an image** is the image of the closure of the Jacobi diagrams along the
orbit of the first strand. -/
theorem ofChordSpace_closurePerm_chordImage (s : Equiv.Perm X) (x₀ : X)
    (h : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card X))
    (y : GradedCompletion (TangleSpace.degreePart ℝ (fun _ : X => SiteKind.interval))) (d : ℕ) :
    ofChordSpace K (ChordAlgebra.closurePerm K s x₀
        (component (ChordAlgebra.degreePart K X) d (chordImage K X y))) =
      closedOfReal K (circleJoin ℝ (Equiv.Perm.nodup_iterate_of_mem h) h
        (component (TangleSpace.degreePart ℝ (fun _ : X => SiteKind.interval)) d y)) := by
  conv_rhs => rw [← (downEquiv ℝ X).apply_symm_apply (component _ d y),
    ← ofChordSpace_closurePerm]
  rw [component_chordImage, ChordAlgebra.closurePerm, ← mapCoeff_closure,
    ← SkeinStructure.LoopExpansion.baseChange_ofChordSpace]
  rfl

end closure

end Jacobi.Strands

end
