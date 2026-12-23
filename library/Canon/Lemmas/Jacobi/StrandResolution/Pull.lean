/-
Cabling of chord diagrams and cabling of Jacobi diagrams on strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.Join.Cabling
import Canon.Lemmas.Jacobi.StrandResolution.Algebra
import Canon.Lemmas.Jacobi.Strands.Collision.StrandPull
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.PullComp

/-!
# Cabling on the two algebras

Along any map `f : X → Option S` of strands, reading downwards turns the cabling of chord
diagrams into the cabling of Jacobi diagrams on strands, also on the completions.

## Main results

* `Jacobi.StrandResolution.downEquiv_pull`
* `Jacobi.StrandResolution.completedDownEquiv_pull`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord StrandChord.Diagram FiniteTypeFoundations

variable {k : Type*} [CommRing k] {S X : Type} [Fintype X] [DecidableEq X]

open Classical in
/-- Upwards, too, cabling of chord diagrams is cabling of Jacobi diagrams. -/
theorem chordsToJacobi_pull_eq_strandPull [DecidableEq S] (f : X → Option S)
    (a : ChordAlgebra k S) :
    chordsToJacobi k (fun _ : X => false) (ChordAlgebra.pull k f a) =
      Jacobi.Strands.strandPull k f (chordsToJacobi k (fun _ : S => false) a) := by
  refine LinearMap.congr_fun
    (f := (chordsToJacobi k fun _ : X => false).comp (ChordAlgebra.pull k f).toLinearMap)
    (g := (Jacobi.Strands.strandPull k f).toLinearMap.comp (chordsToJacobi k fun _ : S => false))
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of k) fun D => ?_) a
  change chordsToJacobi k (fun _ : X => false) (ChordAlgebra.pull k f (ChordAlgebra.of k S D)) =
    Jacobi.Strands.strandPull k f (chordsToJacobi k (fun _ : S => false) (ChordAlgebra.of k S D))
  rw [ChordAlgebra.pull_of, map_multiset_sum, Multiset.map_map, sum_map_lifts f D]
  simp only [Function.comp_apply, chordsToJacobi_of]
  refine Eq.trans ?_ (Jacobi.Strands.strandPull_of (k := k) (f := f)
    (FiniteTypeFoundations.chordTangle D)).symm
  rw [sum_rawLifts f D.isValid_chords _, Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    fun (g : {z // z ∈ Raw.points D.chords} → X) _ => ?_
  by_cases hg : ∀ z : {z // z ∈ Raw.points D.chords}, f (g z) = some z.1.1
  · have hl : Jacobi.Strands.IsLift f (FiniteTypeFoundations.chordTangle D) g := fun i l hl => by
      rw [hg l, show l.1.1 = i from
        (mem_sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1)).mp hl]
    rw [if_pos hg, Jacobi.Strands.liftTerm_of hl]
    refine (TangleSpace.of_iso (k := k) (cableTangle_chordTangle_iso f D g hg)).trans
      (congrArg (TangleSpace.of k _) (TangleDiagram.mk_legs_congr _ (funext fun j => ?_) ..))
    exact List.filter_congr fun l _ => by simp
  · rw [if_neg hg]
    refine (Jacobi.Strands.liftTerm_of_not (k := k) (D := FiniteTypeFoundations.chordTangle D)
      (g := g) fun h => hg fun z => h z.1.1 z ?_).symm
    exact (mem_sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1)).mpr rfl

/-- **Reading downwards commutes with cabling.** -/
theorem downEquiv_pull [Fintype S] [DecidableEq S] (f : X → Option S) (a : ChordAlgebra k S) :
    downEquiv k X (ChordAlgebra.pull k f a) =
      Jacobi.Strands.strandPull k f (downEquiv k S a) := by
  rw [downEquiv_apply, downEquiv_apply, ← chordsToJacobi_pull_eq_strandPull]
  refine congrArg _ (ChordAlgebra.pull_glue k (f := f) (g := f) piece_injective piece_injective
    (fun a s h => ⟨h, rfl, rfl⟩) (fun s b h => ⟨b, h, rfl⟩) a).symm

omit [DecidableEq X] in
/-- Cabling keeps the degree, as a homomorphism. -/
theorem strandPull_mem_degreePart (f : X → Option S) (d : ℕ)
    (x : TangleSpace k fun _ : S => SiteKind.interval)
    (hx : x ∈ TangleSpace.degreePart k (fun _ : S => SiteKind.interval) d) :
    Jacobi.Strands.strandPull k f x ∈
      TangleSpace.degreePart k (fun _ : X => SiteKind.interval) d :=
  Jacobi.Strands.strandPull_mem hx

/-- **Reading downwards commutes with cabling on the completions.** -/
theorem completedDownEquiv_pull [Fintype S] [DecidableEq S] (f : X → Option S)
    (x : CompletedChordAlgebra k S) :
    completedDownEquiv k X (CompletedChordAlgebra.pull k f x) =
      GradedCompletion.map (Jacobi.Strands.strandPull k f) (strandPull_mem_degreePart f)
        (completedDownEquiv k S x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedDownEquiv, CompletedChordAlgebra.component_pull, downEquiv_pull,
    GradedCompletion.component_map, component_completedDownEquiv]

end Jacobi.StrandResolution

end
