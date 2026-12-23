/-
The map `ι_n` of Le, Murakami and Ohtsuki: the version of the proofs and the official one.
-/
import Canon.Bridge.Proofs.LMO.Iota
import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Inverse
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Split

/-!
# The map `ι_n` on Jacobi diagrams and on chord diagrams

The proofs define `ι_n` on all Jacobi diagrams on `k` circles, `Canon.FiniteType.LMO.iota`.  The
official map `LMO.iota` is defined on chord diagrams.  By the relation STU each Jacobi diagram whose
dashed components all meet the circles is a combination of chord diagrams, and only one modulo the
four-term relations.  So the official map is the map of the proofs restricted to these diagrams.
Diagrams with a trivalent graph as a separate component are outside the official domain.

## Main statements

* `Published2.Links.LMO.chordEquiv`: the chord diagrams with `d` chords are the Jacobi diagrams of
  degree `d` whose components all meet the circles.
* `Published2.Links.LMO.iota_chordEquiv`: the two maps `ι_n` agree on them.
-/

noncomputable section

open Canon.FiniteType

namespace Published2.Links.LMO

variable (R : Type) [CommRing R] (k d : ℕ)

/-- The Jacobi diagrams of degree `d` on `k` circles all of whose components meet the circles. -/
abbrev attachedPart : Submodule R (ClosedJacobiSpace R (Skeleton.circles k)) :=
  JacobiModule.degreePart R (fun D => D.HasNoClosedComponent) d

/-- The chord diagrams with `d` chords span the part of degree `d`. -/
theorem range_toClosedJacobiSpace : LinearMap.range (FramedChordSpace.toClosedJacobiSpace R :
    FramedChordSpace R (Skeleton.circles k) d →ₗ[R] _) = attachedPart R k d := by
  refine le_antisymm ?_ FramedChordSpace.degreePart_le_range_toClosedJacobiSpace
  rintro _ ⟨x, rfl⟩
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.toClosedJacobiSpace, FramedChordSpace.lift_ofDiagram]
    exact Submodule.subset_span
      ⟨_, _, w.degree_toJacobiDiagram.trans (Fintype.card_fin d), rfl⟩
  | zero => simp
  | add x y hx hy => exact map_add (FramedChordSpace.toClosedJacobiSpace R) x y ▸ add_mem hx hy
  | smul r x hx =>
    exact map_smul (FramedChordSpace.toClosedJacobiSpace R) r x ▸ Submodule.smul_mem _ r hx

/-- The official space of chord diagrams with `d` chords on `k` circles modulo the four-term
relations, as the space of Jacobi diagrams of degree `d` whose components all meet the circles. -/
def chordEquiv : ChordDiagram.Space.degree R k d ≃ₗ[R] attachedPart R k d :=
  (ChordDiagram.Space.degreeEquiv k d R).trans
    ((LinearEquiv.ofInjective _ FramedChordSpace.toClosedJacobiSpace_injective).trans
      (LinearEquiv.ofEq _ _ (range_toClosedJacobiSpace R k d)))

/-- The class of a chord diagram goes to the class of the same diagram, the ends of the chords being
the points on the circles. -/
theorem coe_chordEquiv (w : ChordWord (Skeleton.circles k) (Fin d)) (h) :
    (chordEquiv R k d ⟨.of R (.ofOther (.mk w)), h⟩ : ClosedJacobiSpace R (Skeleton.circles k)) =
      JacobiModule.mk w.toJacobiDiagram w.hasNoClosedComponent_toJacobiDiagram := by
  have hw : ChordDiagram.Space.degreeEquiv k d R ⟨.of R (.ofOther (.mk w)), h⟩ =
      FramedChordSpace.ofDiagram R (.mk w) := by
    rw [ChordDiagram.Space.degreeEquiv_apply, ChordDiagram.Space.toFramed_of,
      ChordDiagram.Space.framedOf_ofOther]
  rw [chordEquiv, LinearEquiv.trans_apply, hw]
  exact FramedChordSpace.lift_ofDiagram _
    Canon.FiniteType.ChordDiagram.satisfiesFourTerm_toClosedJacobiSpace _

/-- **The map `ι_n` of Le, Murakami and Ohtsuki.**  On the Jacobi diagrams all of whose components
meet the circles the map of the proofs is the official map, for all numbers of circles and chords
and all coefficients: both take the same values in the trivalent graphs. -/
theorem iota_chordEquiv [Algebra ℚ R] (n : ℕ) (x : ChordDiagram.Space.degree R k d) :
    Canon.FiniteType.LMO.iota R n k (Canon.FiniteType.LMO.allDiagrams R k (chordEquiv R k d x)) =
      Jacobi.Space.trivalentEquiv R (_root_.LMO.iota R n k x) := by
  obtain ⟨x, rfl⟩ := (ChordDiagram.Space.degreeEquiv k d R).symm.surjective x
  rw [ChordDiagram.Space.coe_degreeEquiv_symm, _root_.LMO.trivalentEquiv_iota, chordEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end Published2.Links.LMO
