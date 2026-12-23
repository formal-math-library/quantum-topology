/-
The spaces of Jacobi diagrams on lines and the official algebras of diagrams on strands.
-/
import Canon.Jacobi.LineSpace
import Canon.Jacobi.StringLinkAlgebra
import Canon.Lemmas.Jacobi.Strands.Collision.Expansion
import Canon.Lemmas.Jacobi.Strands.Collision.StrandPull
import Canon.Lemmas.Jacobi.Strands.Segment
import Canon.StrandChord.StringAlgebra

/-!
# Jacobi diagrams on lines

`Jacobi.Strands.LineSpace m` is the space of real Jacobi diagrams on `m` lines.  It is the algebra
`Jacobi.stringLinkAlgebra` of Jacobi diagrams for string links on `m` strands, and for one line it
is the space `Jacobi.LineSpace` of linear Jacobi diagrams.

`Jacobi.Strands.StrandSeries n` consists of the series of such diagrams on `n` lines.  It is
isomorphic to the algebra `StrandChord.StringChordAlgebra` of series of chord diagrams on `n`
strands: a chord diagram is read as a Jacobi diagram without trivalent vertices.

## Main definitions

* `Published2.Links.Jacobi.oneLineEquiv`: diagrams on one line and linear diagrams.
* `Published2.Links.Jacobi.strandSeriesEquiv`: series of chord diagrams and of Jacobi diagrams.

## Main statements

* `Published2.Links.Jacobi.algCatOf_lineSpace`: diagrams on lines and diagrams for string links.
* `Published2.Links.Jacobi.oneLineEquiv_of`: the first isomorphism on diagrams.
* `Published2.Links.Jacobi.component_strandSeriesEquiv`: the second isomorphism on the terms.
-/

noncomputable section

namespace Published2.Links.Jacobi

open _root_.Jacobi _root_.Jacobi.TangleSpace _root_.Jacobi.Strands StrandChord

/-- The space `Jacobi.Strands.LineSpace m` with its stacking product is the official algebra of
Jacobi diagrams for string links on `m` strands with real coefficients, for every `m`. -/
theorem algCatOf_lineSpace (m : ℕ) :
    AlgCat.of ℝ (Strands.LineSpace m) = stringLinkAlgebra ℝ m :=
  rfl

section OneLine

variable {S X : Type} [Unique S] [Unique X]

/-- A diagram on one line with another name for the line: the graph and the list of the legs on
the line are kept. -/
def renameLine (D : TangleDiagram S) : TangleDiagram X where
  V := D.V
  L := D.L
  graph := D.graph
  legs _ := D.legs default
  legs_nodup _ := D.legs_nodup _
  legs_disjoint s t h := absurd (Subsingleton.elim s t) h
  legs_cover l := ⟨default, (D.legs_cover l).elim fun s hs => Subsingleton.elim s default ▸ hs⟩
  linked_leg := D.linked_leg

/-- Cabling along the map of one line to another renames the line. -/
theorem strandPull_of_unique [Fintype X] (D : TangleDiagram S) :
    strandPull ℝ (fun _ : X => some (default : S)) (of ℝ _ D) = of ℝ _ (renameLine D) := by
  classical
  have h : IsLift (fun _ : X => some (default : S)) D fun _ => default :=
    fun i _ _ => congrArg some (Subsingleton.elim _ _)
  rw [strandPull_of, Fintype.sum_subsingleton _ (fun _ : D.L => (default : X)), liftTerm_of h]
  refine congrArg _ (TangleDiagram.mk_legs_congr _ (funext fun j => ?_) ..)
  exact List.filter_eq_self.2 fun l _ => by simp [Subsingleton.elim j default]

/-- Renaming the line back gives the first diagrams. -/
theorem strandPull_strandPull_unique [Fintype S] [Fintype X]
    (x : TangleSpace ℝ fun _ : S => SiteKind.interval) :
    strandPull ℝ (fun _ : S => some (default : X))
      (strandPull ℝ (fun _ : X => some (default : S)) x) = x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    rw [strandPull_of_unique, strandPull_of_unique]
    exact congrArg _ (TangleDiagram.mk_legs_congr _
      (funext fun s => congrArg D.legs (Subsingleton.elim _ _)) ..)

end OneLine

/-- For one line the space `Jacobi.Strands.LineSpace 1` is isomorphic, as an algebra, to the
official space `Jacobi.LineSpace` of linear Jacobi diagrams with real coefficients: the two differ
in the name of the line (`Published2.Links.Jacobi.oneLineEquiv_of`). -/
def oneLineEquiv : Strands.LineSpace 1 ≃ₐ[ℝ] _root_.Jacobi.LineSpace ℝ :=
  AlgEquiv.ofAlgHom (strandPull ℝ fun _ : Unit => some (default : Fin 1))
    (strandPull ℝ fun _ : Fin 1 => some (default : Unit))
    (AlgHom.ext fun x => strandPull_strandPull_unique x)
    (AlgHom.ext fun x => strandPull_strandPull_unique x)

/-- The isomorphism carries the class of a diagram on one line to the class of the linear diagram
with the same graph and the same list of legs. -/
theorem oneLineEquiv_of (D : TangleDiagram (Fin 1)) :
    oneLineEquiv (of ℝ _ D) = of ℝ _ (renameLine D) :=
  strandPull_of_unique D

/-- The official algebra `StrandChord.StringChordAlgebra` of series of chord diagrams on `n` strands
with real coefficients is isomorphic to the algebra `Jacobi.Strands.StrandSeries n` of series of
Jacobi diagrams on `n` lines, for every `n`.  The isomorphism works degree by degree, as told by
`Published2.Links.Jacobi.component_strandSeriesEquiv`. -/
def strandSeriesEquiv (n : ℕ) : StringChordAlgebra ℝ n ≃ₐ[ℝ] StrandSeries n :=
  StrandResolution.completedDownEquiv ℝ (Fin n)

/-- The term of degree `d` of the image of a series of chord diagrams is its term of degree `d`,
every chord diagram being read downwards as a Jacobi diagram without trivalent vertices: the strands
are turned, and `FiniteTypeFoundations.chordsToJacobi` lists the ends of the chords along them. -/
theorem component_strandSeriesEquiv {n : ℕ} (x : StringChordAlgebra ℝ n) (d : ℕ) :
    GradedCompletion.component _ d (strandSeriesEquiv n x) =
      FiniteTypeFoundations.chordsToJacobi ℝ (fun _ : Fin n => false)
        (ChordAlgebra.glue ℝ (fun i => (i, 0)) (fun _ => true)
          (GradedCompletion.component _ d x)) :=
  StrandResolution.component_completedDownEquiv x d

end Published2.Links.Jacobi

end
