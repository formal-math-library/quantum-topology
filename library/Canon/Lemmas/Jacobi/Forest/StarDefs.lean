/-
Jacobi diagrams on strands with one extra strand: shared definitions.
-/
import Canon.Jacobi.Stack
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Mathlib.Algebra.FreeAlgebra

/-!
# Diagrams on `m` strands and one extra strand

The comparison of the tree part of the Kontsevich integral of a string link on `m` strings with
its Milnor invariants uses Jacobi diagrams on the `m` strands together with one extra strand,
here the site `Sum.inr ()` of `Fin m ⊕ Unit`, written `*`. This file fixes the objects on these
sites that the steps of the comparison share; it proves nothing beyond their first values.

## Main definitions

* `Jacobi.Forest.starKinds m`: all the `m + 1` sites are intervals.
* `Jacobi.Forest.starMixedKinds m`: the `m` strands are free colours, `*` is an interval.
* `Jacobi.TangleDiagram.addStar D`: a diagram on the `m` strands as a diagram on the `m + 1`
  sites, with no leg on `*`; `Jacobi.Forest.emb k m` is the induced linear map.
* `Jacobi.Forest.strut j`: the chord from the strand `j` to `*`, and `strutClass k m j` its class.
* `Jacobi.Forest.top k m`: the linear map from the free algebra on the strands that sends a word
  `A_{i₁} ⋯ A_{iₙ}` to the class of the `n` chords from the strands `i₁, …, iₙ` to `*`, met in
  this order along `*` (and along every strand); `topDiagram w` is that diagram.
* `Jacobi.TangleDiagram.HasDoubleStar D`: some connected component of `D` has two legs on `*`.
* `Jacobi.Forest.starPart k κ`: the span of the classes of the diagrams that have a cycle or a
  connected component with two legs on `*`.
* `Jacobi.TangleDiagram.attachStar D j l`: the diagram `D` on the strands with a new leg on `*`
  attached to the edge at its leg `l`, through a chord from the strand `j` whose foot is merged
  into `l`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace Forest

/-- The kinds of the sites `Fin m ⊕ Unit` of the diagrams on `m` strands and one extra strand
`*`: all of them are intervals. -/
abbrev starKinds (m : ℕ) : Fin m ⊕ Unit → SiteKind :=
  fun _ => SiteKind.interval

/-- The kinds of the sites `Fin m ⊕ Unit` of the diagrams with free legs of `m` colours and one
strand `*`: the colours are plain free colours, and `*` is an interval. -/
abbrev starMixedKinds (m : ℕ) : Fin m ⊕ Unit → SiteKind :=
  Sum.elim (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)

/-- No site of the `m` strands and `*` is a circle: the diagrams on them can be stacked. -/
theorem starKinds_free (m : ℕ) (s : Fin m ⊕ Unit) :
    starKinds m s = SiteKind.interval ∨ starKinds m s = SiteKind.asterisk :=
  Or.inl rfl

/-- The `m` strands are the pieces of the first `m` of the `m + 1` sites, and `*` has none. -/
theorem isJoining_inlPieces (m : ℕ) :
    IsJoining (fun _ : Fin m => SiteKind.interval) (starKinds m) (inlPieces (Fin m) Unit) :=
  ⟨isCutting_inlPieces _ _, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

end Forest

namespace TangleDiagram

variable {m : ℕ}

/-- A diagram on `m` strands as a diagram on the `m` strands and one extra strand `*`: the same
graph, the same legs on the strands, and no leg on `*`. -/
def addStar (D : TangleDiagram (Fin m)) : TangleDiagram (Fin m ⊕ Unit) :=
  D.join (inlPieces (Fin m) Unit) (isCutting_inlPieces _ _)

/-- The legs of `D.addStar` on a strand are the legs of `D` on it. -/
@[simp]
theorem addStar_legs_inl (D : TangleDiagram (Fin m)) (i : Fin m) :
    D.addStar.legs (Sum.inl i) = D.legs i :=
  List.flatMap_singleton ..

/-- The diagram `D.addStar` has no leg on `*`. -/
@[simp]
theorem addStar_legs_inr (D : TangleDiagram (Fin m)) (u : Unit) :
    D.addStar.legs (Sum.inr u) = [] :=
  rfl

/-- Some connected component of the diagram has two legs on the extra strand `*`. -/
def HasDoubleStar {S : Type} (D : TangleDiagram (S ⊕ Unit)) : Prop :=
  ∃ l l' : D.L, l ≠ l' ∧ l ∈ D.legs (Sum.inr ()) ∧ l' ∈ D.legs (Sum.inr ()) ∧
    D.graph.Linked (Sum.inr l) (Sum.inr l')

end TangleDiagram

namespace Forest

variable (k : Type*) [CommRing k] (m : ℕ)

/-- The linear map that reads a combination of diagrams on `m` strands as a combination of
diagrams on the `m` strands and one extra strand `*`, without legs on `*`. -/
def emb : TangleSpace k (fun _ : Fin m => SiteKind.interval) →ₗ[k] TangleSpace k (starKinds m) :=
  TangleSpace.join k _ _ (inlPieces (Fin m) Unit) (isJoining_inlPieces m)

/-- The map `emb` sends the class of a diagram `D` to the class of `D.addStar`. -/
@[simp]
theorem emb_of (D : TangleDiagram (Fin m)) :
    emb k m (of k _ D) = of k (starKinds m) D.addStar :=
  join_of k _ _ _ _ D

variable {m}

/-- The chord `τ_j` from the strand `j` to the extra strand `*`: one edge joining the leg `0`, on
the strand `j`, to the leg `1`, on `*`. -/
def strut (j : Fin m) : TangleDiagram (Fin m ⊕ Unit) :=
  SmallDiagram.strandChord (Sum.inl j) (Sum.inr ())

/-- The chord `τ_j` has one leg on the strand `j`, the leg `0`, and none on the other strands. -/
theorem strut_legs_inl (j i : Fin m) :
    (strut j).legs (Sum.inl i) = if i = j then [(0 : Fin 2)] else [] := by
  by_cases h : i = j <;> simp [strut, SmallDiagram.strandChord, h]

/-- The chord `τ_j` has one leg on `*`, the leg `1`. -/
@[simp]
theorem strut_legs_inr (j : Fin m) (u : Unit) : (strut j).legs (Sum.inr u) = [(1 : Fin 2)] := by
  simp [strut, SmallDiagram.strandChord]

variable (m)

/-- The class of the chord `τ_j` from the strand `j` to `*`. -/
def strutClass (j : Fin m) : TangleSpace k (starKinds m) :=
  of k (starKinds m) (strut j)

variable {m}

/-- The diagram of the chords from the strands `i₁, …, iₙ` of a word to the extra strand `*`:
the chords are stacked, the chord of the first letter on top, so along `*`, and along every
strand, their feet are met in the order of the letters. -/
def topDiagram : List (Fin m) → TangleDiagram (Fin m ⊕ Unit)
  | [] => empty _
  | i :: w => (strut i).stack (topDiagram w)

variable (m)

/-- Multiplication on the left by the chords of a word: the algebra map from the free algebra
on the strands to the endomorphisms of the space of diagrams that sends the letter `A_j` to the
stacking with the chord `τ_j` on top. -/
def topEnd : FreeAlgebra k (Fin m) →ₐ[k] Module.End k (TangleSpace k (starKinds m)) :=
  FreeAlgebra.lift k fun j =>
    TangleSpace.stack k (starKinds m) (starKinds_free m) (strutClass k m j)

/-- The linear map from the free algebra on the `m` strands to the space of diagrams on the `m`
strands and `*` that sends a word `A_{i₁} ⋯ A_{iₙ}` to the class of the `n` chords from the
strands `i₁, …, iₙ` to `*`, stacked in this order: the product of the classes of the chords. -/
def top : FreeAlgebra k (Fin m) →ₗ[k] TangleSpace k (starKinds m) :=
  (LinearMap.applyₗ (of k (starKinds m) (empty _))).comp (topEnd k m).toLinearMap

/-- The value of `top` is the value of `topEnd` on the class of the empty diagram. -/
theorem top_apply (a : FreeAlgebra k (Fin m)) :
    top k m a = topEnd k m a (of k (starKinds m) (empty _)) :=
  rfl

/-- Multiplication on the left by the chords of a word is the stacking with their product. -/
theorem topEnd_apply (a : FreeAlgebra k (Fin m)) (x : TangleSpace k (starKinds m)) :
    topEnd k m a x = TangleSpace.stack k (starKinds m) (starKinds_free m) (top k m a) x := by
  induction a using FreeAlgebra.induction generalizing x with
  | grade0 r =>
    rw [top_apply, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      map_smul, LinearMap.smul_apply, stack_empty_left]
  | grade1 j =>
    rw [top_apply, topEnd, FreeAlgebra.lift_ι_apply, stack_empty_right]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, map_add, LinearMap.add_apply]
  | mul a b ha hb =>
    rw [top_apply, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha, ha, ← top_apply,
      stack_assoc]

/-- The map `top` sends the unit to the class of the empty diagram. -/
@[simp]
theorem top_one : top k m 1 = of k (starKinds m) (empty _) := by
  rw [top_apply, map_one, Module.End.one_apply]

/-- The map `top` sends the letter `A_j` to the class of the chord `τ_j`. -/
@[simp]
theorem top_ι (j : Fin m) : top k m (FreeAlgebra.ι k j) = strutClass k m j := by
  rw [top_apply, topEnd, FreeAlgebra.lift_ι_apply, stack_empty_right]

/-- The map `top` carries products to stacks: the chords of the first factor are on top. -/
theorem top_mul (a b : FreeAlgebra k (Fin m)) :
    top k m (a * b) =
      TangleSpace.stack k (starKinds m) (starKinds_free m) (top k m a) (top k m b) := by
  rw [top_apply, map_mul, Module.End.mul_apply, ← top_apply, topEnd_apply]

/-- The value of `top` on a word is the class of the diagram of its chords. -/
theorem top_prod_ι (w : List (Fin m)) :
    top k m (w.map (FreeAlgebra.ι k)).prod = of k (starKinds m) (topDiagram w) := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, top_one]; rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, top_mul, top_ι, ih, strutClass, stack_of_of]
    rfl

/-- The span of the classes of the diagrams on sites `S ⊕ Unit` that have a cycle or a connected
component with two legs on the extra strand `*`. -/
def starPart {S : Type} (κ : S ⊕ Unit → SiteKind) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram (S ⊕ Unit),
    (D.graph.HasCycle ∨ D.HasDoubleStar) ∧ x = of k κ D}

variable {k} in
/-- The class of a diagram with a cycle or a component with two legs on `*` lies in
`starPart`. -/
theorem of_mem_starPart {S : Type} (κ : S ⊕ Unit → SiteKind) {D : TangleDiagram (S ⊕ Unit)}
    (h : D.graph.HasCycle ∨ D.HasDoubleStar) : of k κ D ∈ starPart k κ :=
  Submodule.subset_span ⟨D, h, rfl⟩

end Forest

namespace TangleDiagram

variable {m : ℕ}

/-- The diagram `D` on `m` strands (or with free legs of `m` colours) with a new leg on the extra
strand `*` attached to the edge at its leg `l`: the chord from the strand `j` to `*` is placed
after `D`, and its foot on the strand `j` is merged into `l`. The leg `l` keeps its place; the
new trivalent vertex `none` has `l` in slot `0`, the new leg on `*` in slot `1` and the former
partner of `l` in slot `2`. It is used for legs `l` on the strand `j`. -/
def attachStar (D : TangleDiagram (Fin m)) (j : Fin m) (l : D.L) : TangleDiagram (Fin m ⊕ Unit) :=
  (D.addStar.stack (Forest.strut j)).fuse (Sum.inl l) (Sum.inr (0 : Fin 2)) Sum.inl_ne_inr

end TangleDiagram

end Jacobi

end
