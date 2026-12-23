import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Lemmas.Diagram.LabelledMovie
import Canon.Published.LinkMovie.MoveEuler

/-!
# The Euler characteristic of a step of a movie of labelled codes

`Published.LinkMovie.moveEuler` gives the Euler characteristic of an elementary cobordism by its
kind `Knot.MoveKind`: an isotopy of the plane, a Reidemeister move, a birth, a death or a saddle.
`Diagram.PD.StepKind.degree` gives that of a step of a movie of codes with labelled components by
its kind `Diagram.PD.StepKind`, which counts a whole chain of isotopies and Reidemeister moves as
one step and tells two kinds of saddle apart, the merges and the splits, with the labels of their
curves. The two functions agree, and the value is the Euler characteristic of the surface of every
link cobordism of that kind.

## Main results

* `Published.Links.MoveEuler.degree_eq_moveEuler`: the values at corresponding kinds agree.
* `Published.Links.MoveEuler.degree_chain_eq_sum_moveEuler`: the value at a chain is the sum of the
  values at its moves.
* `Published.Links.MoveEuler.eulerCharacteristic_eq_degree`: the value at a step is the Euler
  characteristic of every elementary cobordism of its kind.
-/

namespace Published.Links.MoveEuler

open Diagram.PD Knot LinkMovie

variable {ι : Type*}

/-- A move of the kind `k` is a step of the kind `κ` of a movie of labelled codes: isotopies of the
plane and Reidemeister moves are chains, and the saddles are the merges and the splits. -/
def IsOfKind : StepKind ι → MoveKind → Prop
  | .chain, .isotopy => True
  | .chain, .reidemeister => True
  | .birth, .birth => True
  | .death, .death => True
  | .merge _ _, .saddle => True
  | .split _ _, .saddle => True
  | _, _ => False

/-- Every kind of steps contains a kind of moves. -/
theorem exists_isOfKind (κ : StepKind ι) : ∃ k, IsOfKind κ k := by
  cases κ
  exacts [⟨.isotopy, trivial⟩, ⟨.birth, trivial⟩, ⟨.death, trivial⟩, ⟨.saddle, trivial⟩,
    ⟨.saddle, trivial⟩]

/-- Every kind of moves is contained in a kind of steps, as soon as there is a label. -/
theorem exists_isOfKind_moveKind [Nonempty ι] (k : MoveKind) : ∃ κ : StepKind ι, IsOfKind κ k := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  cases k
  exacts [⟨.chain, trivial⟩, ⟨.chain, trivial⟩, ⟨.birth, trivial⟩, ⟨.death, trivial⟩,
    ⟨.merge a a, trivial⟩]

/-- The Euler characteristic `Diagram.PD.StepKind.degree` of a step of a movie of labelled codes is
the Euler characteristic `Published.LinkMovie.moveEuler` of the moves of the same kind. -/
theorem degree_eq_moveEuler {κ : StepKind ι} {k : MoveKind} (h : IsOfKind κ k) :
    κ.degree = moveEuler k := by
  cases κ <;> cases k <;> first | rfl | exact h.elim

/-- The Euler characteristic `Diagram.PD.StepKind.degree` of a chain is the sum of the Euler
characteristics `Published.LinkMovie.moveEuler` of its moves. -/
theorem degree_chain_eq_sum_moveEuler {l : List MoveKind}
    (h : ∀ k ∈ l, IsOfKind (.chain : StepKind ι) k) :
    (.chain : StepKind ι).degree = (l.map moveEuler).sum := by
  refine (List.sum_eq_zero fun x hx => ?_).symm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact (degree_eq_moveEuler (h k hk)).symm

/-- The Euler characteristic `Diagram.PD.StepKind.degree` of a step of a movie of labelled codes is
the Euler characteristic of the surface of every elementary cobordism of that kind. -/
theorem eulerCharacteristic_eq_degree {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (hs : s.IsRealizedBy F G E) {κ : StepKind ι} (h : IsOfKind κ s.kind) :
    AlgebraicTopology.eulerCharacteristic E.surface = κ.degree := by
  rw [hs.eulerCharacteristic_eq, degree_eq_moveEuler h]
  cases s.kind <;> rfl

end Published.Links.MoveEuler
