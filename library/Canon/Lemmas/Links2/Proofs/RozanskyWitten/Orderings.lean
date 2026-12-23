/-
The form of a trivalent diagram for any lists of its half-edges.
-/
import Canon.Lemmas.RozanskyWitten.Orderings
import Canon.Published2.RozanskyWitten.GraphContraction

/-!
# Lists of the half-edges of a trivalent diagram

The half-edges of a closed trivalent diagram are listed by its vertices and by its edges.  The
proofs about Rozansky-Witten invariants define the sign that compares two such lists of any finite
set, and the signed contraction for them.  They are the official sign and the official form of a
diagram: any two lists are those of a diagram, whose edges are the pairs in the list by edges.

## Main definition

* `Published2.Links.RozanskyWitten.diagramOf`: the diagram with given edges.

## Main results

* `Published2.Links.RozanskyWitten.orientationSign_eq_orderSign`: the signs agree.
* `Published2.Links.RozanskyWitten.weightForm_diagramOf`: the forms agree.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.RozanskyWitten

variable {H : Type*} [Fintype H] [DecidableEq H] {m k : ℕ}

/-- **The sign of the orders.**  For all lists of a finite set by vertices and by edges the official
sign is the one of the proofs. -/
theorem orientationSign_eq_orderSign (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H) :
    Published2.RozanskyWitten.orientationSign s e = orderSign e s :=
  rfl

/-- The other half-edge of an edge, for a list `E` of the half-edges by edges. -/
def otherHalf (E : Fin (3 * k) × Fin 2 ≃ Fin (2 * k) × Fin 3) :
    Equiv.Perm (Fin (2 * k) × Fin 3) :=
  E.permCongr (Equiv.prodCongrRight fun _ => Fin.revPerm)

theorem otherHalf_apply (E : Fin (3 * k) × Fin 2 ≃ Fin (2 * k) × Fin 3) (j : Fin (3 * k))
    (a : Fin 2) : otherHalf E (E (j, a)) = E (j, a.rev) := by
  simp [otherHalf, Equiv.permCongr_apply]

/-- The closed trivalent diagram whose edges are the pairs of half-edges in the list `E`. -/
def diagramOf (E : Fin (3 * k) × Fin 2 ≃ Fin (2 * k) × Fin 3) :
    _root_.Jacobi.Diagram (Fin (2 * k)) Empty where
  pair := Equiv.sumCongr (otherHalf E) (Equiv.refl Empty)
  pair_pair := by
    rintro (h | l)
    · obtain ⟨⟨j, a⟩, rfl⟩ := E.surjective h
      simp [otherHalf_apply]
    · exact l.elim
  pair_ne := by
    rintro (h | l)
    · obtain ⟨⟨j, a⟩, rfl⟩ := E.surjective h
      simp only [Equiv.sumCongr_apply, Sum.map_inl, otherHalf_apply, ne_eq, Sum.inl.injEq,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
      revert a
      decide
    · exact l.elim

/-- The lists of the half-edges of this diagram: by vertices in their order, and the list `E` by
edges. -/
def choicesOf (E : Fin (3 * k) × Fin 2 ≃ Fin (2 * k) × Fin 3) : Choices (diagramOf E) where
  vertex := 1
  start _ := 0
  edge := E
  pair_edge j := congrArg Sum.inl (otherHalf_apply E j 0)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]

/-- **The signed contraction.**  For all lists `e` by edges and `s` by vertices of a finite set, and
for every one-form `φ` with values in tensors of rank three, the form of the proofs is the official
form of the diagram whose edges are those of `e`. -/
theorem weightForm_diagramOf (σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ)
    (φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3) (e : Fin (3 * k) × Fin 2 ≃ H)
    (s : Fin (2 * k) × Fin 3 ≃ H) :
    weightForm σ (oneTensorForm φ) (diagramOf (e.trans s.symm)) (choicesOf _) =
      orderedField σ φ e s := by
  rw [weightForm_eq_orderedField, slotOfForm_oneTensorForm, ← orderedField_trans φ e s s.symm]
  refine congrArg (orderedField σ φ (e.trans s.symm)) (Equiv.ext fun x => ?_)
  simp [Choices.vertexSlot, choicesOf]

end Published2.Links.RozanskyWitten
