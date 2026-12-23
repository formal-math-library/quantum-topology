/-
The union of chord diagrams on two sets of circles and the disjoint union.
-/
import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Lemmas.ChordDiagram.Relabel
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.Union
import Canon.Published2.ChordUnion.Space

/-!
# The union of chord diagrams on two sets of circles

In the proofs on finite type invariants a chord diagram on `a` circles and one on `b` circles are
put together along a bijection `e` of the circles with `a + b` circles.  This is the disjoint union
`Published2.ChordUnion.union` with its circles renumbered as `e` says.

## Main results

* `Published2.Links.ChordDiagram.ofFramed_union`: for framed chord diagrams.
* `Published2.Links.ChordDiagram.ofUnframed_union`: for unframed chord diagrams.
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

attribute [local instance 2000] instBEqOfDecidableEq

variable {a b i j m : ℕ} {R : Type*} [CommRing R]

/-- The disjoint union of the classes of two diagrams is the class of their disjoint union. -/
theorem chordUnion_of (D : OnCircles a) (E : OnCircles b) :
    ChordUnion.union R a b (Space.of R D) (Space.of R E) =
      Space.of R (ChordUnion.diagram D E) := by
  refine (LinearMap.liftQ₂_mk _ _ _ _).trans ?_
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, LinearMap.id_apply]

/-- The permutation of the numbers of `a + b` circles from their order in a disjoint union to the
numbers that `e` gives them. -/
def renumbering (e : Fin a ⊕ Fin b ≃ Fin (a + b)) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans e

/-- **The union along a bijection of the circles is the disjoint union, renumbered.**  For all
numbers of circles and of chords and every commutative ring, the union of the proofs along a
bijection `e` of two sets of circles with `a + b` circles is the disjoint union of framed chord
diagrams, with the circles renumbered as `e` says. -/
theorem ofFramed_union (e : Fin a ⊕ Fin b ≃ Fin (a + b)) (h : i + j = m)
    (x : FramedChordSpace R (Skeleton.circles a) i)
    (y : FramedChordSpace R (Skeleton.circles b) j) :
    Space.ofFramed (a + b) m R (FramedChordSpace.union e h x y) =
      Space.reindex R (renumbering e)
        (ChordUnion.union R a b (Space.ofFramed a i R x) (Space.ofFramed b j R y)) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    induction y using FramedChordSpace.induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective E
      have hf : Function.Injective
          (Sum.elim (fun a : Fin i => 2 * (a : ℕ)) (fun b : Fin j => 2 * (b : ℕ) + 1)) := by
        rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
      rw [FramedChordSpace.union_ofDiagram, Canon.FiniteType.ChordDiagram.unionClass_mk,
        Space.ofFramed_classOf (a + b) m R (by simpa using h)
          (ChordWord.count_unionWord w.count_eq_two v.count_eq_two) hf,
        Space.ofFramed_ofDiagram, Space.ofFramed_ofDiagram, OnCircles.ofOther_mk,
        OnCircles.ofOther_mk, chordUnion_of, ChordUnion.diagram_mk, Space.reindex_of_mk,
        ← Space.ofWords_of_isCode]
      refine congrArg _ (funext fun d => ?_)
      obtain ⟨s | s, rfl⟩ := e.surjective d <;>
        simp [ChordWord.unionWord, renumbering, otherWords, Function.comp_def]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- The disjoint union commutes with the projection to unframed chord diagrams. -/
theorem toReduced_chordUnion (x : Space R a) (y : Space R b) :
    Space.toReduced R (a + b) (ChordUnion.union R a b x y) =
      ChordUnion.reducedUnion R a b (Space.toReduced R a x) (Space.toReduced R b y) := by
  have h : (ChordUnion.union R a b).compr₂ (Space.toReduced R (a + b)) =
      (ChordUnion.reducedUnion R a b).compl₁₂ (Space.toReduced R a) (Space.toReduced R b) :=
    Space.hom_ext fun D => Space.hom_ext fun E => by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, chordUnion_of, Space.toReduced_of,
        Space.toReduced_of, Space.toReduced_of]
      refine Eq.symm ((LinearMap.liftQ₂_mk _ _ _ _).trans ?_)
      simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul,
        Space.toReduced_of]
  exact LinearMap.congr_fun₂ h x y

/-- **The union of unframed diagrams is their disjoint union, renumbered.**  The same holds modulo
the one-term relations. -/
theorem ofUnframed_union (e : Fin a ⊕ Fin b ≃ Fin (a + b)) (h : i + j = m)
    (x : ChordSpace R (Skeleton.circles a) i) (y : ChordSpace R (Skeleton.circles b) j) :
    Space.ofUnframed (a + b) m R (ChordSpace.union e h x y) =
      ReducedSpace.reindex R (renumbering e)
        (ChordUnion.reducedUnion R a b (Space.ofUnframed a i R x) (Space.ofUnframed b j R y)) := by
  obtain ⟨x, rfl⟩ := ChordSpace.ofFramed_surjective R x
  obtain ⟨y, rfl⟩ := ChordSpace.ofFramed_surjective R y
  rw [ChordSpace.union_ofFramed, Space.ofUnframed_ofFramed, Space.ofUnframed_ofFramed,
    Space.ofUnframed_ofFramed, ofFramed_union, ← toReduced_chordUnion, Space.toReduced_reindex]

end Published2.Links.ChordDiagram
