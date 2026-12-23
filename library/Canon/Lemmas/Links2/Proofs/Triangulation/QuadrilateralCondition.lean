/-
The quadrilateral condition on normal coordinates: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.ElementaryDisc
import Canon.NormalSurfaces.Counting

/-!
# The quadrilateral condition

Normal coordinates count the discs of each type in each tetrahedron.  The proofs index them by the
disc types of a triangulation, officially they are indexed by the numbers of the tetrahedra and of
the seven disc types.  In every numbering of the tetrahedra the two forms of the condition that a
tetrahedron has at most one type of quadrilaterals are the same.

## Main results

* `Published2.Links.Triangulation.satisfiesQuadrilateralCondition_iff`: the two notions agree.
-/

open Set

namespace Published2.Links.Triangulation

/-- The types with a number from four on are the quadrilaterals. -/
theorem card_discCut_eq_two_iff {n : ℕ} {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    (NormalSurface.discCut s k).card = 2 ↔ 4 ≤ k.val := by
  rw [NormalSurface.discCut_eq_map h, Finset.card_map]
  revert k
  decide

variable {M : Type*} [TopologicalSpace M]

/-- **The quadrilateral condition.**  For every triangulation and every numbering of its tetrahedra,
normal coordinates satisfy the quadrilateral condition of the proofs exactly when, written as
numbers for the seven disc types of each numbered tetrahedron, they satisfy the official one. -/
theorem satisfiesQuadrilateralCondition_iff (T : Canon.Triangulation M) {m : ℕ}
    (e : Fin m ≃ {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
    (v : T.NormalDiscType → ℕ) :
    T.SatisfiesQuadrilateralCondition v ↔
      NormalSurfaces.HasOneSquareType fun p => v (discType T (e p.1, p.2)) := by
  constructor
  · intro h t k l hk hl hkv hlv
    have := (discType T).injective (h (discType T (e t, k)) (discType T (e t, l)) rfl
      ((card_discCut_eq_two_iff (e t).2.2 k).2 hk) ((card_discCut_eq_two_iff (e t).2.2 l).2 hl)
      hkv hlv)
    exact congrArg Prod.snd this
  · intro h d d' hdd' hd hd' hv hv'
    obtain ⟨⟨s, k⟩, rfl⟩ := (discType T).surjective d
    obtain ⟨⟨s', l⟩, rfl⟩ := (discType T).surjective d'
    obtain ⟨t, rfl⟩ := e.surjective s
    obtain rfl : e t = s' := Subtype.ext hdd'
    rw [h t k l ((card_discCut_eq_two_iff (e t).2.2 k).1 hd)
      ((card_discCut_eq_two_iff (e t).2.2 l).1 hd') hv hv']

end Published2.Links.Triangulation
