import Canon.Lemmas.SimplicialComplex.Circle
import Canon.Published.SimplicialComplex.PolygonBoundary
import Mathlib.Data.ZMod.Basic

/-!
# Closed polygons as simplicial complexes

The corners of a closed polygon may be listed by a function on `ZMod n`, by the first `n` values of
a sequence, or by a list. The three descriptions of its boundary agree.

## Main results

* `Published.Links.PolygonBoundary.isPolygonOf_iff`: corners given by a sequence.
* `Published.Links.PolygonBoundary.isNGonBoundary_iff`: the boundary of some `n`-gon.
* `Published.Links.PolygonBoundary.isCycleOf_iff`: corners given by a list.
-/

open Published.SimplicialComplex

namespace Published.Links.PolygonBoundary

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- A polygon with its corners indexed by `ZMod n`, read as a sequence: the predicate
`Published.SimplicialComplex.IsPolygonBoundary K v` is `PreAbstractSimplicialComplex.IsPolygonOf` of
the sequence `i ↦ v i`. -/
theorem isPolygonBoundary_iff {n : ℕ} (v : ZMod n → V) :
    IsPolygonBoundary K v ↔ K.IsPolygonOf n fun i => v i := by
  refine and_congr_right fun hn => ?_
  have : NeZero n := ⟨by omega⟩
  refine and_congr ⟨fun h i hi j hj e => ?_, fun h i j e => ?_⟩ ?_
  · have := congrArg ZMod.val (h e)
    rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at this
  · refine ZMod.val_injective n (h _ i.val_lt _ j.val_lt ?_)
    simpa using e
  · rw [Set.ext_iff]
    refine forall_congr' fun s => iff_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, i.val_lt, by simpa using hi⟩
    · rintro ⟨i, -, hi⟩
      exact ⟨i, by simpa using hi⟩

/-- **Closed polygons with a sequence of corners.** The predicate
`PreAbstractSimplicialComplex.IsPolygonOf` for the corners `E 0, …, E (n - 1)` is
`Published.SimplicialComplex.IsPolygonBoundary` for the same corners, indexed by `ZMod n`. -/
theorem isPolygonOf_iff {n : ℕ} (E : ℕ → V) :
    K.IsPolygonOf n E ↔ IsPolygonBoundary K fun i : ZMod n => E i.val := by
  rw [isPolygonBoundary_iff]
  have key : ∀ i < n, E (i : ZMod n).val = E i := fun i hi => by rw [ZMod.val_cast_of_lt hi]
  refine and_congr_right fun hn => and_congr ?_ (forall_congr' fun s => iff_congr Iff.rfl ?_)
  · exact forall₂_congr fun i hi => forall₂_congr fun j hj => by simp only [key i hi, key j hj]
  · exact exists_congr fun i => and_congr_right fun hi => by
      simp only [key i hi, key _ (Nat.mod_lt (i + 1) (by omega : 0 < n))]

/-- **Boundaries of `n`-gons.** A complex satisfies `Published.SimplicialComplex.IsNGonBoundary` if
and only if it satisfies `PreAbstractSimplicialComplex.IsPolygonOf` for some sequence of corners. -/
theorem isNGonBoundary_iff {n : ℕ} : IsNGonBoundary K n ↔ ∃ E, K.IsPolygonOf n E :=
  ⟨fun ⟨v, h⟩ => ⟨_, (isPolygonBoundary_iff v).1 h⟩, fun ⟨E, h⟩ => ⟨_, (isPolygonOf_iff E).1 h⟩⟩

/-- **Closed polygons with a list of corners.** The predicate
`PreAbstractSimplicialComplex.IsCycleOf` for the list `l` is
`Published.SimplicialComplex.IsPolygonBoundary` for the entries of `l`, indexed by
`ZMod l.length`. -/
theorem isCycleOf_iff (l : List V) :
    K.IsCycleOf l ↔ ∃ v : ZMod l.length → V,
      l = (List.range l.length).map (fun i : ℕ => v i) ∧ IsPolygonBoundary K v := by
  constructor
  · intro h
    obtain ⟨E, hE, hl⟩ := h.exists_isPolygonOf
    refine ⟨fun i => E i.val, ?_, (isPolygonOf_iff E).1 hE⟩
    refine List.ext_getElem? fun i => ?_
    rcases lt_or_ge i l.length with hi | hi
    · rw [hl i hi]
      simp [hi, Nat.mod_eq_of_lt hi]
    · simp [hi]
  · rintro ⟨v, hv, h⟩
    rw [hv]
    exact ((isPolygonBoundary_iff v).1 h).isCycleOf

end Published.Links.PolygonBoundary
