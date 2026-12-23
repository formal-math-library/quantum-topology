/-
The rim of a set of triangles and the boundary cycle of its complex.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.BoundaryComplex
import Canon.Published2.Pseudomanifold.BoundaryCycle
import Mathlib.Data.ZMod.Basic

/-!
# The rim of a set of triangles

A rim is a cyclic list of vertices whose consecutive pairs are the boundary edges of a set of
triangles.  It is a boundary cycle of the complex that the triangles generate, written as a list.

## Main results

* `Published2.Links.TriangleSurface.isRim_ofFn_iff`
* `Published2.Links.TriangleSurface.isRim_iff_exists`
-/

open Published2.Pseudomanifold

namespace Published2.Links.TriangleSurface

variable {α : Type*}

/-- The consecutive pairs of a cyclic list. -/
theorem mem_cyclicPairs_ofFn_iff {m : ℕ} [NeZero m] (c : ZMod m → α) {p : α × α} :
    p ∈ Canon.TriangleSurface.cyclicPairs (List.ofFn fun i : Fin m => c (i : ℕ)) ↔
      ∃ i, p = (c i, c (i + 1)) := by
  rw [Canon.TriangleSurface.cyclicPairs, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp [List.getElem_rotate]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, by simp [i.val_lt], ?_⟩
    simp [List.getElem_rotate]

variable [DecidableEq α] {T : Finset (Finset α)}

/-- The boundary edges of a set of triangles are the edges of the boundary of its complex. -/
private theorem mem_boundary_iff (hT : ∀ t ∈ T, t.card = 3) {e : Finset α} :
    e ∈ Canon.TriangleSurface.boundary T ↔ e ∈ boundary (complex T) 2 ∧ e.card = 2 := by
  refine ⟨fun h => ?_, fun h => (mem_boundary_complex_iff hT h.2).1 h.1⟩
  have he := (Canon.TriangleSurface.mem_edges.1 (Finset.mem_filter.1 h).1).1
  exact ⟨(mem_boundary_complex_iff hT he).2 h, he⟩

/-- A family of vertices, numbered by the integers modulo `m`, is a boundary cycle exactly when the
list of its members is a rim. -/
theorem isRim_ofFn_iff (hT : ∀ t ∈ T, t.card = 3) {m : ℕ} (c : ZMod m → α) :
    Canon.TriangleSurface.IsRim T (List.ofFn fun i : Fin m => c (i : ℕ)) ↔
      IsBoundaryCycle (complex T) c := by
  by_cases hm : 3 ≤ m
  swap
  · exact ⟨fun h => absurd (by simpa using h.three_le) hm, fun h => absurd h.1 hm⟩
  have : NeZero m := ⟨by omega⟩
  have hinj : Function.Injective (fun i : Fin m => c (i : ℕ)) ↔ Function.Injective c := by
    refine ⟨fun h x y hxy => ZMod.val_injective m ?_, fun h i j hij => Fin.ext ?_⟩
    · exact congrArg Fin.val (@h ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ (by simpa using hxy))
    · rw [← ZMod.val_natCast_of_lt i.isLt, ← ZMod.val_natCast_of_lt j.isLt, h hij]
  have hedge (e : Finset α) : e ∈ ((Canon.TriangleSurface.cyclicPairs
      (List.ofFn fun i : Fin m => c (i : ℕ))).map fun p => ({p.1, p.2} : Finset α)).toFinset ↔
        ∃ i, (e : Set α) = {c i, c (i + 1)} := by
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, rfl⟩ := (mem_cyclicPairs_ofFn_iff c).1 hp
      exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, (mem_cyclicPairs_ofFn_iff c).2 ⟨i, rfl⟩, Finset.coe_injective (by simp [hi])⟩
  constructor
  · intro h
    refine ⟨hm, hinj.1 (List.nodup_ofFn.1 h.nodup), fun e => ?_⟩
    rw [← mem_boundary_iff hT, ← h.toFinset_eq, hedge]
  · intro h
    refine ⟨List.nodup_ofFn.2 (hinj.2 h.2.1), by simpa using hm, Finset.ext fun e => ?_⟩
    rw [mem_boundary_iff hT, h.2.2, hedge]

/-- Every rim is the list of the members of a boundary cycle. -/
theorem isRim_iff_exists (hT : ∀ t ∈ T, t.card = 3) (l : List α) :
    Canon.TriangleSurface.IsRim T l ↔ ∃ c : ZMod l.length → α,
      (l = List.ofFn fun i : Fin l.length => c (i : ℕ)) ∧ IsBoundaryCycle (complex T) c := by
  refine ⟨fun h => ?_, fun ⟨c, hl, hc⟩ => hl ▸ (isRim_ofFn_iff hT c).2 hc⟩
  have : NeZero l.length := ⟨by have := h.three_le; omega⟩
  let c (i : ZMod l.length) : α := l[i.val]'i.val_lt
  have hl : l = List.ofFn fun i : Fin l.length => c (i : ℕ) :=
    List.ext_getElem (by simp) fun i hi _ => by simp [c, Nat.mod_eq_of_lt hi]
  refine ⟨c, hl, (isRim_ofFn_iff hT c).1 ?_⟩
  rwa [← hl]

end Published2.Links.TriangleSurface
