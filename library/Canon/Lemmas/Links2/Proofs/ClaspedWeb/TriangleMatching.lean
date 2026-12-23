/-
Matchings of points on the sides of a triangle are basis webs with three clasps.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleMatching
import Canon.Published2.ClaspedWeb

/-!
# Matchings of points on the sides of a triangle

The proofs pair finitely many points on the rim of a triangle, in their order round the rim, without
crossings and without a pair on one side (`Canon.IsTriangleMatching`).  When each side is a clasp,
these are the basis webs of the clasped web space with three clasps, the official version.

## Main definitions and results

* `Published2.Links.ClaspedWeb.sizes`: the numbers of points on the sides.
* `Published2.Links.ClaspedWeb.points`: the numbering of the points in their order.
* `Published2.Links.ClaspedWeb.isTriangleMatching_iff`: the pairings agree.
-/

open Finset Spider

namespace Published2.Links.ClaspedWeb

variable {α : Type*} [Fintype α] {k : ℕ}

/-- The numbers of points on the sides, when `side x` is the side of the point `x`. -/
def sizes (side : α → Fin k) : List ℕ :=
  List.ofFn fun i => #{x | side x = i}

/-- The number of points on the first `l` sides. -/
theorem sum_take_sizes (side : α → Fin k) (l : ℕ) :
    ((sizes side).take l).sum = #{x | (side x : ℕ) < l} := by
  rw [sizes, List.sum_take_ofFn, card_eq_sum_card_fiberwise (f := side)
    (t := univ.filter fun j : Fin k => (j : ℕ) < l) fun x hx => by simpa using hx]
  refine sum_congr rfl fun j hj => congrArg card ?_
  ext x
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨fun h => ⟨h ▸ hj, h⟩, fun h => h.2⟩

/-- Every point lies on a side. -/
theorem sum_sizes (side : α → Fin k) : (sizes side).sum = Fintype.card α := by
  rw [← List.take_length (l := sizes side), sum_take_sizes, sizes, List.length_ofFn]
  simp

variable [LinearOrder α]

/-- The numbering of the points in their order. -/
def points (side : α → Fin k) : α ≃o Fin (sizes side).sum :=
  (Fintype.orderIsoFinOfCardEq α (sum_sizes side).symm).symm

/-- When the sides follow each other in the order of the points, the points of the first `l` sides
are the first ones. -/
theorem sum_take_sizes_le_iff {side : α → Fin k} (hside : Monotone side) (l : ℕ) (x : α) :
    ((sizes side).take l).sum ≤ points side x ↔ l ≤ side x := by
  have he : (points side x : ℕ) = #{y | y < x} := by
    rw [← Fin.card_Iio (points side x)]
    exact (card_equiv (points side).toEquiv (by simp)).symm
  rw [sum_take_sizes, he]
  refine ⟨fun h => ?_, fun h => card_le_card fun y hy => ?_⟩
  · by_contra hl
    refine (card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)).not_ge h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact (Fin.le_def.1 (hside hy.le)).trans_lt (not_le.1 hl)
    · simpa using hl
    · simp
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact lt_of_not_ge fun hxy => (hy.trans_le (h.trans (Fin.le_def.1 (hside hxy)))).false

/-- Two points lie in one clasp when they lie on one side. -/
theorem sameClasp_iff {side : α → Fin k} (hside : Monotone side) (x y : α) :
    CrossinglessMatching.SameClasp (sizes side) (points side x) (points side y) ↔
      side x = side y := by
  simp only [CrossinglessMatching.SameClasp, sum_take_sizes_le_iff hside, ← not_le,
    show (sizes side).length = k from List.length_ofFn]
  refine ⟨?_, fun h => ⟨side x, (side x).2.not_ge, le_rfl, h ▸ le_rfl, ?_, ?_⟩⟩
  · rintro ⟨l, -, h1, h2, h3, h4⟩
    exact Fin.ext (by omega)
  · omega
  · rw [h]; omega

/-- Let finitely many points lie on the three sides of a triangle, in the order of the sides.  A map
`M` pairs them without crossings and without a pair on one side, in the sense of
`Canon.IsTriangleMatching`, exactly when it is one of the crossingless matchings
`Published2.ClaspedWeb.basisWebs` without U-turns, where the clasps are the sides and the points are
numbered in their order. -/
theorem isTriangleMatching_iff {side : α → Fin 3} (hside : Monotone side) (M : α → α) :
    Canon.IsTriangleMatching side M ↔ ∃ w ∈ Published2.ClaspedWeb.basisWebs (sizes side),
      ∀ x, w.partner (points side x) = points side (M x) := by
  set e := points side with he
  constructor
  · intro h
    refine ⟨⟨fun i => e (M (e.symm i)), fun i => ?_, fun i hi => ?_, fun i j => ?_⟩, fun i => ?_,
      fun x => by simp⟩
    · simp only [OrderIso.symm_apply_apply, h.involutive (e.symm i), OrderIso.apply_symm_apply]
    · exact h.side_ne (e.symm i) (congrArg side ((e.eq_symm_apply).2 hi))
    · rintro ⟨h1, h2, h3⟩
      have := h.nested (e.symm i) (e.symm j) (e.symm.lt_iff_lt.2 h1)
        (by rwa [← e.lt_iff_lt, OrderIso.apply_symm_apply])
      exact (e.lt_iff_lt.2 this.2).asymm h3
    · obtain ⟨x, rfl⟩ := e.surjective i
      simp only [OrderIso.symm_apply_apply, he, sameClasp_iff hside]
      exact (h.side_ne x).symm
  · rintro ⟨w, hw, h⟩
    have hM : Function.Involutive M := fun x => e.injective (by rw [← h, ← h, w.involutive])
    refine ⟨hM, fun x hx => ?_, fun x y hxy hyx => ?_⟩
    · refine hw (e x) ?_
      rw [h, he, sameClasp_iff hside]
      exact hx.symm
    · have hno : ∀ z t, ¬ (z < t ∧ t < M z ∧ M z < M t) := fun z t => by
        simpa only [h, e.lt_iff_lt] using w.noncrossing (e z) (e t)
      have h1 : M y ≠ x := fun hy => by rw [← hy, hM] at hyx; exact hyx.false
      have h2 : M y ≠ M x := fun hy => hxy.ne' (hM.injective hy)
      refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => hno x y ⟨hxy, hyx, ?_⟩⟩
      · exact hno (M y) x ⟨hle.lt_of_ne h1, by rwa [hM], by rwa [hM]⟩
      · exact hle.lt_of_ne h2.symm

end Published2.Links.ClaspedWeb
