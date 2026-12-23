import Canon.Knot.Polygonal
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Smoothing
import Mathlib.Analysis.Convex.Segment

/-!
# Embedded closed polygons

The proofs on polygonal knots describe a closed polygon with `m` edges by a sequence of vertices
`p 0, p 1, …, p m = p 0` (`Canon.Polygon.IsEmbedded`).  Such a sequence is embedded exactly when the
official closed polygonal path through its first `m` vertices passes through no point twice, and the
official polygonal knots (`Knot.IsPolygonal`) are the unions of the edges of the embedded closed
polygons.

## Main results

* `Published2.Links.Polygon.isEmbedded_iff`
* `Published2.Links.Polygon.isPolygonal_iff`
-/

open Set

namespace Published2.Links.Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The official closed polygonal path through the first `n + 1` vertices of a closed sequence runs
along the edges of the sequence. -/
theorem polygonPath_apply {n : ℕ} {p : ℕ → E} (hp : p (n + 1) = p 0) (i : Fin (n + 1)) (s : ℝ) :
    Knot.polygonPath (fun i : Fin (n + 1) => p i) (i, s) = p i + s • (p (i + 1) - p i) := by
  have h : p ((i + 1 : Fin (n + 1)) : ℕ) = p ((i : ℕ) + 1) := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [Fin.coeSucc_eq_succ, Fin.val_succ, Fin.val_castSucc]
    · rw [Fin.last_add_one, Fin.val_zero, Fin.val_last, hp]
  rw [Knot.polygonPath, AffineMap.lineMap_apply_module', h, add_comm]

/-- **Embedded closed polygons.** A sequence of vertices is an embedded closed polygon with `n + 1`
edges exactly when it closes up after `n + 1` steps and the official closed polygonal path through
its first `n + 1` vertices passes through no point twice. -/
theorem isEmbedded_iff {n : ℕ} {p : ℕ → E} :
    Canon.Polygon.IsEmbedded (n + 1) p ↔ p (n + 1) = p 0 ∧
      InjOn (Knot.polygonPath fun i : Fin (n + 1) => p i) (univ ×ˢ Ico (0 : ℝ) 1) := by
  constructor
  · refine fun h => ⟨h.closed, ?_⟩
    rintro ⟨i, a⟩ ⟨-, ha⟩ ⟨j, b⟩ ⟨-, hb⟩ hij
    rw [polygonPath_apply h.closed, polygonPath_apply h.closed] at hij
    obtain ⟨h1, h2⟩ := h.injective i i.2 j j.2 a ha b hb hij
    exact Prod.ext (Fin.ext h1) h2
  · rintro ⟨hp, h⟩
    refine ⟨n.succ_pos, hp, fun i hi j hj a ha b hb hij => ?_⟩
    have := @h (⟨i, hi⟩, a) ⟨mem_univ _, ha⟩ (⟨j, hj⟩, b) ⟨mem_univ _, hb⟩
      ((polygonPath_apply hp ⟨i, hi⟩ a).trans (hij.trans (polygonPath_apply hp ⟨j, hj⟩ b).symm))
    exact ⟨congrArg (fun q => (q.1 : ℕ)) this, congrArg Prod.snd this⟩

/-- The half-open edges of a closed sequence cover its closed edges. -/
theorem image_polygonPath {n : ℕ} {p : ℕ → E} (hp : p (n + 1) = p 0) :
    Knot.polygonPath (fun i : Fin (n + 1) => p i) '' (univ ×ˢ Ico (0 : ℝ) 1) =
      ⋃ i : Fin (n + 1), segment ℝ (p i) (p (i + 1)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
    rw [polygonPath_apply hp, mem_iUnion]
    refine ⟨i, ?_⟩
    rw [segment_eq_image']
    exact ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
  · refine iUnion_subset fun i => ?_
    rw [segment_eq_image']
    rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
    rcases h1.eq_or_lt with rfl | h1
    · refine ⟨(i + 1, 0), ⟨mem_univ _, le_rfl, one_pos⟩, Eq.trans ?_ (polygonPath_apply hp i 1)⟩
      simp [Knot.polygonPath]
    · exact ⟨(i, s), ⟨mem_univ _, h0, h1⟩, polygonPath_apply hp i s⟩

/-- **Polygonal knots.** A subset of a real vector space is a polygonal knot exactly when it is the
union of the edges of an embedded closed polygon. -/
theorem isPolygonal_iff {K : Set E} :
    Knot.IsPolygonal K ↔ ∃ (m : ℕ) (p : ℕ → E), Canon.Polygon.IsEmbedded m p ∧
      K = ⋃ i : Fin m, segment ℝ (p i) (p (i + 1)) := by
  constructor
  · rintro ⟨n, v, hv, rfl⟩
    let p : ℕ → E := fun k => v (Fin.ofNat (n + 1) k)
    have hpv : (fun i : Fin (n + 1) => p i) = v :=
      funext fun i => congrArg v (Fin.ofNat_val_eq_self i)
    have hp : p (n + 1) = p 0 := congrArg v (by ext; simp)
    refine ⟨n + 1, p, isEmbedded_iff.2 ⟨hp, by rwa [hpv]⟩, ?_⟩
    rw [← image_polygonPath hp, hpv]
  · rintro ⟨m, p, h, rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    exact ⟨n, _, (isEmbedded_iff.1 h).2, image_polygonPath h.closed⟩

end Published2.Links.Polygon
