/-
Simple closed polygons whose edges are run through by a permutation.
-/
import Canon.Knot.Polygonal
import Mathlib.Analysis.Convex.Segment
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Polygons along a cycle of a permutation

Let a permutation `s` of a finite set tell which edge of a figure follows which, and let `w` be the
vertex at which an edge starts.  Then the edges on a cycle of `s` form a closed polygon, and it is a
polygonal knot when it passes through no point twice.
-/

namespace Published2.Links.CyclicPolygon

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The point with the parameter `t` on the edge `e`. -/
def path (s : Equiv.Perm E) (w : E → V) (p : E × ℝ) : V :=
  AffineMap.lineMap (w p.1) (w (s p.1)) p.2

/-- When every edge is run through without its end, the figure is the union of the closed edges. -/
theorem image_path (s : Equiv.Perm E) (w : E → V) :
    path s w '' (Set.univ ×ˢ Set.Ico 0 1) = ⋃ e, segment ℝ (w e) (w (s e)) := by
  ext x
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion,
    segment_eq_image_lineMap]
  constructor
  · rintro ⟨⟨e, t⟩, ht, rfl⟩
    exact ⟨e, t, ⟨ht.1, ht.2.le⟩, rfl⟩
  · rintro ⟨e, t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | ht'
    · exact ⟨(s e, 0), by simp, by simp [path]⟩
    · exact ⟨(e, t), ⟨ht.1, ht'⟩, rfl⟩

/-- The edges on a cycle form a polygonal knot when no point is passed twice. -/
theorem isPolygonal_cycle [Finite E] {s : Equiv.Perm E} {w : E → V} (e : E)
    (h : Set.InjOn (path s w) ({f | s.SameCycle e f} ×ˢ Set.Ico 0 1)) :
    Knot.IsPolygonal (path s w '' ({f | s.SameCycle e f} ×ˢ Set.Ico 0 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod s e = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Function.minimalPeriod_pos_of_mem_periodicPts
      (s.injective.mem_periodicPts e))).symm⟩
  have hs (k : Fin (m + 1)) : s ((s ^ (k : ℕ)) e) = (s ^ ((k + 1 : Fin (m + 1)) : ℕ)) e := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.iterate_eq_pow,
      ← Equiv.Perm.iterate_eq_pow, ← Function.iterate_mod_minimalPeriod_eq, hm]
    simp [Fin.val_add]
  have hmem (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
      ((s ^ k) e, t) ∈ {f | s.SameCycle e f} ×ˢ Set.Ico (0 : ℝ) 1 := ⟨⟨k, by rw [zpow_natCast]⟩, ht⟩
  have hpath (p : Fin (m + 1) × ℝ) :
      Knot.polygonPath (fun k : Fin (m + 1) => w ((s ^ (k : ℕ)) e)) p =
        path s w ((s ^ (p.1 : ℕ)) e, p.2) := by
    rw [Knot.polygonPath, path, hs]
  refine ⟨m, fun k => w ((s ^ (k : ℕ)) e), ?_, ?_⟩
  · rintro ⟨k, t⟩ ⟨-, ht⟩ ⟨l, u⟩ ⟨-, hu⟩ hkl
    rw [hpath, hpath] at hkl
    have h1 := h (hmem k ht) (hmem l hu) hkl
    simp only [Prod.mk.injEq] at h1
    refine Prod.ext (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := s) (x := e)
      (k.isLt.trans_eq hm.symm) (l.isLt.trans_eq hm.symm) ?_)) h1.2
    simpa only [Equiv.Perm.iterate_eq_pow] using h1.1
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨((s ^ (k : ℕ)) e, t), hmem k ht, (hpath (k, t)).symm⟩
    · rintro _ ⟨⟨f, t⟩, ⟨hf, ht⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hf
      refine ⟨(⟨k % (m + 1), Nat.mod_lt _ m.succ_pos⟩, t), ⟨trivial, ht⟩,
        (hpath (⟨k % (m + 1), Nat.mod_lt _ m.succ_pos⟩, t)).trans ?_⟩
      simp only [← Equiv.Perm.iterate_eq_pow, ← hm, Function.iterate_mod_minimalPeriod_eq]

end Published2.Links.CyclicPolygon
