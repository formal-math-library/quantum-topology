import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStrands
import Canon.Topology.Knot.Braid

/-!
# Strands over the level and geometric braids

Strands over the level are given by two coordinates which are functions of the level.  Those that
lead from the standard points at the bottom to their images under a permutation on top are, moved
by one along the line, the official geometric braids of this permutation whose strands are smooth
and stand still near both ends.

## Main results

* `Published3.Links.Strands.isStrands_iff`: strands over the level are geometric braids.
-/

noncomputable section

open Set unitInterval Canon
open scoped ContDiff

namespace Published3.Links.Strands

variable {m : ℕ} {π : Equiv.Perm (Fin m)} {x y : Fin m → ℝ → ℝ}

/-- The geometric braid of strands over the level: the standard points are moved from `1, …, m` to
`0, …, m - 1`. -/
def braid (h : IsStrands π x y) : GeometricBraid m where
  perm := π
  strand i :=
    { toFun := fun t => (x i t - 1, y i t)
      continuous_toFun := by
        have hx := (h.contDiff i).1.continuous
        have hy := (h.contDiff i).2.continuous
        fun_prop
      source' := by
        obtain ⟨η, hη, e⟩ := h.ends
        obtain ⟨ex, ey⟩ := (e i 0).1 hη
        simp [GeometricBraid.basePoint, ex, ey]
      target' := by
        obtain ⟨η, hη, e⟩ := h.ends
        obtain ⟨ex, ey⟩ := (e i 1).2 (by linarith)
        simp [GeometricBraid.basePoint, ex, ey] }
  injective t i j hij := by
    by_contra hne
    obtain ⟨ex, ey⟩ := Prod.ext_iff.1 hij
    exact (h.apart i j hne t t.2).elim (fun hx => hx (sub_left_injective ex)) fun hy => hy ey

/-- The strands of this braid, continued at rest beyond their ends, are the given ones. -/
theorem extend_braid (h : IsStrands π x y) (i : Fin m) (t : ℝ) :
    ((braid h).strand i).extend t = (x i t - 1, y i t) := by
  obtain ⟨η, hη, e⟩ := h.ends
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨ex, ey⟩ := (e i t).1 (by linarith)
    rw [Path.extend_of_le_zero _ h0, ex, ey]
    simp [GeometricBraid.basePoint]
  rcases le_or_gt 1 t with h1 | h1
  · obtain ⟨ex, ey⟩ := (e i t).2 (by linarith)
    rw [Path.extend_of_one_le _ h1, ex, ey]
    simp [GeometricBraid.basePoint, braid]
  · rw [Path.extend_apply _ ⟨h0.le, h1.le⟩]
    rfl

/-- **Strands over the level are geometric braids.**  Functions `x`, `y` of the level are the
coordinates of strands with the permutation `π` if and only if, moved by one along the line, they
are the strands of a geometric braid with this permutation, continued at rest beyond their ends, and
these strands are smooth and stand still near both ends. -/
theorem isStrands_iff : IsStrands π x y ↔ ∃ β : GeometricBraid m, β.perm = π ∧
    (∀ i t, (β.strand i).extend t = (x i t - 1, y i t)) ∧
    (∀ i, ContDiff ℝ ∞ (β.strand i).extend) ∧
    ∃ η > 0, ∀ i t, (t < η → (β.strand i).extend t = GeometricBraid.basePoint i) ∧
      (1 - η < t → (β.strand i).extend t = GeometricBraid.basePoint (β.perm i)) := by
  constructor
  · intro h
    refine ⟨braid h, rfl, extend_braid h, fun i => ?_, ?_⟩
    · rw [funext (extend_braid h i)]
      exact ((h.contDiff i).1.sub contDiff_const).prodMk (h.contDiff i).2
    · obtain ⟨η, hη, e⟩ := h.ends
      refine ⟨η, hη, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · obtain ⟨ex, ey⟩ := (e i t).1 ht
        rw [extend_braid, ex, ey, add_sub_cancel_right, GeometricBraid.basePoint]
      · obtain ⟨ex, ey⟩ := (e i t).2 ht
        rw [extend_braid, ex, ey, add_sub_cancel_right, GeometricBraid.basePoint, braid]
  · rintro ⟨β, rfl, e, hs, η, hη, he⟩
    have ex : ∀ i t, x i t = ((β.strand i).extend t).1 + 1 := fun i t => by simp [e]
    have ey : ∀ i t, y i t = ((β.strand i).extend t).2 := fun i t => by simp [e]
    refine ⟨fun i => ⟨?_, ?_⟩, ⟨η, hη, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩, ?_⟩
    · rw [funext (ex i)]
      exact (hs i).fst.add contDiff_const
    · rw [funext (ey i)]
      exact (hs i).snd
    · rw [ex, ey, (he i t).1 ht]
      exact ⟨rfl, rfl⟩
    · rw [ex, ey, (he i t).2 ht]
      exact ⟨rfl, rfl⟩
    · intro i j hij t ht
      by_contra! hc
      refine hij (β.injective ⟨t, ht⟩ ?_)
      have e' : ∀ k, β.strand k ⟨t, ht⟩ = (x k t - 1, y k t) := fun k => by
        rw [← e, Path.extend_apply _ ht]
      simp only [e', hc.1, hc.2]

end Published3.Links.Strands
