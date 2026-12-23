import Canon.Lemmas.Links.Proofs.FiniteType.JacobiDiagram
import Canon.Other.Proofs.FiniteType.Wheeling.Wheel
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open

/-!
# Wheels in two versions

The wheel with `n` spokes is the open Jacobi diagram of `n` trivalent vertices joined in a circle,
each of which carries a leg. The library has it as a diagram `Canon.FiniteType.JacobiDiagram` and
as a diagram `JacobiDiagram`. The translation of the diagrams of the first kind into those of the
second, `Published.Links.JacobiDiagram.toOfficial`, carries one wheel to the other.

## Main results

* `Published.Links.JacobiDiagram.toOfficial_wheel`: the two wheels agree.
-/

open JacobiDiagram (HalfEdge)

namespace Published.Links.JacobiDiagram

/-- The number after `v` in the cyclic order of `0, …, n - 1`. -/
theorem val_finRotate {n : ℕ} (v : Fin n) :
    (finRotate n v : ℕ) = if (v : ℕ) + 1 = n then 0 else (v : ℕ) + 1 := by
  obtain _ | n := n
  · exact v.elim0
  · rw [coe_finRotate]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl

/-- The number before `v` in the cyclic order of `0, …, n - 1`. -/
theorem val_finRotate_symm {n : ℕ} (v : Fin n) :
    ((finRotate n).symm v : ℕ) = if (v : ℕ) = 0 then n - 1 else (v : ℕ) - 1 := by
  obtain ⟨v, rfl⟩ := (finRotate n).surjective v
  rw [Equiv.symm_apply_apply, val_finRotate]
  by_cases h : (v : ℕ) + 1 = n
  · rw [if_pos h, if_pos rfl]
    omega
  · rw [if_neg h, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]

/-- The wheel `Canon.FiniteType.JacobiDiagram.wheel` is the wheel `JacobiDiagram.wheel`: the
translation of open Jacobi diagrams of the first kind into those of the second carries the wheel
with `n` spokes to the wheel with `n` spokes, for every `n`. -/
theorem toOfficial_wheel (n : ℕ) :
    toOfficial (X := .twist 0) (Canon.FiniteType.JacobiDiagram.wheel n) =
      _root_.JacobiDiagram.wheel n := by
  have hpair := pair_toOfficial (X := .twist 0) (D := Canon.FiniteType.JacobiDiagram.wheel n)
  have hends : (toOfficial (X := .twist 0) (Canon.FiniteType.JacobiDiagram.wheel n)).ends =
      (_root_.JacobiDiagram.wheel n).ends := by
    ext e
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, m⟩ | ⟨x, t⟩
    · refine inner_mem_ends.trans ?_
      simp only [_root_.JacobiDiagram.wheel, Finset.mem_biUnion, Finset.mem_range]
      fin_cases k <;> simp <;> rfl
    · refine leg_mem_ends.trans ?_
      simp only [_root_.JacobiDiagram.wheel, Finset.mem_biUnion, Finset.mem_range]
      simp
      rfl
    · exact x.elim Fin.elim0 Fin.elim0
  refine JacobiDiagram.ext hends (funext fun e => ?_)
  by_cases he : e ∈ (_root_.JacobiDiagram.wheel n).ends
  · rw [← hends] at he
    obtain ⟨⟨v, i⟩ | ⟨x, t⟩ | j, rfl⟩ := mem_ends_toOfficial.1 he
    · refine (hpair _).trans ?_
      have hv : (v : ℕ) < n := v.2
      fin_cases i
      · exact (if_pos hv).symm
      · exact (congrArg (HalfEdge.inner · 2) (val_finRotate v)).trans (if_pos hv).symm
      · exact (congrArg (HalfEdge.inner · 1) (val_finRotate_symm v)).trans (if_pos hv).symm
    · exact x.elim Fin.elim0 Fin.elim0
    · exact (hpair _).trans (if_pos j.2).symm
  · rw [((_root_.JacobiDiagram.wheel n).pair_eq_self e).2 he, JacobiDiagram.pair_eq_self, hends]
    exact he

end Published.Links.JacobiDiagram
