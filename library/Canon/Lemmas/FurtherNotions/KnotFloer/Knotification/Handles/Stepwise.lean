/-
One-handles attached one after another.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Connected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Step

/-!
# One handle after another

Handles that join a link to a knot can be attached one after another.

## Main results

* `FurtherNotions.KnotFloer.IsOrientedNecks.isKnotification`: a link that becomes a knot through as few
  necks as possible has this knot as its `κ`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

variable {N : Type u} [TopologicalSpace N] [T2Space N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N]
  {o' : Manifold.Orientation (𝓡 3) N} {K : Knot.Link (𝓡 3) N 1}

/-- **Handles attached all at once can be attached one after another.** -/
theorem IsOrientedNecks.isKnotification {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) M (n + 2)} {i : N → M} {G : Fin (n + 1) → ℝ × S2 → N}
    {b : Fin (n + 1) → Bool → V3 → M} (h : IsOrientedNecks o L o' K i G b) :
    IsKnotification o' K o L := by
  induction n generalizing M with
  | zero =>
    exact .join (joinsComponents_iff_exists_isOrientedNecks.2
      ⟨i, _, _, h.reindex (Equiv.ofUnique Unit (Fin 1)), h.notMem_range _⟩) .knot
  | succ n ih =>
    let e : Unit ⊕ Fin (n + 1) ≃ Fin (n + 2) := Fintype.equivOfCardEq (by simp; omega)
    have h' := h.reindex e
    have hne := h.notMem_range (e (.inl ()))
    obtain ⟨N₁, _, _, _, _, o₁, L₁, i₁, G₁, h₁⟩ := exists_isOrientedNecks o
      (h'.isLocalDiffeomorphAt_ball (.inl ()))
      (fun k k' y hy y' hy' e => (h'.eq_of_ball_eq (.inl ()) (.inl ()) k k' y hy y' hy' e).2)
      (h'.preservesAt_ball (.inl ())) (h'.ball_mem_link (.inl ())) (h'.runsAlong_ball (.inl ())) hne
    have : Nonempty N₁ := ⟨L₁ 0 0⟩
    obtain ⟨i₂, b₂, h₂, -⟩ := h'.exists_split h₁
    exact .join (joinsComponents_iff_exists_isOrientedNecks.2 ⟨i₁, G₁, _, h₁, hne⟩) (ih h₂)

end FurtherNotions.KnotFloer
