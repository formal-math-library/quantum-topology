/-
Where a path steps over the loop of a two-cell.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathLoop
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathSteps
import Canon.FurtherTheorems.WalkerWang

/-!
# Where a path steps over a loop

A path steps over the points on the edges between its visits.

## Main results

* `FurtherTheorems.WalkerWang.exists_crosses`: a path that steps over a loop at exactly one point does
  so between two visits, and only once.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings CombinatorialMapB

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}

/-- A path steps over a point between two visits. -/
theorem stepsOver_iff {w : Γ.SidePoint K.mid K.corner} : StepsOver C w ↔ ∃ n < C.visitCount,
    w.2.1 = false ∧ w.1 = (C.entryPoint (n + 1)).1 ∧ w.2.2.1 = (C.entryPoint (n + 1)).2.2.1 ∧
      (w.2.2.2 : ℕ) ∈ Set.uIoo ((joinPoint (K.exitPoint (C.entryPoint n))).2.2.2 : ℕ)
        (C.entryPoint (n + 1)).2.2.2 := by
  constructor
  · rintro ⟨x, y, hxy, d, top, i, j, k, hk, hx, rfl, rfl⟩
    obtain ⟨n, hn, h₁, h₂⟩ := (C.exists_infix_iff (u := ⟨d, false, top, i⟩) rfl).1 ⟨x, hxy, hx⟩
    refine ⟨n, hn, rfl, ?_⟩
    rw [h₁, h₂]
    refine ⟨rfl, rfl, ?_⟩
    simp only [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at hk ⊢
    exact hk
  · rintro ⟨n, hn, h₁, h₂⟩
    obtain ⟨d, top, i, j, hi, hj⟩ := C.exists_joinPoint_exitPoint_eq hn
    obtain ⟨x, hxy, hx⟩ := (C.exists_infix_iff (u := ⟨d, false, top, i⟩) rfl).2 ⟨n, hn, hi, hj⟩
    rw [hi, hj] at h₂
    obtain ⟨d', c, top', k⟩ := w
    obtain ⟨rfl, rfl, h₃⟩ := h₂
    obtain rfl : c = false := h₁
    refine ⟨x, _, hxy, _, _, i, j, k, ?_, hx, rfl, rfl⟩
    simp only [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at h₃ ⊢
    exact h₃

/-- A path that steps over a loop at exactly one point does so between two visits and only once. -/
theorem exists_crosses {q : Q} (h : ∃! w, StepsOver C w ∧ (w ∈ K.loop q ∨ K.chord w ∈ K.loop q)) :
    ∃ n < C.visitCount, C.Crosses q n ∧ ∀ m < C.visitCount, C.Crosses q m → m = n := by
  obtain ⟨w, ⟨hw, hq⟩, huniq⟩ := h
  obtain ⟨n, hn, h₀, h₁, h₂⟩ := stepsOver_iff.1 hw
  refine ⟨n, hn, ⟨w, hq, h₀, h₁, h₂⟩, ?_⟩
  rintro m hm ⟨y, hy, h₃⟩
  obtain rfl := huniq y ⟨stepsOver_iff.2 ⟨m, hm, h₃⟩, hy⟩
  refine C.eq_of_exitPoint_dart_eq hm hn (Γ.flip.injective ?_)
  rw [← C.entryPoint_succ_dart hm, ← C.entryPoint_succ_dart hn, ← h₁, ← h₃.2.1]

end FurtherTheorems.WalkerWang
