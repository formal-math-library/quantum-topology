/-
Paths of the two complexes of cut systems.
-/
import Canon.Lemmas.FurtherNotions.CutComplex.Commute

/-!
# Paths of the two complexes of cut systems

The complex `C̃(Σ)` has more edges than `C(Σ)`, but no more paths up to homotopy.

## Main results

* `Supplements.CutComplex.exists_homotopic_mapLe`
* `Supplements.CutComplex.reachable_iff`: the two complexes have the same components.
-/

open Set
open scoped Manifold ContDiff

namespace Supplements.CutComplex

open Surface SimpleGraph FurtherNotions.CutComplex
open Surface.ESurface.CutSystem (mk)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {D : Set (Set S)} {c d : Set S} {g n : ℕ}

/-- A generalised S̄-move is homotopic to a path of `C(Σ)`: to add a cut, to exchange two curves in
the torus that it cuts off, and to remove it. -/
theorem exists_homotopic_exchange (hS : IsOfType S g n 0) (hcd : CrossOnce c d)
    {C C' : Set (Set S)} {hC : X.IsCutSystem C} {hC' : X.IsCutSystem C'} (e₀ : C = insert c D)
    (e₁ : C' = insert d D) (h : (fullComplex X).Adj (mk C hC) (mk C' hC')) :
    ∃ q : (cutComplex X).Walk (mk C hC) (mk C' hC'),
      WalkHomotopic (fullComplex X).cells (.cons h .nil) (q.mapLe (cutComplex_le X)) := by
  subst e₀ e₁
  obtain ⟨f, hf, h'⟩ := exists_isEnclosedBy hS hcd hC hC'
  obtain ⟨n₀, k₀⟩ := h' c (by simp)
  obtain ⟨n₁, k₁⟩ := h' d (by simp)
  obtain ⟨-, U, hU, -, hcU⟩ := id hf
  have v₀ := adj_insert hC k₀ n₀ rfl
  have v₁ := adj_insert hC' k₁ n₁ rfl
  have m := adj_exchange k₀ k₁ hcd (B := insert f D) (insert_comm ..) (insert_comm ..)
  have v₀' := (adj_of_isMove v₀.ne.symm (isMove_remove rfl)).symm
  have v₁' := adj_of_isMove v₁.ne.symm (isMove_remove rfl)
  have m' := adj_of_isMove m.ne (isMove_exchange (union_singleton ▸ hU) hcU hcd (insert_comm ..)
    (insert_comm ..))
  refine ⟨.cons v₀' (.cons m' (.cons v₁' .nil)), ?_⟩
  have key := (exchange_enclose hf rfl rfl rfl rfl h v₁ v₀ m).append_right (.cons v₁.symm .nil)
  exact ((WalkHomotopic.step_back v₁).cons h).symm.trans key

/-- **Every path of `C̃(Σ)` is homotopic to a path of `C(Σ)`.** -/
theorem exists_homotopic_mapLe (hS : IsOfType S g n 0) {s t : X.CutSystem}
    (p : (fullComplex X).Walk s t) : ∃ q : (cutComplex X).Walk s t,
      WalkHomotopic (fullComplex X).cells p (q.mapLe (cutComplex_le X)) := by
  induction p with
  | nil => exact ⟨.nil, .refl _⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ : ∃ r : (cutComplex X).Walk _ _,
        WalkHomotopic (fullComplex X).cells (.cons h .nil) (r.mapLe (cutComplex_le X)) := by
      rcases id h with h' | ⟨-, ⟨D, c, d, hC, hC', hcd, rfl, rfl⟩ |
        ⟨D, c, d, hC, hC', hcd, rfl, rfl⟩⟩
      · exact ⟨.cons h' .nil, .refl _⟩
      · exact exists_homotopic_exchange hS hcd union_singleton union_singleton h
      · obtain ⟨r, hr⟩ := exists_homotopic_exchange hS hcd union_singleton union_singleton h.symm
        exact ⟨r.reverse, by simpa using hr.reverse⟩
    exact ⟨r.append q, by simpa using hr.append hq⟩

/-- The complexes `C(Σ)` and `C̃(Σ)` have the same components. -/
theorem reachable_iff (hS : IsOfType S g n 0) {s t : X.CutSystem} :
    (cutComplex X).Reachable s t ↔ (fullComplex X).Reachable s t :=
  ⟨fun h => h.mono (cutComplex_le X), fun ⟨p⟩ => ⟨(exists_homotopic_mapLe hS p).choose⟩⟩

end Supplements.CutComplex
