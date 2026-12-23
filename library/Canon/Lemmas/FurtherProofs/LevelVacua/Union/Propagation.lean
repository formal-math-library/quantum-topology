/-
Composition of propagations of vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Propagation
import Canon.Lemmas.FurtherProofs.LevelVacua.PointedPropagation

/-!
# Propagations compose

Propagation of vacua along an extension of pointed curves followed by propagation along another is
propagation along the composite.

## Main results

* `LevelVacua.IsPropagation.trans`: composites of propagations.
-/

open Set Filter Function Topology FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

open BordismB CFT LieAlgebra

variable {D : LevelData} {S : MarkedSurface} {m m' m'' : ℕ}
  {j : Fin m ↪ Fin m'} {j' : Fin m' ↪ Fin m''}

variable (D) in
/-- A form propagates to itself. -/
theorem IsPropagation.refl (l : S.points → D.Label)
    (Φ : Module.Dual ℂ (StateSpace D l m)) : IsPropagation D (Embedding.refl (Fin m)) l Φ Φ := by
  intro u u' hp hj _
  congr 2
  funext i
  rcases i with p | k
  · exact hp p
  · exact hj k

/-- **Propagations compose.** -/
theorem IsPropagation.trans {l : S.points → D.Label} {Φ : Module.Dual ℂ (StateSpace D l m)}
    {Φ' : Module.Dual ℂ (StateSpace D l m')} {Φ'' : Module.Dual ℂ (StateSpace D l m'')}
    (h : IsPropagation D j l Φ Φ') (h' : IsPropagation D j' l Φ' Φ'') :
    IsPropagation D (j.trans j') l Φ Φ'' := by
  classical
  intro u u'' hp hj hnew
  let u' : ∀ i : PointIndex S m', D.module (pointWeight D l i)
    | .inl p => u (.inl p)
    | .inr k => u'' (.inr (j' k))
  have h₁ := h u u' (fun _ => rfl) (fun k => hj k) fun k hk =>
    hnew (j' k) fun ⟨i, hi⟩ => hk ⟨i, j'.injective hi⟩
  have h₂ := h' u' u'' (fun p => hp p) (fun k => rfl) fun k hk =>
    hnew k fun ⟨i, hi⟩ => hk ⟨j i, hi⟩
  exact h₂.trans h₁

end LevelVacua

end
