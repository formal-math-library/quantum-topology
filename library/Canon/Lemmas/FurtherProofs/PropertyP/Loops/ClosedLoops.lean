/-
Layers of closed loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LayerField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Closed loops

## Main results

* `FurtherProofs.PropertyP.LoopLayer.flow_one_of_pairTwist`: the loops of a layer are closed for
  the twist by the quaternions `1`, `i`, `j`, `i j`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Only the unit acts trivially on the quaternions. -/
theorem eq_one_of_commute_pairTwist {g : Fin 2 → ℤˣ} (h : ∀ y, Commute (pairTwist g) y) :
    g = 1 := by
  have h1 := eq_coe_re_of_commute h
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or (g 0) with h2 | h2 <;>
    rcases Int.units_eq_one_or (g 1) with h3 | h3 <;> rw [pairTwist, h2, h3] at h1
  · funext i
    fin_cases i <;> assumption
  · rw [if_pos rfl, if_neg hn, one_mul] at h1
    exact (one_ne_zero (congrArg (·.imJ) h1)).elim
  · rw [if_pos rfl, if_neg hn, mul_one] at h1
    exact (one_ne_zero (congrArg (·.imI) h1)).elim
  · have h4 := congrArg (·.imK) h1
    simp only [if_neg hn, Quaternion.imK_mul, Quaternion.imK_coe] at h4
    simp [unitI, unitJ] at h4

/-- **The loops are closed.** -/
theorem LoopLayer.flow_one_of_pairTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold J ∞ N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
    (L : LoopLayer hf pairTwist) {x : N} (hx : x ∈ L.region) : L.flow 1 x = x := by
  obtain ⟨g, hg, hc⟩ := L.exists_flow_one hx
  rw [hg, eq_one_of_commute_pairTwist hc, one_smul]

end FurtherProofs.PropertyP
