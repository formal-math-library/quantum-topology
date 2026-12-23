/-
The lift of the return map of a flow to the integer levels.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.LiftIsotopy
import Mathlib.Dynamics.Flow

/-!
# The lifted return map

Let a function `L` rise at unit speed along a flow that commutes with a group.  In time one the flow
carries the points where `L` is an integer to each other.

## Main result

* `FurtherTheorems.FibredClass.exists_return_lift`
-/

open Set Topology

namespace FurtherTheorems.FibredClass

/-- **The lifted return map.**  A flow along which `L` rises at unit speed carries the points where
`L` is an integer to each other in time one. -/
theorem exists_return_lift {Y E Γ : Type*} [TopologicalSpace Y] [TopologicalSpace E] [Group Γ]
    [MulAction Γ Y] [MulAction Γ E] {L : Y → ℝ} {Φ : Flow ℝ Y} (hΦL : ∀ t y, L (Φ t y) = L y + t)
    (hΦΓ : ∀ t (γ : Γ) y, Φ t (γ • y) = γ • Φ t y) {i : E → Y} (hi : IsEmbedding i)
    (hiL : range i = L ⁻¹' range ((↑) : ℤ → ℝ)) (hiΓ : ∀ (γ : Γ) e, i (γ • e) = γ • i e) :
    ∃ P ∈ equivariantHomeo Γ E, ∀ e, i (P e) = Φ 1 (i e) := by
  have hr : ∀ (n : ℤ) e, Φ n (i e) ∈ range i := fun n e => by
    obtain ⟨m, hm⟩ := hiL.subset (mem_range_self e)
    exact hiL.superset ⟨m + n, by rw [hΦL, ← hm, Int.cast_add]⟩
  choose A hA using hr
  have hAA : ∀ n e, A (-n) (A n e) = e := fun n e => hi.injective <| by
    rw [hA, hA, ← Φ.map_add]
    simp
  have hAc : ∀ n, Continuous (A n) := fun n => hi.continuous_iff.2 <|
    (Φ.continuous continuous_const hi.continuous).congr fun e => (hA n e).symm
  exact ⟨⟨⟨A 1, A (-1), hAA 1, fun e => by simpa using hAA (-1) e⟩, hAc 1, hAc (-1)⟩,
    fun γ e => hi.injective <| (hA 1 _).trans <| by rw [hiΓ, hΦΓ, ← hA, ← hiΓ]; rfl,
    fun e => by simpa using hA 1 e⟩

end FurtherTheorems.FibredClass
