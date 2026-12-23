/-
Equivariant metrics of a flat bundle over a flow space are comparable.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Orbits
import Canon.FurtherNotions.AnosovFlow.Representation

/-!
# Equivariant metrics over a flow space

Let a homomorphism of a word-hyperbolic group to `PGL_m(ℝ)` be given.  As the group acts cocompactly
on a flow space, any two equivariant metrics of the flat bundle are comparable.  So the flow
contracts vectors against others for all of them as soon as it does so for one.

## Main results

* `FurtherNotions.FlowSpace.IsEquivariantMetric.exists_le_mul`
* `FurtherNotions.FlowSpace.IsEquivariantMetric.exists_contraction`
-/

open FockGoncharov Matrix FurtherNotions.Anosov
open scoped MatrixGroups

namespace FurtherNotions.FlowSpace.IsEquivariantMetric

variable {G : Type*} [Group G] {S : Set G} {Φ : FurtherNotions.FlowSpace S} {m : ℕ} {ρ : G →* RealPGL m}
  {N N' : Φ.Point → Seminorm ℝ (Fin m → ℝ)} (h : Φ.IsEquivariantMetric ρ N)
  (h' : Φ.IsEquivariantMetric ρ N')

include h h'

/-- **Two equivariant metrics are comparable.** -/
theorem exists_le_mul : ∃ C, 0 ≤ C ∧ ∀ u v, N' u v ≤ C * N u v := by
  obtain ⟨F, -, hF⟩ := exists_cocompactFlow Φ
  obtain ⟨C, hC⟩ := (F.isCompact_core.prod
    (isCompact_sphere (0 : Fin m → ℝ) 1)).exists_bound_of_continuousOn
      (f := fun q => N' q.1 q.2 / N q.1 q.2) <|
        h'.2.1.continuousOn.div h.2.1.continuousOn fun q hq hq0 => by
          simp [h.1 _ _ hq0] at hq
  have h1 : ∀ x ∈ F.core, ∀ v, N' x v ≤ max C 0 * N x v := fun x hx v => by
    by_cases hv : v = 0
    · simp [hv]
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h2 := (le_abs_self _).trans (hC (x, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hv'.ne']⟩)
    have h3 : 0 < N x v := (apply_nonneg _ _).lt_of_ne fun h0 => hv (h.1 x v h0.symm)
    rw [map_smul_eq_mul, map_smul_eq_mul, mul_div_mul_left _ _ (by simp [hv]), div_le_iff₀ h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3.le)
  refine ⟨max C 0, le_max_right _ _, fun x v => ?_⟩
  obtain ⟨γ, hγ⟩ := F.exists_mem_tile x
  obtain ⟨A, hA⟩ := exists_mem_liftGroup ρ γ
  have h2 := h1 _ hγ (A⁻¹.val *ᵥ v)
  rwa [← h.2.2 γ A hA.1 hA.2, ← h'.2.2 γ A hA.1 hA.2, ← hF, Homeomorph.apply_symm_apply,
    mulVec_mulVec, Units.mul_inv, one_mulVec] at h2

/-- **The flow contracts vectors against others** for all equivariant metrics if it does so for
one. -/
theorem exists_contraction {r : Φ.Point → (Fin m → ℝ) → (Fin m → ℝ) → Prop} {c C : ℝ}
    (hr : ∀ x t, 0 ≤ t → ∀ v w, r x v w → N (Φ.flow t x) v * N x w ≤
      C * Real.exp (-c * t) * (N x v * N (Φ.flow t x) w)) :
    ∃ C', ∀ x t, 0 ≤ t → ∀ v w, r x v w → N' (Φ.flow t x) v * N' x w ≤
      C' * Real.exp (-c * t) * (N' x v * N' (Φ.flow t x) w) := by
  obtain ⟨K, hK0, hK⟩ := h.exists_le_mul h'
  obtain ⟨L, hL0, hL⟩ := h'.exists_le_mul h
  refine ⟨K ^ 2 * |C| * L ^ 2, fun x t ht v w hvw => ?_⟩
  calc N' (Φ.flow t x) v * N' x w ≤ K * N (Φ.flow t x) v * (K * N x w) :=
        mul_le_mul (hK _ _) (hK _ _) (apply_nonneg _ _) (by positivity)
    _ = K ^ 2 * (N (Φ.flow t x) v * N x w) := by ring
    _ ≤ K ^ 2 * (|C| * Real.exp (-c * t) * (L * N' x v * (L * N' (Φ.flow t x) w))) := by
        refine mul_le_mul_of_nonneg_left ((hr x t ht v w hvw).trans ?_) (by positivity)
        gcongr
        · exact le_abs_self C
        · exact hL _ _
        · exact hL _ _
    _ = _ := by ring

end FurtherNotions.FlowSpace.IsEquivariantMetric
