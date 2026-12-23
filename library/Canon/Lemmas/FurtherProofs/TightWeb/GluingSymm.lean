/-
Exchanging the two vertices of a gluing.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Complement

/-!
# Exchanging the two vertices

When the spheres round two vertices are glued, the two vertices may be exchanged.

## Main results

* `FurtherProofs.TightWeb.IsGluing.symm`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N] [TopologicalSpace N']
  [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'} {b : Bool → Space → N}
  {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

/-- The two vertices may be exchanged. -/
theorem IsGluing.symm (h : IsGluing K V K' V' b A q) :
    IsGluing K V K' V' (fun s => b !s) A.symm q := by
  have ho : outside (fun s => b !s) = outside b := congrArg compl
    (Bool.involutive_not.surjective.iUnion_comp fun s => b s '' closedBall 0 (1 / 2))
  refine ⟨fun s => h.isConeChart _, h.disjoint.symm, ?_, ho ▸ h.isLocalDiffeomorphOn,
    ho ▸ h.image_outside, fun x hx y hy => ?_, fun x hx => h.mem_web x (ho ▸ hx),
    fun x hx => h.mem_vertices x (ho ▸ hx)⟩
  · conv_lhs => rw [← h.image_tripod]
    rw [← image_comp]
    simp
  · rw [ho] at hx hy
    rw [h.eq_iff x hx y hy]
    have hz : ∀ (B : Space ≃ₗᵢ[ℝ] Space) {z : Space}, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 →
        ‖turn B z‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧ turn B.symm (turn B z) = z := fun B z hz => by
      have h0 : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
      refine ⟨?_, turn_symm_turn B (norm_pos_iff.1 h0)⟩
      rw [norm_turn, mem_Ioo, one_div, inv_lt_inv₀ two_pos h0, inv_lt_comm₀ h0 two_pos]
      exact ⟨hz.2, by simpa using hz.1⟩
    refine or_congr_right ⟨fun ⟨z, hzn, hxy⟩ => ⟨turn A z, (hz A hzn).1, ?_⟩,
      fun ⟨z, hzn, hxy⟩ => ⟨turn A.symm z, (hz A.symm hzn).1, ?_⟩⟩
    · rw [(hz A hzn).2]
      exact hxy.symm.imp And.symm And.symm
    · have := (hz A.symm hzn).2
      rw [A.symm_symm] at this
      rw [this]
      exact hxy.symm.imp And.symm And.symm

/-- The shells round the two vertices are glued by the turned inversion. -/
theorem IsGluing.map_turn (h : IsGluing K V K' V' b A q) {z : Space}
    (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2) : q (b true (turn A z)) = q (b false z) := by
  have h0 : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
  refine ((h.eq_iff _ ((h.mem_outside_iff _ _).2 hz.1) _ ((h.mem_outside_iff _ _).2 ?_)).2
    (Or.inr ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩)).symm
  rw [norm_turn, one_div, inv_lt_inv₀ two_pos h0]
  exact hz.2

end FurtherProofs.TightWeb
