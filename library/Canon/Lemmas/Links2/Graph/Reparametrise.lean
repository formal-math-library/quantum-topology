import Canon.Lemmas.Links2.Graph.Realization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Running through the edges of a graph at another speed

A homeomorphism of the unit interval that fixes the ends and commutes with the reflection in the
midpoint gives a homeomorphism of the geometric realization of every graph, which moves each point
within its edge.

## Main definitions

* `Published2.Graph.Realization.reparametrise`: this homeomorphism.
* `Published2.Graph.Realization.pendulum`: the homeomorphism that runs through each edge like a
  pendulum.
-/

open unitInterval

namespace Published2.Graph.Realization

variable {V L : Type*} (Γ : LinkGraph V L)

/-- The homeomorphism of the geometric realization of a graph that carries the point at the time `t`
of each oriented edge to the point at the time `s t` of the same edge. -/
def reparametrise (s : I ≃ₜ I) (h : s 0 = 0) (hs : ∀ t, s (σ t) = σ (s t)) :
    Realization Γ ≃ₜ Realization Γ where
  toFun := lift (vertex Γ) (fun e t => edgePoint Γ e (s t)) (fun e => by rw [h, edgePoint_zero])
    (fun e t => by rw [hs, edgePoint_reverse]) (fun e => (continuous_edgePoint e).comp s.continuous)
  invFun := lift (vertex Γ) (fun e t => edgePoint Γ e (s.symm t))
    (fun e => by rw [s.symm_apply_eq.2 h.symm, edgePoint_zero])
    (fun e t => by
      rw [s.symm_apply_eq.2 (by rw [hs, s.apply_symm_apply] : σ t = s (σ (s.symm t))),
        edgePoint_reverse])
    (fun e => (continuous_edgePoint e).comp s.symm.continuous)
  left_inv x := by
    rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · rfl
    · exact congrArg (edgePoint Γ e) (s.symm_apply_apply t)
  right_inv x := by
    rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · rfl
    · exact congrArg (edgePoint Γ e) (s.apply_symm_apply t)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- The motion of a pendulum from one end of the unit interval to the other. -/
private noncomputable def swing : I ≃ₜ I where
  toFun t := ⟨(1 - Real.cos (Real.pi * t)) / 2, by
    constructor <;>
      linarith [Real.neg_one_le_cos (Real.pi * t), Real.cos_le_one (Real.pi * t)]⟩
  invFun t := ⟨Real.arccos (1 - 2 * t) / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_nonneg,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  left_inv t := Subtype.ext (by
    have h : 1 - 2 * ((1 - Real.cos (Real.pi * t)) / 2) = Real.cos (Real.pi * t) := by ring
    simp only [h]
    rw [Real.arccos_cos (mul_nonneg Real.pi_nonneg t.2.1)
      (mul_le_of_le_one_right Real.pi_nonneg t.2.2), mul_div_cancel_left₀ _ Real.pi_ne_zero])
  right_inv t := Subtype.ext (by
    simp only [mul_div_cancel₀ _ Real.pi_ne_zero]
    rw [Real.cos_arccos (by linarith [t.2.2]) (by linarith [t.2.1])]
    ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism of the geometric realization of a graph that runs through each edge like a
pendulum: the point at the time `t` goes to the point at the time `(1 - cos (π t)) / 2`. -/
noncomputable def pendulum : Realization Γ ≃ₜ Realization Γ :=
  reparametrise Γ swing (Subtype.ext (by simp [swing])) fun t => Subtype.ext (by
    have h : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
    simp only [swing, coe_symm_eq, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, h,
      Real.cos_pi_sub]
    ring)

end Published2.Graph.Realization
