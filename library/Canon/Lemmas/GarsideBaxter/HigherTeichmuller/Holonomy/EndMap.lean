/-
The points at infinity of two hyperbolic structures of one surface.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.EndPoint
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Separation

/-!
# The attracting points of two hyperbolic structures

A homeomorphism of the universal coverings of two hyperbolic structures, equivariant for their deck
transformations, matches the attracting points of the deck transformations: an element has an
attracting point for each structure, and neither linking nor coincidence of these points depends on
the structure.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsFreeRep.mul_crossValue_nonneg`
* `GarsideBaxter.HigherTeichmuller.IsFreeRep.crossValue_eq_zero_of_isEnd`
-/

open Set Topology Teichmuller Matrix
open scoped UpperHalfPlane MatrixGroups

namespace GarsideBaxter.HigherTeichmuller.IsFreeRep

open Anosov

variable {Γ : Type*} [Group Γ] {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)} {Δ₀ Δ₁ : Subgroup SL(2, ℝ)} {f : ℍ → ℍ}

/-- **Unlinked attracting points have unlinked images.** -/
theorem mul_crossValue_nonneg (h₀ : IsFreeRep ρ₀ Δ₀) (h₁ : IsFreeRep ρ₁ Δ₁) (hfc : Continuous f)
    (hfi : Function.Injective f) (hf : ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
      (N : PSL(2, ℝ)) = ρ₁ γ → ∀ z, f (M • z) = N • f z) {γ : Fin 4 → Γ} {a b : Fin 4 → Fin 2 → ℝ}
    (ha : ∀ i, IsEnd ρ₀ (γ i) (a i)) (hb : ∀ i, IsEnd ρ₁ (γ i) (b i))
    (h : 0 < crossValue (a 1) (a 0) * crossValue (a 3) (a 0) *
      (crossValue (a 1) (a 2) * crossValue (a 3) (a 2))) :
    0 ≤ crossValue (b 1) (b 0) * crossValue (b 3) (b 0) *
      (crossValue (b 1) (b 2) * crossValue (b 3) (b 2)) := by
  choose M hMΔ hM using fun i => h₀.exists_mem (γ i)
  choose N hNΔ hN using fun i => h₁.exists_mem (γ i)
  have hne : ∀ i, γ i ≠ 1 := fun i h1 => (ha i).2.1 (by rw [h1, map_one])
  choose u hu _ hMu using fun i => exists_orbit (h₀.smul_ne (hne i) (hM i)) .I
  exact mul_vecDet_nonneg_of_injective hfc hfi hu (fun i => pair_ne_zero (ha i).1)
    (fun i => pair_ne_zero (hb i).1)
    (fun i => (ha i).tendsto (hM i) (h₀.smul_ne (hne i) (hM i)) (hu i) (hMu i))
    (fun i => (hb i).tendsto (hN i) (h₁.smul_ne (hne i) (hN i)) (hfc.comp (hu i))
      fun t => by rw [hMu, hf _ _ _ (hM i) (hN i)]) h

/-- **A point at infinity of one structure gives a point of the other.**  Two elements that attract
to one point for the first structure do so for the second, unless their conjugates attract to points
of one side only of the geodesic between their attracting points. -/
theorem crossValue_eq_zero_of_isEnd (h₀ : IsFreeRep ρ₀ Δ₀) (h₁ : IsFreeRep ρ₁ Δ₁)
    (hfc : Continuous f) (hfi : Function.Injective f)
    (hf : ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
      ∀ z, f (M • z) = N • f z) {γ δ : Γ} {v w w' : Fin 2 → ℝ} (hγ : IsEnd ρ₀ γ v)
    (hδ : IsEnd ρ₀ δ v) (hγ' : IsEnd ρ₁ γ w) (hδ' : IsEnd ρ₁ δ w')
    (hside : crossValue w w' ≠ 0 → HasSideEnd ρ₁ γ δ w w' ∧ HasSideEnd ρ₁ δ γ w' w) :
    crossValue w w' = 0 := by
  by_contra hD
  have hswap : ∀ {x y : Fin 2 → ℝ}, crossValue x y ≠ 0 → crossValue y x ≠ 0 := fun h => by
    rw [crossValue_swap]
    exact neg_ne_zero.2 h
  have key : ∀ α ε u, ε = γ ∨ ε = δ → IsEnd ρ₁ (α * ε * α⁻¹) u → crossValue u w ≠ 0 →
      crossValue u w' ≠ 0 → ∃ a, IsEnd ρ₀ (α * ε * α⁻¹) a ∧ crossValue a v ≠ 0 := by
    intro α ε u hε hu hw hw'
    obtain ⟨M, -, hM⟩ := h₀.exists_mem α
    have hεv : IsEnd ρ₀ ε v := by rcases hε with rfl | rfl <;> assumption
    refine ⟨_, hεv.conj hM, fun h0 => ?_⟩
    have hc := h₀.commute hεv hM (by rw [crossValue_swap, h0, neg_zero])
    rw [← hc.eq, mul_inv_cancel_right] at hu
    rcases hε with rfl | rfl
    · exact hw (h₁.crossValue_eq_zero hu hγ')
    · exact hw' (h₁.crossValue_eq_zero hu hδ')
  obtain ⟨⟨α, ε, u, hε, hu, hpos⟩, β, ε', u', hε', hu', hpos'⟩ := hside hD
  obtain ⟨hu1, hu2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hpos.ne')
  obtain ⟨hu1', hu2'⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hpos'.ne')
  obtain ⟨a, ha, hav⟩ := key α ε u hε hu (hswap hu2) hu1
  obtain ⟨b, hb, hbv⟩ := key β ε' u' hε'.symm hu' hu1' (hswap hu2')
  have hX := h₀.mul_crossValue_nonneg h₁ hfc hfi hf (γ := ![γ, α * ε * α⁻¹, δ, β * ε' * β⁻¹])
    (a := ![v, a, v, b]) (b := ![w, u, w', u']) (by simp [Fin.forall_fin_succ, *])
    (by simp [Fin.forall_fin_succ, *]) (mul_self_pos.2 (mul_ne_zero hav hbv))
  have h2 := mul_pos hpos hpos'
  simp only [cons_val_zero, cons_val_one, cons_val] at hX
  rw [crossValue_swap w w', crossValue_swap u w, crossValue_swap u' w'] at h2
  linarith [mul_nonneg (sq_nonneg (crossValue w w')) hX]

end GarsideBaxter.HigherTeichmuller.IsFreeRep
