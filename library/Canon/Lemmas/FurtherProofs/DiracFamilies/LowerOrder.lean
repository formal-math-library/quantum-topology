/-
Powers of a solvable operator with terms of lower order are invertible when they are injective.
-/
import Canon.Lemmas.Analysis.CompactPerturbation
import Canon.Lemmas.SpectralFlow.RegularScale.RegularSolutions

/-!
# Terms of lower order

Let `A` be the shift of a solvable operator, `B` a linear map that is bounded from order `m + r`
to order `m` for every `m`, and let each point of all orders be a smooth section.  If
`A ^ (r + 1) + B` has no kernel, it is bijective on the smooth sections, and its inverse gains
`r + 1` orders.

## Main results

* `SpectralFlow.SolvableOperator.exists_inverse_of_lowerOrder`: the inverse.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {r : ℕ} {L B : End ℝ S}

/-- The extension of the operator from order `m + 1 + r` to order `m`. -/
def lowerOrderMap (hB : ∀ m, hT.IsScaleBounded (m + r) m B) (m : ℕ) :
    Completion S →L[ℝ] Completion S :=
  ContinuousLinearMap.id ℝ (Completion S) + hT.inclusion.comp (scaleMap (hB (m + 1)))

variable (hL : ∀ u, L u = (hT.shiftEquiv ^ (r + 1)) u + B u)
  (hB : ∀ m, hT.IsScaleBounded (m + r) m B)

include hL

/-- The extension on smooth sections. -/
theorem lowerOrderMap_embed (m : ℕ) (u : S) :
    hT.lowerOrderMap hB m (hT.embed (m + 1 + r) u) = hT.embed m (L u) := by
  have h1 : hT.embed (m + 1 + r) u = hT.embed m ((hT.shiftEquiv ^ (r + 1)) u) := by
    rw [embed_apply, embed_apply, ← LinearEquiv.mul_apply, ← pow_add,
      show m + 1 + r = m + (r + 1) by omega]
  rw [lowerOrderMap, add_apply, ContinuousLinearMap.comp_apply, scaleMap_embed, inclusion_embed,
    ContinuousLinearMap.id_apply, h1, hL, map_add]

/-- The extensions to neighbouring orders are compatible. -/
theorem inclusion_lowerOrderMap (m : ℕ) (x : Completion S) :
    hT.inclusion (hT.lowerOrderMap hB (m + 1) x) = hT.lowerOrderMap hB m (hT.inclusion x) := by
  have h : hT.inclusion.comp (hT.lowerOrderMap hB (m + 1)) =
      (hT.lowerOrderMap hB m).comp hT.inclusion :=
    ext_embed (hT := hT) (m := m + 1 + 1 + r) fun u => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hT.lowerOrderMap_embed hL hB, inclusion_embed, show m + 1 + 1 + r = m + 1 + r + 1 by omega,
        inclusion_embed, hT.lowerOrderMap_embed hL hB]
  exact congrArg (fun f : Completion S →L[ℝ] Completion S => f x) h

/-- **Regularity.**  A point whose image gains `n` orders gains them itself. -/
theorem mem_range_inclusion_pow_of_lowerOrderMap (n m : ℕ) {x : Completion S}
    (hx : hT.lowerOrderMap hB m x ∈ (hT.inclusion ^ n).range) :
    x ∈ (hT.inclusion ^ n).range := by
  induction n generalizing m x with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := hx
    have hy' : hT.inclusion ((hT.inclusion ^ n) y) = hT.lowerOrderMap hB m x := by
      rw [← hy, pow_succ', ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
    set x₁ := (hT.inclusion ^ n) y - scaleMap (hB (m + 1)) x with hx₁
    have hxx : hT.inclusion x₁ = x := by
      rw [hx₁, map_sub, hy', lowerOrderMap, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, add_sub_cancel_right]
    have hinj : Function.Injective hT.inclusion := by
      simpa only [pow_one] using hT.injective_inclusion_pow 1
    obtain ⟨z, hz⟩ := ih (m + 1) (x := x₁) ⟨y, hinj (by
      rw [hT.inclusion_lowerOrderMap hL hB, hxx, ← hy']
      rfl)⟩
    refine ⟨z, ?_⟩
    rw [pow_succ', ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
    exact (congrArg hT.inclusion hz).trans hxx

/-- **Terms of lower order.**  If each point of all orders is a smooth section, an injective power
of the shift with a term of lower order is invertible on the smooth sections, and the inverse
gains all orders of the power. -/
theorem exists_inverse_of_lowerOrder (hB : ∀ m, hT.IsScaleBounded (m + r) m B)
    (hS : ∀ (m : ℕ) (x : Completion S), (∀ n, x ∈ (hT.inclusion ^ n).range) →
      ∃ p, hT.embed m p = x) (hinj : ∀ u, L u = 0 → u = 0) :
    ∃ G : End ℝ S, (∀ u, L (G u) = u) ∧ (∀ u, G (L u) = u) ∧
      ∀ m, hT.IsScaleBounded m (m + 1 + r) G := by
  have hinj' : ∀ m, Function.Injective (hT.lowerOrderMap hB m) := fun m => by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨p, rfl⟩ := hS (m + 1 + r) x fun n =>
      hT.mem_range_inclusion_pow_of_lowerOrderMap hL hB n m ⟨0, by rw [hx, map_zero]⟩
    rw [hT.lowerOrderMap_embed hL hB] at hx
    rw [hinj p (hT.embed_injective m (hx.trans (map_zero _).symm)), map_zero]
  have hbij : ∀ m, Function.Bijective (hT.lowerOrderMap hB m) := fun m =>
    ContinuousLinearMap.bijective_add_of_isCompactOperator
      (ContinuousLinearEquiv.refl ℝ (Completion S))
      (hT.isCompactOperator_inclusion.comp_clm (scaleMap (hB (m + 1)))) (hinj' m)
  have hLbij : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).mpr hinj, fun f => ?_⟩
    obtain ⟨x, hx⟩ := (hbij 0).2 (hT.embed 0 f)
    obtain ⟨p, rfl⟩ := hS (0 + 1 + r) x fun n =>
      hT.mem_range_inclusion_pow_of_lowerOrderMap hL hB n 0
        (hx ▸ hT.embed_mem_range_inclusion_pow 0 n f)
    exact ⟨p, hT.embed_injective 0 ((hT.lowerOrderMap_embed hL hB 0 p).symm.trans hx)⟩
  set e := LinearEquiv.ofBijective L hLbij with he
  refine ⟨e.symm.toLinearMap, fun u => e.apply_symm_apply u, fun u => e.symm_apply_apply u,
    fun m => ?_⟩
  set E := ContinuousLinearEquiv.ofBijective (hT.lowerOrderMap hB m)
    (LinearMap.ker_eq_bot.mpr (hinj' m)) (LinearMap.range_eq_top.mpr (hbij m).2) with hE
  refine ⟨‖(E.symm : Completion S →L[ℝ] Completion S)‖, fun u => ?_⟩
  rw [← norm_embed, ← norm_embed]
  refine le_of_eq_of_le (congrArg norm ?_)
    ((E.symm : Completion S →L[ℝ] Completion S).le_opNorm (hT.embed m u))
  refine E.injective ((hT.lowerOrderMap_embed hL hB m _).trans ?_)
  rw [ContinuousLinearEquiv.coe_coe, E.apply_symm_apply]
  exact congrArg _ (e.apply_symm_apply u)

end SpectralFlow.SolvableOperator
