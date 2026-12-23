/-
The integer levels of a covering cover the fibre of a map to the circle.
-/
import Canon.Lemmas.FiniteGauge.BaseChange
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The covering of a fibre

Lift a map to the circle to a real function `L` on a covering.  The points where `L` is an integer
cover the fibre of the map, with the same group.

## Main result

* `FurtherTheorems.FibredClass.exists_levelCovering`
-/

open Set Topology
open scoped Real

universe u

namespace FurtherTheorems.FibredClass

variable {N S Γ : Type*} {X : Type u} [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace X]
  {L : C(X, ℝ)}

/-- **The covering of a fibre.**  Let `L` be a real lift of a map to the circle to a covering.  The
points where `L` is an integer cover the fibre over `1`, with the same group. -/
theorem exists_levelCovering [Group Γ] [MulAction Γ X] {p : C(X, N)}
    (hp : IsQuotientCoveringMap p Γ) {f : N → Circle}
    (hL : ∀ x, Circle.exp (2 * π * L x) = f (p x)) {ι : S → N} (hι : IsEmbedding ι)
    (hrange : range ι = f ⁻¹' {1}) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction Γ E) (i : E → X) (q : E → S),
      IsClosedEmbedding i ∧ range i = L ⁻¹' range ((↑) : ℤ → ℝ) ∧
      (∀ (γ : Γ) e, i (γ • e) = γ • i e) ∧ IsQuotientCoveringMap q Γ ∧ ∀ e, ι (q e) = p (i e) := by
  have h : p ⁻¹' range ι = L ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    rw [hrange, mem_preimage, mem_preimage, mem_singleton_iff, ← hL, Circle.exp_eq_one,
      mem_preimage]
    refine exists_congr fun m => ?_
    rw [eq_comm, mul_comm (m : ℝ), mul_right_inj' Real.two_pi_pos.ne']
  exact ⟨p ⁻¹' range ι, inferInstance, hp.mulActionPreimage _, Subtype.val,
    hι.toHomeomorph.symm ∘ (range ι).restrictPreimage p,
    (h ▸ Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      L.continuous).isClosedEmbedding_subtypeVal, Subtype.range_coe.trans h, fun _ _ => rfl,
    @IsQuotientCoveringMap.homeomorph_comp _ _ _ _ _ _ _ (hp.mulActionPreimage _)
      (hp.restrictPreimage (range ι)) _ _ _,
    fun e => congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)⟩

end FurtherTheorems.FibredClass
