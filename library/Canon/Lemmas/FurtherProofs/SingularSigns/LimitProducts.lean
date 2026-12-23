/-
Products of limits of good elements in stronger sizes.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.Limits
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Products of limits in stronger sizes

A product of good elements of two Banach spaces whose size is bounded by the product of their sizes
extends to the limits of good elements in these sizes.

## Main results

* `FurtherProofs.Orbifold.limitSpace_mono`, `FurtherProofs.Orbifold.mem_limitSpace_of_le`:
  weaker sizes.
* `FurtherProofs.Orbifold.map₂_mem_limitSpace`: **products.**
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {U U' V W W' E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup E] [NormedSpace ℝ E] {i : U →ₗ[ℝ] W} {i' : U' →ₗ[ℝ] W'}
  {j : V →ₗ[ℝ] E} {ν μ : Seminorm ℝ U} {ν' : Seminorm ℝ U'} {ρ : Seminorm ℝ V} {x : W} {x' : W'}

/-- Limits in a size are limits in every smaller size. -/
theorem limitSpace_mono (h : ν ≤ μ) : limitSpace i μ ≤ limitSpace i ν := fun _ ⟨u, hu⟩ =>
  ⟨u, hu.tendsto, squeeze_zero (fun _ => apply_nonneg _ _) (fun _ => h _) hu.tendsto_sub⟩

/-- Everything is a limit in a size which is bounded by the norm. -/
theorem mem_limitSpace_of_le (h : DenseRange i) {C : ℝ} (hC : ∀ u, ν u ≤ C * ‖i u‖) (x : W) :
    x ∈ limitSpace i ν := by
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (h x)
  choose u hu using hy
  obtain rfl : y = fun n => i (u n) := funext fun n => (hu n).symm
  have h1 : Tendsto (fun n : ℕ × ℕ => ‖i (u n.1 - u n.2)‖) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa using ((hyx.comp tendsto_fst).sub (hyx.comp tendsto_snd)).norm
  exact ⟨u, hyx, squeeze_zero (fun _ => apply_nonneg _ _) (fun _ => hC _)
    (by simpa using h1.const_mul C)⟩

/-- **Products of limits.** -/
theorem map₂_mem_limitSpace (hj : Function.Injective j) {B : W →L[ℝ] W' →L[ℝ] E} {K : ℝ}
    (hB : ∀ u u', ∃ v, B (i u) (i' u') = j v ∧ ρ v ≤ K * (ν u * ν' u'))
    (hx : x ∈ limitSpace i ν) (hx' : x' ∈ limitSpace i' ν') : B x x' ∈ limitSpace j ρ := by
  choose g hg hgν using hB
  obtain ⟨u, hu⟩ := hx
  obtain ⟨u', hu'⟩ := hx'
  have h1 (a b : U) (a' b' : U') : g a a' - g b b' = g (a - b) a' + g b (a' - b') := hj <| by
    simp only [map_sub, map_add, ← hg, sub_apply]
    abel
  obtain ⟨c, hc⟩ := hu.exists_tendsto
  obtain ⟨c', hc'⟩ := hu'.exists_tendsto
  refine ⟨fun n => g (u n) (u' n), ?_, squeeze_zero (fun _ => apply_nonneg ρ _) (fun n =>
    (congrArg ρ (h1 _ _ _ _)).trans_le ((map_add_le_add ρ _ _).trans (add_le_add (hgν _ _)
      (hgν _ _)))) ?_⟩
  · simp only [← hg]
    exact (B.isBoundedBilinearMap.continuous.tendsto (x, x')).comp
      (hu.tendsto.prodMk_nhds hu'.tendsto)
  · have h2 := hu.tendsto_sub
    have h3 := hu'.tendsto_sub
    rw [← prod_atTop_atTop_eq] at h2 h3 ⊢
    simpa using ((h2.mul (hc'.comp tendsto_fst)).const_mul K).add
      (((hc.comp tendsto_snd).mul h3).const_mul K)

end FurtherProofs.Orbifold
