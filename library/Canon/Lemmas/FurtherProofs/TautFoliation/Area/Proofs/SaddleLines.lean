/-
Flattened one-forms along the orbits between the saddles.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.InnerParts
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.OuterPieces

/-!
# Flattened one-forms along the orbits between the saddles

An orbit of the flow changed near the discs that runs from a saddle of index one to one of index two
meets no inner part of a box.  So a flattened one-form is closed near it.

## Main results

* `FurtherProofs.TautFoliation.IsFlattened.eventually_of_saddles`
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField FurtherProofs.TautFoliation.RimField.FlowBoxes
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : ℕ} {B : FlowBoxes M N} {l l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : ℝ}

/-- **Along the orbits between the saddles** a flattened one-form is closed. -/
theorem IsFlattened.eventually_of_saddles (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s)
    (hker : ∀ x (v : Space), Manifold.extDeriv (𝓡 3) l x ![B.field x, v] = 0) {ψ : ℝ → M → M}
    (hψ : IsFlowOf ψ B.newField) {p q x : M} (hp : p ∈ B.zerosOf 1) (hq : q ∈ B.zerosOf 2)
    (hx : Tendsto (fun t => ψ t x) atBot (𝓝 p)) (hx' : Tendsto (fun t => ψ t x) atTop (𝓝 q)) :
    ∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡 3) l₀ y = 0 := by
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨j, w', hw', rfl⟩ := mem_iUnion.1 hq
  refine h.eventually_of_notMem_innerParts hs hB hker hψ hw.1 hx fun t _ ht => ?_
  obtain ⟨k, hk, hk1, hk2⟩ := mem_iUnion.1 ht
  have hδ := B.halfHeight_pos
  have hn : ‖(B.coord k (ψ t x)).1‖ < 1 := by
    have h1 := B.normSq_coord k (ψ t x)
    have h2 := B.isThreshold.sq_lt
    have h3 := B.isThreshold.one_lt
    have h4 := B.thickness_pos
    rw [normSq_eq_norm_sq] at h1
    have h5 : B.radius ^ 2 * (B.chart k (ψ t x) 0 ^ 2 + B.chart k (ψ t x) 1 ^ 2) < 1 := by
      nlinarith
    nlinarith [norm_nonneg (B.coord k (ψ t x)).1]
  have h2 : |(B.coord k (ψ t x)).2| ≤ 2 := by
    have h3 : (B.coord k (ψ t x)).2 = 2 / B.halfHeight * B.chart k (ψ t x) 2 := rfl
    rw [h3, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hδ]
    linarith
  rw [abs_le] at h2
  have hne : ∀ {a : ℝ} {m : Fin N} {v : ℂ}, a ∈ Icc (-2) 2 → a ≠ 0 → ‖v‖ = 1 →
      B.point k (0, a) ≠ B.point m (v, 0) := fun ha ha0 hv h3 =>
    ha0 (congrArg Prod.snd (eq_of_point_eq (B.mem_box_axis ha) (B.mem_box_rim hv) h3).2)
  rcases le_total (B.coord k (ψ t x)).2 0 with h0 | h0
  · exact hne (by norm_num) (by norm_num) hw'.1 (tendsto_nhds_unique (tendsto_of_flow hψ
      (B.point_coord k hk ▸ tendsto_sink_of_norm_lt hψ k hn ⟨h2.1, h0⟩)) hx')
  · have h3 := (tendsto_source_of_norm_lt hψ k hn ⟨h0, h2.2⟩).comp
      (tendsto_atBot_add_const_right atBot (-t) tendsto_id)
    refine hne (by norm_num) one_ne_zero hw.1 (tendsto_nhds_unique (h3.congr fun u => ?_) hx)
    rw [Function.comp_apply, B.point_coord k hk, ← hψ.map_add]
    simp

end FurtherProofs.TautFoliation

end
