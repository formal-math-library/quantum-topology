/-
Isomorphisms which keep coherent signs and move with the limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptLines

/-!
# Kept signs and moving isomorphisms

Isomorphisms of the unknowns and of the values may keep coherent signs of operators over a cylinder.
If the limits and the isomorphisms move, the signs stay kept.

## Main result

* `FurtherProofs.InstantonKnot.KeepsLine.moved`: **signs stay kept.**
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

variable {Z E F G H : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  [CompleteSpace H]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Moving isomorphisms carry an operator that moves a little to one with the same sign. -/
private theorem OrientsMoving.eventually_carried {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
    {D' : Z → G →L[ℝ] H} {𝒟' : Z → Set (G →L[ℝ] H)} {σ' : Z → BorderFunction G H}
    {a : Z → E ≃L[ℝ] G} {b : Z → F ≃L[ℝ] H} (h : IsMoving D 𝒟) (h' : OrientsMoving D' 𝒟' σ')
    (ha : Continuous fun z => (a z).symm.toContinuousLinearMap)
    (hb : Continuous fun z => (b z).toContinuousLinearMap)
    (hm : ∀ z, ∀ T ∈ 𝒟 z,
      (b z).toContinuousLinearMap ∘L T ∘L (a z).symm.toContinuousLinearMap ∈ 𝒟' z)
    {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟 z)
    (i : S.IsInvertible) : ∀ᶠ z' in 𝓝 z, σ' z' (carried (a z') (b z') (moved D z z' S)) =
      σ' z (carried (a z) (b z) S) := by
  obtain ⟨V, hV, h3⟩ := h'.exists_nhds z
  have h4 : Continuous fun z' => carried (a z') (b z') (moved D z z' S) :=
    (hb.prod_mapL ℝ continuous_const).clm_comp
      ((continuous_moved h.continuous z S).clm_comp (ha.prod_mapL ℝ continuous_const))
  have h5 := h4.tendsto z
  rw [moved_self] at h5
  obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1
    (isInvertible_carried (a := a z) (b := b z) i).eventually_nhds
  filter_upwards [hV, h5 (Metric.ball_mem_nhds _ hr)] with z' hz' h7
  refine h3 z' hz' z (mem_of_mem_nhds hV) ?_ ?_ fun R hR =>
    h6 R ((convex_ball _ r).segment_subset h7 (Metric.mem_ball_self hr) hR)
  · rw [corner_carried]
    exact hm z' _ (h.corner_moved_mem hS z')
  · rw [corner_carried]
    exact hm z _ hS

variable {𝓛 : Type*} {φ : 𝓛 → 𝓛} {a : Z → E ≃L[ℝ] E} {b : Z → F ≃L[ℝ] F}

/-- **Signs stay kept** while the limits and the isomorphisms move. -/
theorem KeepsLine.moved [PreconnectedSpace Z] {𝒟 : Z → 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {ς : Z → 𝓛 → 𝓛 → BorderFunction E F} {z₀ : Z} (h : KeepsLine φ (a z₀) (b z₀) (𝒟 z₀) (ς z₀))
    (hς : ∀ s t, ∃ D, OrientsMoving D (fun z => 𝒟 z s t) fun z => ς z s t)
    (ha : Continuous fun z => (a z).symm.toContinuousLinearMap)
    (hb : Continuous fun z => (b z).toContinuousLinearMap)
    (hm : ∀ {z s t T}, T ∈ 𝒟 z s t →
      (b z).toContinuousLinearMap ∘L T ∘L (a z).symm.toContinuousLinearMap ∈ 𝒟 z (φ s) (φ t))
    (z : Z) : KeepsLine φ (a z) (b z) (𝒟 z) (ς z) := by
  refine ⟨hm, fun {s t p q S} hS i => ?_⟩
  obtain ⟨D, hD⟩ := hς s t
  obtain ⟨D', hD'⟩ := hς (φ s) (φ t)
  have h1 (z : Z) : Orients (𝒟 z s t) ((ς z (φ s) (φ t)).carried (a z).symm (b z).symm) := by
    have h1 := (hD'.orients z).carried (a := (a z).symm) (b := (b z).symm) (hD'.isOperatorClass z)
    exact ⟨fun hS hS' => h1.mul_eq_sign (hm hS) (hm hS')⟩
  choose c hc hc' using fun z => (hD.orients z).exists_isMultiple (h1 z) (hD.isOperatorClass z)
  have h2 : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    obtain ⟨p, q, S, hS, i⟩ := (hD.isOperatorClass z).exists_isInvertible
    filter_upwards [(tendsto_moved hD.continuous z S).eventually i.eventually_nhds,
      hD.eventually_eq hS i, OrientsMoving.eventually_carried hD.toIsMoving hD' ha hb
        (fun z T => hm) hS i] with z' j e h3
    have h4 := (hc' z' _ (hD.corner_moved_mem hS z') j).symm.trans (h3.trans (hc' z S hS i))
    rw [e] at h4
    linear_combination ς z s t S * h4 - (c z' - c z) * (hD.orients z).mul_self hS i
  obtain ⟨p', q', S', hS', i'⟩ := (hD.isOperatorClass z₀).exists_isInvertible
  have h3 : ς z₀ (φ s) (φ t) (carried (a z₀) (b z₀) S') = c z₀ * ς z₀ s t S' := hc' z₀ S' hS' i'
  rw [h.sign_eq hS' i'] at h3
  have h4 : c z = 1 := by
    rw [h2.apply_eq_of_preconnectedSpace z z₀]
    linear_combination -ς z₀ s t S' * h3 - (c z₀ - 1) * (hD.orients z₀).mul_self hS' i'
  have h5 : ς z (φ s) (φ t) (carried (a z) (b z) S) = c z * ς z s t S := hc' z S hS i
  rw [h5, h4, one_mul]

end FurtherProofs.InstantonKnot
