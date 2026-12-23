/-
Thickened strata at the boundary.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ThickCone
import Canon.Lemmas.Manifold.BoundaryInverse

/-!
# Thickened strata at the boundary

A thickened stratum that ends on the boundary of the cobordism covers a neighbourhood of its points
there.  This is the inverse function theorem at a boundary point.

## Main results

* `FurtherTheory.GraphHQFT.IsThick.image_mem_nhds_end`: images of neighbourhoods are neighbourhoods.
-/

open Set Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- Near a point of a level in `F` the points that are not beyond the levels in `F` form a
half-space. -/
theorem eventually_mem_within {F : Set Bool} {e : Bool} (he : e ∈ F) {q : ℝ × ℝ × ℝ}
    (hq : q.2.1 = level e) :
    ∀ᶠ u in 𝓝 (0 : ℝ × ℝ × ℝ), q + u ∈ within F ↔ 0 ≤ cond e (-1) 1 * u.2.1 := by
  have hc : Continuous fun u : ℝ × ℝ × ℝ => |u.2.1| := by fun_prop
  have h : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ × ℝ), |u.2.1| < 1 :=
    hc.continuousAt.eventually_lt_const (by simp)
  filter_upwards [h] with u hu
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
  have hw : q + u ∈ within F ↔
      (false ∈ F → 0 ≤ q.2.1 + u.2.1) ∧ (true ∈ F → q.2.1 + u.2.1 ≤ 1) := Iff.rfl
  rw [hw, hq]
  cases e <;> simp [level, he]
  · exact fun _ _ => h₂.le
  · exact fun _ _ => by linarith

/-- A thickened stratum covers a neighbourhood of its points on the boundary. -/
theorem IsThick.image_mem_nhds_end {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {T : ℝ × ℝ × ℝ → W.W}
    (h : IsThick W F T) {e : Bool} (he : e ∈ F) {q : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (hqe : q.2.1 = level e) {B : Set (ℝ × ℝ × ℝ)} (hB : B ∈ 𝓝 q) :
    T '' (B ∩ within F) ∈ 𝓝 (T q) := by
  let ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ := (cond e (-1) 1 : ℝ) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let ℓ' : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let κ := extChartAt (𝓡∂ (2 + 1)) (T q)
  let τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => q + u
  have hτ : Tendsto τ (𝓝 0) (𝓝 q) := by
    have : Continuous τ := by fun_prop
    simpa [τ] using this.tendsto 0
  have hS : τ ⁻¹' within F ∈ 𝓝[{u | 0 ≤ ℓ u}] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_mem_within he hqe),
      self_mem_nhdsWithin] with u hu hu'
    exact hu.2 hu'
  have hT := h.contMDiffWithinAt hq
  have h₁ := contDiffWithinAt_extChartAt hT
  have h₂ := fderivWithin_extChartAt hT
  have h₃ : ContDiffWithinAt ℝ 1 (κ ∘ T ∘ τ) {u | 0 ≤ ℓ u} 0 := by
    refine ContDiffWithinAt.mono_of_mem_nhdsWithin ?_ hS
    refine ContDiffWithinAt.comp (0 : ℝ × ℝ × ℝ) (g := κ ∘ T) (t := within F) ?_ (by fun_prop)
      fun _ hu => hu
    change ContDiffWithinAt ℝ 1 (κ ∘ T) (within F) (q + 0)
    rw [add_zero]
    exact h₁.of_le (by simp)
  let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fderivWithin ℝ (κ ∘ T) (within F) q
  have hD : Function.Injective D := by
    have := h.injective_mfderivWithin hq
    rw [← h₂] at this
    exact this
  have h₄ : HasFDerivWithinAt (κ ∘ T ∘ τ) D {u | 0 ≤ ℓ u} 0 := by
    refine HasFDerivWithinAt.mono_of_mem_nhdsWithin ?_ hS
    have h₅ : HasFDerivWithinAt (κ ∘ T) D (within F) (τ 0) := by
      change HasFDerivWithinAt (κ ∘ T) D (within F) (q + 0)
      rw [add_zero]
      exact (h₁.differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact h₅.comp (0 : ℝ × ℝ × ℝ) ((hasFDerivAt_id _).const_add q).hasFDerivWithinAt fun _ hu => hu
  let A : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hD (by simp)).toContinuousLinearEquiv
  have hA : (A : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) = D :=
    ContinuousLinearMap.ext fun _ => rfl
  have hr : range (𝓡∂ (2 + 1)) = {u | 0 ≤ ℓ' u} := range_modelWithCornersEuclideanHalfSpace (2 + 1)
  have hτ' : Tendsto τ (𝓝[{u | 0 ≤ ℓ u}] 0) (𝓝[within F] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.mono_left nhdsWithin_le_nhds, hS⟩
  have hU : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] 0, τ u ∈ B ∩ within F ∧
      T (τ u) ∈ (chartAt (EuclideanHalfSpace (2 + 1)) (T q)).source ∧
      ((τ u).2.1 = level e → T (τ u) ∈ (𝓡∂ (2 + 1)).boundary W.W) := by
    obtain ⟨U, hU, hbU, -, -, H⟩ := h
    filter_upwards [hτ' (inter_mem
      (mem_nhdsWithin_of_mem_nhds (inter_mem hB (hU.mem_nhds (hbU hq)))) self_mem_nhdsWithin),
      hτ'.eventually (hT.continuousWithinAt.eventually_mem
        ((chartAt (EuclideanHalfSpace (2 + 1)) (T q)).open_source.mem_nhds (mem_chart_source _ _)))]
      with u hu hu'
    exact ⟨⟨hu.1.1, hu.2⟩, hu', fun h => (H _ ⟨hu.1.2, hu.2⟩).2.1.2 ⟨e, he, h⟩⟩
  have key := Manifold.HalfSpace.nhdsWithin_le_map_of_boundary ℓ ℓ' (e₀ := (0, cond e (-1) 1, 0)) ?_
    (map_zero ℓ) h₃ A (hA ▸ h₄) ?_ ?_ ?_
  · rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ (2 + 1)) (T q), hr, mem_map]
    have e₀ : (κ ∘ T ∘ τ) 0 = κ (T q) := congrArg (κ ∘ T) (add_zero q)
    rw [e₀] at key
    refine key (hU.mono fun u hu => ?_)
    refine ⟨τ u, hu.1, (κ.left_inv ?_).symm⟩
    rw [extChartAt_source]
    exact hu.2.1
  · cases e <;> simp [ℓ]
  · refine .of_forall fun u => ?_
    have : κ (T (τ u)) ∈ range (𝓡∂ (2 + 1)) := mem_range_self _
    rwa [hr] at this
  · refine hU.mono fun u hu h₀ => ?_
    refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hu.2.1).1 (hu.2.2 ?_)
    have h₅ : u.2.1 = 0 := by cases e <;> simpa [ℓ] using h₀
    change q.2.1 + u.2.1 = _
    rw [h₅, hqe, add_zero]
  · intro h₀
    have := congrArg
      (fun L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h₀
    simp [ℓ'] at this

end FurtherTheory.GraphHQFT
