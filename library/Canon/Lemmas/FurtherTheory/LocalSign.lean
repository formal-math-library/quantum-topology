/-
The local sign is unique, and what continuity at the point adds to it.
-/
import Canon.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Topology.ConeExtension

/-!
# Uniqueness and continuity of local signs

A map has at most one local sign at a point, whatever the map: two automorphisms relative to
which it has local degree one differ by an automorphism of positive determinant. A map with a
sign at a point is continuous there exactly when it stays in the chart near the point; it is then
continuous near the point and takes its value there only once.

## Main results

* `FurtherTheory.det_pos_of_preserves_comp`, `FurtherTheory.hasLocalSign_unique`.
* `FurtherTheory.continuousAt_iff_eventually_mem_source`,
  `FurtherTheory.eventually_continuousAt_of_hasLocalSign`,
  `FurtherTheory.eventually_ne_of_hasLocalSign`.
-/

open Filter Topology Metric Module
open scoped Manifold

noncomputable section

namespace FurtherTheory

/-- If a map and its composite with a linear automorphism both have local degree one at a point,
then the automorphism has positive determinant. -/
theorem det_pos_of_preserves_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E} {x : E} (L : E ≃L[ℝ] E)
    (hg : IsOrientationPreservingAt g x) (hLg : IsOrientationPreservingAt (L ∘ g) x) :
    0 < LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) := by
  refine ((L : E →L[ℝ] E).isOrientationPreservingAt_iff_det_pos x).1 ?_
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hom⟩ := hg
  obtain ⟨-, δ, hδ, φ', ψ', hφ', hψ', hom'⟩ := hLg
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hom₁⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hom (min_le_left ε δ)
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hom₂⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ' hψ' hom' (min_le_right ε δ)
  let Λ : C({z : E // z ≠ 0}, {z : E // z ≠ 0}) :=
    ⟨fun z => ⟨L (z : E), L.map_ne_zero_iff.2 z.2⟩,
      (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have e : Λ.comp φ₁ = φ₂ := by
    ext y
    change L (φ₁ y : E) = (φ₂ y : E)
    rw [hφ₁, hφ₂, map_sub]
    rfl
  refine ⟨L.continuous.continuousAt, min ε δ, lt_min hε hδ, Λ.comp ψ₁, ψ₂, fun y => ?_, hψ₂,
    (((ContinuousMap.Homotopic.refl Λ).comp hom₁.symm).trans (e ▸ .refl _)).trans hom₂⟩
  change L (ψ₁ y : E) = L (y : E) - L x
  rw [hψ₁, map_sub]

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s s' : ℤ}

/-- Two automorphisms whose comparison has positive determinant give one sign. -/
private theorem sign_eq {w u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (A A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : 0 < LinearMap.det (A.trans A'.symm).toLinearMap)
    (hA : s = 1 ∧ _root_.Orientation.map _ A w = u ∨ s = -1 ∧ _root_.Orientation.map _ A w = -u)
    (hA' : s' = 1 ∧ _root_.Orientation.map _ A' w = u ∨
      s' = -1 ∧ _root_.Orientation.map _ A' w = -u) : s = s' := by
  have h := (_root_.Orientation.map_eq_iff_det_pos w (A.trans A'.symm) (Fintype.card_fin _)).2 hdet
  rw [Manifold.Orientation.map_trans_apply, ← _root_.Orientation.map_symm,
    Equiv.symm_apply_eq] at h
  rcases hA with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases hA' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩
  · rfl
  · exact absurd (e.symm.trans (h.trans e')) (Module.Ray.ne_neg_self _)
  · exact absurd (e'.symm.trans (h.symm.trans e)) (Module.Ray.ne_neg_self _)
  · rfl

/-- A map has at most one local sign at a point. -/
theorem hasLocalSign_unique (h : o.HasLocalSign f y s) (h' : o.HasLocalSign f y s') : s = s' := by
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨A', hA', hop'⟩ := h'
  exact sign_eq A A' (det_pos_of_preserves_comp (A.trans A'.symm).toContinuousLinearEquiv hop
    (hop'.congr (Eventually.of_forall fun z => by simp))) hA hA'

/-- A map with a local sign at a point is continuous there exactly when it stays, near the
point, in the chart at its value. -/
theorem continuousAt_iff_eventually_mem_source (h : o.HasLocalSign f y s) :
    ContinuousAt f y ↔ ∀ᶠ z in 𝓝 y, f z ∈ (extChartAt I (f y)).source := by
  refine ⟨fun hc => hc.preimage_mem_nhds (extChartAt_source_mem_nhds (f y)), fun hs => ?_⟩
  obtain ⟨A, -, hop⟩ := h
  have hchart : ContinuousAt (fun z => extChartAt I (f y) (f z)) y :=
    (A.toContinuousLinearEquiv.continuous.continuousAt.comp hop.1).congr
      (Eventually.of_forall fun z => A.apply_symm_apply _)
  refine (ContinuousAt.comp (g := (extChartAt I (f y)).symm)
    (f := fun z => extChartAt I (f y) (f z)) (continuousAt_extChartAt_symm (f y)) hchart).congr ?_
  filter_upwards [hs] with z hz using (extChartAt I (f y)).left_inv hz

/-- A map continuous at a point and with a local sign there is continuous near the point. -/
theorem eventually_continuousAt_of_hasLocalSign (hc : ContinuousAt f y)
    (h : o.HasLocalSign f y s) : ∀ᶠ z in 𝓝 y, ContinuousAt f z := by
  obtain ⟨A, -, hop⟩ := h
  filter_upwards [hop.eventually_continuousAt,
    eventually_eventually_nhds.2 (hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (f y)))]
    with z hz hsrc
  have hchart : ContinuousAt (fun w => extChartAt I (f y) (f w)) z :=
    (A.toContinuousLinearEquiv.continuous.continuousAt.comp hz).congr
      (Eventually.of_forall fun w => A.apply_symm_apply _)
  refine (ContinuousAt.comp (g := (extChartAt I (f y)).symm)
    (f := fun w => extChartAt I (f y) (f w)) (continuousAt_extChartAt_symm' hsrc.self_of_nhds)
      hchart).congr ?_
  filter_upwards [hsrc] with w hw using (extChartAt I (f y)).left_inv hw

/-- A map with a local sign at a point takes its value there only at that point, nearby. -/
theorem eventually_ne_of_hasLocalSign (h : o.HasLocalSign f y s) :
    ∀ᶠ z in 𝓝[≠] y, f z ≠ f y := by
  obtain ⟨A, -, hop⟩ := h
  filter_upwards [hop.eventually_ne] with z hz e
  exact hz (by rw [e])

end FurtherTheory

end
