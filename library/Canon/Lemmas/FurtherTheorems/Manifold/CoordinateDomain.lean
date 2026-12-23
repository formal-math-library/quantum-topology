/-
Charts of the part of a level set where a coordinate is nonnegative.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.DomainChart
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts of half level sets from coordinates

## Main results

* `Manifold.exists_domainChart_of_coordinates`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {K : Set V}

/-- Ambient coordinates whose second component is `Φ` and in which `K` is the half of the zeros
of `Φ` with nonnegative first coordinate restrict to a chart of `K`. -/
theorem exists_domainChart_of_coordinates {f : V → EuclideanSpace ℝ (Fin (m + 1)) × F}
    (hf : ContDiff ℝ ∞ f) {x : V} {A : V ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) × F}
    (hA : HasFDerivAt f (A : V →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) × F) x) {O : Set V}
    (hO : IsOpen O) (hxO : x ∈ O)
    (hK : ∀ y ∈ O, y ∈ K ↔ (f y).2 = 0 ∧ 0 ≤ (f y).1 0) :
    ∃ c : DomainChart (𝓡∂ (m + 1)) K, x ∈ c.source ∧ c.coord x = (f x).1 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Γ, hxΓ, hΓO, hΓf, hΓ, hΓs⟩ :=
    exists_openPartialHomeomorph_contDiffOn hO hxO hf.contDiffOn hA
  refine ⟨⟨Γ.source, {z | (z, (0 : F)) ∈ Γ.target}, fun y => (f y).1, fun z => Γ.symm (z, 0),
    Γ.open_source, Γ.open_target.preimage (continuous_id.prodMk continuous_const),
    (contDiff_fst.comp hf).contDiffOn,
    hΓs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => hz, ?_, ?_, ?_, ?_⟩,
    hxΓ, rfl⟩
  · rintro y ⟨hyK, hy⟩
    have h := (hK y (hΓO hy)).1 hyK
    refine ⟨?_, ?_⟩
    · show ((f y).1, (0 : F)) ∈ Γ.target
      rw [← h.1, Prod.mk.eta, ← hΓf]
      exact Γ.map_source hy
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact h.2
  · rintro z ⟨hz, hzr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hzr
    have h : f (Γ.symm (z, 0)) = (z, 0) := by rw [← hΓf, Γ.right_inv hz]
    exact ⟨(hK _ (hΓO (Γ.map_target hz))).2 (by rw [h]; exact ⟨rfl, hzr⟩), Γ.map_target hz⟩
  · rintro y ⟨hyK, hy⟩
    show Γ.symm ((f y).1, 0) = y
    rw [← ((hK y (hΓO hy)).1 hyK).1, Prod.mk.eta, ← hΓf, Γ.left_inv hy]
  · rintro z ⟨hz, -⟩
    show (f (Γ.symm (z, 0))).1 = z
    rw [← hΓf, Γ.right_inv hz]

end Manifold
