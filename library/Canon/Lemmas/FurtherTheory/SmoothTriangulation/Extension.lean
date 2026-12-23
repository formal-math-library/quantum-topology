/-
Patches are enlarged by a part of a graph.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Linear
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Union

/-!
# Enlarging a patch

A patch of a set `M` that covers a neighbourhood of a compact part of `M` is changed and enlarged
until it also covers a given smaller part of `M` that is the graph of a map of class `C¹`.

## Main result

* `FurtherTheory.SmoothTriangulation.IsPatch.exists_extension`
-/

open Set Geometry Metric Topology

namespace FurtherTheory.SmoothTriangulation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A patch that covers `M` near a compact set `A` can be replaced by one that covers `M` near `A`
and near a smaller ball of a part of `M` that is a graph. -/
theorem IsPatch.exists_extension {M : Set F} {q n : ℕ} {K : SimplicialComplex ℝ (Fin q → ℝ)}
    {h : (Fin q → ℝ) → F} (H : IsPatch M K h) {A : Set F} (hA : IsCompact A)
    (hAh : ∀ m ∈ A, h '' K.space ∈ 𝓝[M] m) {g : (Fin n → ℝ) → F} (hg : ContDiff ℝ 1 g)
    {π : F →L[ℝ] Fin n → ℝ} (hπ : ∀ y, π (g y) = y) {y₀ : Fin n → ℝ} {r : ℝ} {V : Set F}
    (hV : IsOpen V) (hMV : M ∩ V = g '' ball y₀ r) {r' : ℝ} (hr : r' < r) :
    ∃ (q' : ℕ) (K' : SimplicialComplex ℝ (Fin q' → ℝ)) (h' : (Fin q' → ℝ) → F),
      IsPatch M K' h' ∧ ∀ m ∈ A ∪ g '' closedBall y₀ r', h' '' K'.space ∈ 𝓝[M] m := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hV' : M ∩ (V ∩ π ⁻¹' ball y₀ s) = g '' ball y₀ s := by
    rw [← inter_assoc, hMV]
    ext m
    constructor
    · rintro ⟨⟨y, -, rfl⟩, hy⟩
      exact ⟨y, by simpa [hπ] using hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, ball_subset_ball hsr.le hy, rfl⟩, by simpa [hπ] using hy⟩
  obtain ⟨q', K', h', ℓ, H', hA', hℓ⟩ := H.exists_linear hA hAh hg hπ hV hMV hsr
  exact H'.exists_union hA hA' hg hπ (hV.inter (isOpen_ball.preimage π.continuous)) hV' hℓ hs

end FurtherTheory.SmoothTriangulation
