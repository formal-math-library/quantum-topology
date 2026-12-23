/-
Functions on the ends of a manifold as one function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End

/-!
# Functions on the ends

Functions on the cylindrical ends of a manifold are restrictions of one function on the manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_map_eq_apply`: the function.
-/

open scoped ContDiff
open Set

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ}

namespace IsEndSystem

variable {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
include h

/-- Functions on the ends as one function on the manifold. -/
theorem exists_map_eq_apply {V : Type*} [Inhabited V] (f : ∀ k, ℝ × (Φ k).Slice → V) :
    ∃ v : M → V, ∀ k, ∀ p ∈ (Φ k).map.source, v ((Φ k).map p) = f k p := by
  classical
  refine ⟨fun x => if hx : ∃ k, x ∈ (Φ k).map.target then
    f hx.choose ((Φ hx.choose).map.symm x) else default, fun k p hp => ?_⟩
  have h1 : ∀ l, (Φ k).map p ∈ (Φ l).map.target → f l ((Φ l).map.symm ((Φ k).map p)) = f k p :=
    fun l hl => by
      obtain rfl : l = k := by_contra fun hlk =>
        disjoint_left.1 (h.disjoint hlk) hl ((Φ k).map.map_source hp)
      rw [(Φ l).map.left_inv hp]
  have h2 : ∃ l, (Φ k).map p ∈ (Φ l).map.target := ⟨k, (Φ k).map.map_source hp⟩
  exact (dif_pos h2).trans (h1 _ h2.choose_spec)

end IsEndSystem

end FurtherProofs.InstantonKnot
