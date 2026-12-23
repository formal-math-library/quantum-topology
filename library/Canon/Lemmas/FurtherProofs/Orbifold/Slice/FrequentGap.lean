/-
Points far out on orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End

/-!
# Points far out

An open and closed part of an orbifold with ends which contains a point of an end contains points
at all later times.

## Main result

* `FurtherProofs.Orbifold.IsEndSystem.exists_lt_of_exists`: points far out.
-/

open Set

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

/-- A part of the orbifold which contains a point of an end contains points far out. -/
theorem IsEndSystem.exists_lt_of_exists (h : IsEndSystem τ Φ) {U : Set M} (hU : IsClopen U)
    (hU0 : ∃ x ∈ U, 0 < τ x) (t : ℝ) : ∃ x ∈ U, t < τ x := by
  obtain ⟨_, hx, hx0⟩ := hU0
  obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := h.exists_map_eq hx0
  have hσ (r : ℝ) : (Φ k).sign * ((Φ k).sign * r) = r := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  have hr {r : ℝ} (hr : 0 < r) : ((Φ k).sign * r, y) ∈ (Φ k).map.source :=
    ((Φ k).mem_source_map _).2 (by rwa [hσ])
  have h1 : IsPreconnected ((fun r => (Φ k).map ((Φ k).sign * r, y)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ ((Φ k).map.continuousOn.comp (by fun_prop) fun r => hr)
  have h2 := h1.subset_isClopen hU ⟨_, ⟨_, ((Φ k).mem_source_map _).1 hp, by simp only [hσ]⟩, hx⟩
  refine ⟨_, h2 ⟨max t 0 + 1, mem_Ioi.2 (by positivity), rfl⟩, ?_⟩
  rw [h.apply_map k _ (hr (by positivity)), hσ]
  linarith [le_max_left t 0]

end FurtherProofs.Orbifold
