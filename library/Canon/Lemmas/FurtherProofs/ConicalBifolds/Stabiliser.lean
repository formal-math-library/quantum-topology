/-
Even sign changes near a point.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs

/-!
# Sign changes near a point

Near a point the orbits of a group of even sign changes are those of the stabiliser of the point.

## Main results

* `FurtherProofs.ConicalBifolds.eventually_isFree_iff`
* `FurtherProofs.ConicalBifolds.exists_forall_signAct_iff`
-/

open scoped Topology
open Set Filter InstantonWeb

namespace FurtherProofs.ConicalBifolds

variable {n : ℕ} (T : Finset (Fin n)) (x₀ : Coord n)

/-- The coordinates which are not zero keep their signs. -/
private theorem eventually_mul_pos : ∀ᶠ x in 𝓝 x₀, ∀ k, x₀ k ≠ 0 → 0 < x k * x₀ k := by
  refine eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk => ?_
  have h1 : Continuous fun x : Coord n => x k * x₀ k := by fun_prop
  exact h1.continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 hk))

/-- The points with a free orbit. -/
theorem eventually_isFree_iff : ∀ᶠ x in 𝓝 x₀, IsFree T x ↔ IsFree {k ∈ T | x₀ k = 0} x := by
  filter_upwards [eventually_mul_pos x₀] with x hx
  have h1 (k) (hk : x k = 0) : x₀ k = 0 :=
    by_contra fun h => (hx k h).ne' (by rw [hk, zero_mul])
  rw [GaugeAnalysis.WebAtlas.isFree_iff, GaugeAnalysis.WebAtlas.isFree_iff]
  exact ⟨fun h a ha b hb => h a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1,
    fun h a ha b hb ea eb => h a (Finset.mem_filter.2 ⟨ha, h1 a ea⟩) b
      (Finset.mem_filter.2 ⟨hb, h1 b eb⟩) ea eb⟩

/-- Points in the same orbit. -/
theorem exists_forall_signAct_iff : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ x' ∈ U,
    (∃ s ∈ signGroup T, x' = signAct s x) ↔
      ∃ s ∈ signGroup {k ∈ T | x₀ k = 0}, x' = signAct s x := by
  refine ⟨_, eventually_mul_pos x₀, fun x hx x' hx' => ⟨fun ⟨s, hs, h⟩ => ⟨s, ⟨fun k hk =>
    by_contra fun hsk => ?_, hs.2⟩, h⟩, fun ⟨s, hs, h⟩ => ⟨s, ⟨fun k hk => hs.1 k fun h =>
      hk (Finset.mem_filter.1 h).1, hs.2⟩, h⟩⟩⟩
  have hk0 : x₀ k ≠ 0 := fun h0 => hk (Finset.mem_filter.2 ⟨by_contra fun h => hsk (hs.1 k h), h0⟩)
  have h1 := hx' k hk0
  have h2 := hx k hk0
  have h3 : x' k = -x k := by simp [h, signAct, (Int.units_eq_one_or _).resolve_left hsk]
  rw [h3] at h1
  linarith

end FurtherProofs.ConicalBifolds
