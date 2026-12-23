/-
The part of a chart for one critical value.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianChart

/-!
# The part of an `L₀`-chart for the critical value zero

The part of an `L₀`-chart in which the function has no critical value but `0` has the properties of
the chart.
-/

open Topology
open scoped Manifold ContDiff

namespace FurtherTheory.LagrangianFloer.LZeroChart

variable {n : ℕ} {L : LagrangianPair n} (c : LZeroChart L)

theorem mem_source_iff {x : L.ambient} : x ∈ c.toChart.source ↔ x ∈ c.iso.source ∧
    ∀ᶠ q in 𝓝 (c.iso x).1, differential c.potential q = 0 → c.potential q = 0 :=
  Iff.rfl

theorem mem_target_iff {a : Coord n × Coord n} : a ∈ c.toChart.target ↔ a ∈ c.iso.target ∧
    ∀ᶠ q in 𝓝 a.1, differential c.potential q = 0 → c.potential q = 0 :=
  Iff.rfl

/-- The part is the whole chart if the function vanishes at all its critical points. -/
theorem toChart_eq_iso (h : ∀ q, (q, 0) ∈ c.iso.target → differential c.potential q = 0 →
    c.potential q = 0) : c.toChart = c.iso :=
  OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) <| Set.ext fun _ =>
    and_iff_left_of_imp fun hx => Filter.eventually_of_mem
      ((c.iso.open_target.preimage (f := fun q : Coord n => (q, (0 : Coord n)))
        (by fun_prop)).mem_nhds (c.iso_zero_mem _ (c.iso.map_source hx))) h

/-- The isomorphism is biholomorphic. -/
theorem mem_maximalAtlas :
    c.toChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n × Coord n) ω L.ambient := by
  have h : c.toChart.source = (c.iso.restr c.toChart.source).source := by
    rw [c.iso.restr_source' _ c.toChart.open_source]
    exact (Set.inter_eq_right.2 fun _ hx => hx.1).symm
  have h' : c.toChart ≈ c.iso.restr c.toChart.source := ⟨h, fun _ _ => rfl⟩
  exact StructureGroupoid.mem_maximalAtlas_of_eqOnSource h'
    (restr_mem_maximalAtlas _ c.iso_mem_maximalAtlas c.toChart.open_source)

/-- The isomorphism is symplectic. -/
theorem form_eq : ∀ x ∈ c.toChart.source, ∀ v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x,
    L.form x ![v, w] =
      canonicalForm (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.toChart x v)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.toChart x w) :=
  fun x hx => c.iso_form_eq x hx.1

theorem zero_mem : ∀ a ∈ c.toChart.target, (a.1, 0) ∈ c.toChart.target :=
  fun a ha => ⟨c.iso_zero_mem a ha.1, ha.2⟩

theorem analyticOn_potential : AnalyticOnNhd ℂ c.potential {q | (q, 0) ∈ c.toChart.target} :=
  fun q hq => c.iso_analyticOn q hq.1

end FurtherTheory.LagrangianFloer.LZeroChart
