/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.GlobalFunctions

/-!
# Rational functions have expansions at every place

At a place of a complex curve field the Laurent expansions of the values of the elements, in the
coordinate of a uniformiser, are a homomorphism to the Laurent series.

## Main results

* `StackVerlinde.Bridge.exists_isExpansion`: the expansion at a place.
-/

open Filter AlgebraicSet CurveField CurveField.Complex CFT
open scoped Topology

noncomputable section

namespace StackVerlinde.Bridge

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- **The expansion at a place.** -/
theorem exists_isExpansion (x : Surface K) {π : K} (hπ : ord x.place π = 1) :
    ∃ ε : K →+* LaurentSeries ℂ, IsExpansion x π ε := by
  let P : InsertionData (Surface K) Unit :=
    insertionData (p := ⟨fun _ => x, Function.injective_of_subsingleton _⟩) fun _ => hπ
  choose c hc using fun f : K => P.exists_expansion (fun z => meromorphicAt_value f z) ()
  have hlim := tendsto_coordinate_symm hπ
  have hreg : ∀ f : K, ∀ᶠ s in 𝓝[≠] (0 : ℂ), f ∈ ((coordinate x hπ).symm s).place.ring := fun f =>
    hlim.eventually (eventually_mem_ring f x)
  have hconst : ∀ a : ℂ, c (algebraMap ℂ K a) = HahnSeries.single 0 a := fun a =>
    (hc _).eq_series <| (LaurentSeries.isExpansionAtZero_monomial 0 a).of_eventuallyEq <|
      .of_forall fun s => by simp [P, insertionData, InsertionData.coord, value_algebraMap]
  refine ⟨{
    toFun := c
    map_one' := by rw [← map_one (algebraMap ℂ K), hconst]; rfl
    map_zero' := by rw [← map_zero (algebraMap ℂ K), hconst, HahnSeries.single_eq_zero]
    map_mul' := fun f h => (hc _).eq_series <| ((hc f).mul_series (hc h)).of_eventuallyEq <| by
      filter_upwards [hreg f, hreg h] with s hf hh
      exact (value_mul hf hh).symm
    map_add' := fun f h => (hc _).eq_series <| ((hc f).add_series (hc h)).of_eventuallyEq <| by
      filter_upwards [hreg f, hreg h] with s hf hh
      exact (value_add hf hh).symm }, hconst, fun f hf => ?_, (hc π).eq_series ?_⟩
  · obtain ⟨e, he, he0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
      (F := fun s => value ((coordinate x hπ).symm s) f) (by
        simpa only [(coordinate_spec hπ).2.1] using
          (coordinate_spec hπ).2.2.2 x (coordinate_spec hπ).1 f hf)
    exact fun n hn => (congrArg (HahnSeries.coeff · n) ((hc f).eq_series he)).trans (he0 n hn)
  · refine (LaurentSeries.isExpansionAtZero_monomial 1 1).of_eventuallyEq ?_
    filter_upwards [eventually_value_uniformiser hπ] with s hs
    exact (by simp : _ = s).trans hs.2.symm

end StackVerlinde.Bridge
