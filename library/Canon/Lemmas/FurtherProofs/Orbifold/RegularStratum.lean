/-
The regular points of an orbifold as a stratum.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# The regular points of an orbifold as a stratum

If the singular points of a connected orbifold have codimension two, then its regular points are
connected.  So a set which is open and closed in each stratum contains all of them or none.

## Main result

* `FurtherProofs.Orbifold.IsClopenOnStrata.dense`: if it contains one, then it is dense.
-/

open scoped Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {V : Set X} {x : X}

/-- Near a regular point all points are in the same stratum. -/
theorem IsClopenOnStratumAt.eventually_mem_iff (hV : IsClopenOnStratumAt I V x)
    (hx : (lift x : Cover I X) ∈ regular) : ∀ᶠ y in 𝓝 x, (y ∈ V ↔ x ∈ V) := by
  obtain ⟨W, s, hxW, hW, hs, hWV⟩ := hV
  obtain ⟨O, hO, hxO, -, hi⟩ := exists_injOn_proj hx
  have h1 : ∀ᶠ u in 𝓝 (lift x : Cover I X), ∀ m ∈ s, move m u ∈ O :=
    (eventually_all_finset s).2 fun m hm => ((move m).continuousAt
      (hW.subset_source hm hxW)).eventually (by rw [hs m hm]; exact hO.mem_nhds hxO)
  rw [← proj_lift (I := I) x, ← map_proj_nhds, eventually_map, proj_lift]
  filter_upwards [h1, hO.mem_nhds hxO, hW.isOpen.mem_nhds hxW] with u hu hu' huW
  exact hWV u huW fun m hm => hi (hu m hm) hu' (proj_move m (hW.subset_source hm huW))

/-- **Dense sets**: a set which is open and closed in each stratum and contains a regular point. -/
theorem IsClopenOnStrata.dense [I.Boundaryless] [LocallyConnectedSpace H] [PreconnectedSpace X]
    (hV : IsClopenOnStrata I V) (h : IsSlight I (regular : Set (Cover I X))ᶜ)
    (hx : (lift x : Cover I X) ∈ regular) (hxV : x ∈ V) : Dense V := by
  let D : Set X := {y | (lift y : Cover I X) ∈ regular}
  have hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ := by
    rwa [show (proj ⁻¹' D : Set (Cover I X)) = regular from ext fun y => lift_mem_regular_iff]
  have hc := isPreconnected_of_isSlight hD isOpen_univ isPreconnected_univ
  rw [univ_inter] at hc
  have : PreconnectedSpace D := Subtype.preconnectedSpace hc
  refine (dense_of_isSlight hD).mono fun y hy => ?_
  have h1 : IsLocallyConstant fun z : D => z.1 ∈ V := (IsLocallyConstant.iff_eventually_eq _).2
    fun z => (continuous_subtype_val.continuousAt.eventually
      ((hV z.1).eventually_mem_iff z.2)).mono fun w hw => propext hw
  exact (h1.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩).mpr hxV

end FurtherProofs.Orbifold
